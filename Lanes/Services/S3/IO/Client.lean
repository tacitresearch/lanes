/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Services.S3.Multipart
public import Lanes.Services.S3.Post
public import Lanes.Web.IO.Client
public import Lanes.Web.IO.SigV4

/-!
The S3 client's IO: credentials read at each call from a source (`SigV4.Source`), the time to
sign with (`SigV4.now`), and calls made through `Http.Client.Pool` (or one-shot `Http.Client`).
A system calls the store with an output and is told the answer, or `unknown`, with an input
(`S3.handler`); what the answer means and what is signed are the pure `Lanes.Services.S3.Basic`.
Multipart uploads (`S3.upload`) reuse a pooled HTTP connection and extract and SHA-256 hash each
part at most once (caching across retries).
-/

public section

namespace Lanes.S3

open Std Std.Async Http

/-- The wall clock, to the second, as a signature names it (`SigV4.now`). -/
def now : IO Civil.DateTime := SigV4.now

/-- The credentials of the moment and how long what is signed with them may last, from the
time it is signed, with that time: `none` when there are none, or less than a second of them is
left. -/
def signing (creds : SigV4.Source) (expiry : SigV4.Expiry) :
    IO (Option (SigV4.Credentials × SigV4.Expiry × Civil.DateTime)) := do
  let some (c, until_ms) ← creds.current | return none
  let ms ← Clock.wallMs
  let some e := expiryWithin expiry ms until_ms | return none
  return some (c, e, Civil.DateTime.ofUnix (ms / 1000))

/-- A presigned link (`S3.presign`), signed now with the source's credentials, for `expiry` or
until they expire, whichever is sooner. -/
def presignNow (b : Bucket) (creds : SigV4.Source) (method : Http.Method) (key : Key)
    (expiry : SigV4.Expiry) (contentType : Option String := none) : IO (Option String) := do
  let some (c, e, t) ← signing creds expiry | return none
  return some (presign b c t method key e contentType)

/-- A form for one upload (`S3.Post.form`), signed now with the source's credentials, its
policy ending at its own expiry or when they expire, whichever is sooner. -/
def Post.formNow (b : Bucket) (creds : SigV4.Source) (p : Post.Policy) : IO (Option Post.Form) := do
  let some (c, e, t) ← signing creds p.expiry | return none
  return some (Post.form b c t { p with expiry := e })

/-- Does `op` on `b`: what it came to (`SigV4.Outcome`). Uses `pool` when provided, otherwise a
one-shot HTTP call. Nothing is sent when the source gives no credentials. -/
def attempt (b : Bucket) (creds : SigV4.Source) (op : Op) (config : Client.Config := {})
    (payload : Payload := .signed) (pool : Option Client.Pool := none)
    (payloadHashHex : Option String := none) : Async (SigV4.Outcome Answer) := do
  match SigV4.Outcome.ofSource (← observing creds.read) with
  | .error outcome => return outcome
  | .ok creds =>
    let call := S3.call b creds (← now) op payload payloadHashHex
    let resp ← match pool with
      | some p => observing (p.exchange call (some config.timeout_ms))
      | none => observing (Client.exchange call config)
    return SigV4.Outcome.ofClient (interpret op) resp

/-- Does `op` on `b`: the answer, or `none` when there is none, which says nothing about whether
it took effect (`attempt`). -/
def exchange (b : Bucket) (creds : SigV4.Source) (op : Op) (config : Client.Config := {})
    (payload : Payload := .signed) (pool : Option Client.Pool := none) : Async (Option Answer) :=
  SigV4.Outcome.answer? <$> attempt b creds op config payload pool

/-- Uploads `body` to `key` in parts, reusing a keep-alive `Http.Client.Pool` (creating and closing
one when none is supplied) and extracting + SHA-256 hashing each part at most once (cached across
retries). Returns where `flow` ended. -/
def upload (b : Bucket) (creds : SigV4.Source) (flow : Multipart.Flow) (body : ByteArray)
    (config : Client.Config := {}) (backoff_ms : Nat := 100) (backoffMax_ms : Nat := 2000)
    (pool : Option Client.Pool := none) : Async Multipart.Phase := do
  if body.size != flow.plan.size then
    return .failed s!"upload body size {body.size} does not match plan size {flow.plan.size}"
  let (activePool, ownedPool) ← match pool with
    | some p => pure (p, false)
    | none => pure (← Client.Pool.new { client := config }, true)
  try
    let mut f := flow
    let mut cachedPart : Option (Nat × ByteArray × Option String × String) := none
    for _ in [0:flow.bound] do
      let some step := f.next | break
      if 0 < f.attempts && 0 < backoff_ms then
        let shift := min (f.attempts - 1) 10
        Async.sleep (.ofNat (min backoffMax_ms (backoff_ms * 2 ^ shift)))
      let (op, hashHex?) ← match step with
        | .create =>
          cachedPart := none
          pure (.createUpload f.key f.contentType (f.checksums || !f.digests.isEmpty), none)
        | .part id n first stop =>
          let (slice, b64?, hex) ← match cachedPart with
            | some (cachedN, s, b64, h) =>
              if cachedN == n.val then pure (s, b64, h)
              else
                let s := body.extract first stop
                let rawHash := Sha256.hash s
                let h := Bytes.hex rawHash
                let b64 := if f.checksums then some (Base64.encode .std rawHash) else f.digests[n.val - 1]?
                pure (s, b64, h)
            | none =>
              let s := body.extract first stop
              let rawHash := Sha256.hash s
              let h := Bytes.hex rawHash
              let b64 := if f.checksums then some (Base64.encode .std rawHash) else f.digests[n.val - 1]?
              pure (s, b64, h)
          cachedPart := some (n.val, slice, b64?, hex)
          if f.checksums && f.digests.length < n.val then
            if let some d := b64? then
              f := { f with digests := f.digests ++ [d] }
          pure (.uploadPart f.key id n slice b64?, some hex)
        | .complete .. | .abort .. | .check =>
          cachedPart := none
          pure (f.op .empty step, none)
      let outcome ← attempt b creds op config (pool := some activePool) (payloadHashHex := hashHex?)
      f := f.answer outcome.answer?
    return f.phase
  finally
    if ownedPool then activePool.close

/-- Which outputs are calls to the store, and the input that answers one. -/
structure Port (σ : Signature) where
  called : σ.Out → Option (Rpc.Call Op)
  reply : (call : Nat) → Rpc.Reply Answer → σ.In

/-- Makes the call on a task of its own, waiting for the call's deadline or the client's timeout,
whichever is shorter, and hands the answer back as an input, or `unknown`. Uses `pool` when
provided. An answer that finds the inbox full is dropped. -/
def handler {σ : Signature} (port : Port σ) (b : Bucket)
    (creds : SigV4.Source) (config : Client.Config := {}) (input : σ.In → BaseIO Bool) (out : σ.Out)
    (pool : Option Client.Pool := none) : Async Unit := do
  if let some call := port.called out then
    background do
      let client := { config with timeout_ms := min config.timeout_ms call.deadline_ms }
      let answer ← exchange b creds call.request client (pool := pool)
      discard <| input (port.reply call.id (match answer with
        | some a => .answer a
        | none => .unknown))

/-- A pooled S3 client owning an `Http.Client.Pool` for connection reuse across calls and uploads. -/
structure Client where
  bucket : Bucket
  creds : SigV4.Source
  pool : Http.Client.Pool

namespace Client

def new (bucket : Bucket) (creds : SigV4.Source) (config : Http.Client.PoolConfig := {}) :
    BaseIO Client := do
  return { bucket, creds, pool := ← Http.Client.Pool.new config }

def close (c : Client) : Async Unit :=
  c.pool.close

def attempt (c : Client) (op : Op) (payload : Payload := .signed) : Async (SigV4.Outcome Answer) :=
  S3.attempt c.bucket c.creds op c.pool.config.client payload (pool := some c.pool)

def exchange (c : Client) (op : Op) (payload : Payload := .signed) : Async (Option Answer) :=
  S3.exchange c.bucket c.creds op c.pool.config.client payload (pool := some c.pool)

def upload (c : Client) (flow : Multipart.Flow) (body : ByteArray)
    (backoff_ms : Nat := 100) (backoffMax_ms : Nat := 2000) : Async Multipart.Phase :=
  S3.upload c.bucket c.creds flow body c.pool.config.client backoff_ms backoffMax_ms (pool := some c.pool)

def handler {σ : Signature} (c : Client) (port : Port σ) (input : σ.In → BaseIO Bool)
    (out : σ.Out) : Async Unit :=
  S3.handler port c.bucket c.creds c.pool.config.client input out (pool := some c.pool)

end Client

end Lanes.S3
