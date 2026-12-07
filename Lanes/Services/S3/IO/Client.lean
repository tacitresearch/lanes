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
A multipart upload (`S3.upload`) makes the calls `Multipart.Flow` says, on a pooled connection.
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
    (payload : Payload := .signed) (pool : Option Client.Pool := none) :
    Async (SigV4.Outcome Answer) := do
  match SigV4.Outcome.ofSource (← observing creds.read) with
  | .error outcome => return outcome
  | .ok creds =>
    let call := S3.call b creds (← now) op payload
    let resp ← match pool with
      | some p => observing (p.exchange call (some config.timeout_ms))
      | none => observing (Client.exchange call config)
    return SigV4.Outcome.ofClient (interpret op) resp

/-- Does `op` on `b`: the answer, or `none` when there is none, which says nothing about whether
it took effect (`attempt`). -/
def exchange (b : Bucket) (creds : SigV4.Source) (op : Op) (config : Client.Config := {})
    (payload : Payload := .signed) (pool : Option Client.Pool := none) : Async (Option Answer) :=
  SigV4.Outcome.answer? <$> attempt b creds op config payload pool

/-- Uploads `body` to `key` in parts, as `flow` says, on a keep-alive `Http.Client.Pool` (made
and closed here when none is given): each part is hashed once (`Flow.checksummed`), each call is
the one `Flow.op` gives, made after the wait `Flow.wait_ms` gives. Returns where `flow` ended. -/
def upload (b : Bucket) (creds : SigV4.Source) (flow : Multipart.Flow) (body : ByteArray)
    (config : Client.Config := {}) (backoff_ms : Nat := 100) (backoffMax_ms : Nat := 2000)
    (pool : Option Client.Pool := none) : Async Multipart.Phase := do
  if body.size != flow.plan.size then
    return .failed s!"upload body size {body.size} does not match plan size {flow.plan.size}"
  let (activePool, ownedPool) ← match pool with
    | some p => pure (p, false)
    | none => pure (← Client.Pool.new { client := config }, true)
  try
    let mut f := flow.checksummed body
    for _ in [0:flow.bound] do
      let some step := f.next | break
      let wait_ms := f.wait_ms backoff_ms backoffMax_ms
      if 0 < wait_ms then Async.sleep (.ofNat wait_ms)
      let outcome ← attempt b creds (f.op body step) config (pool := some activePool)
      f := f.answer outcome.answer?
    return f.phase
  finally
    if ownedPool then activePool.close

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

end Client
end Lanes.S3
