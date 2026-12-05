/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Services.S3.Multipart
public import Lanes.Services.S3.Post
public import Lanes.Web.IO.SigV4

/-!
The S3 client's IO: credentials read at each call from a source (`SigV4.Source`), the time to
sign with (`SigV4.now`), and the call made through the HTTP client. A system calls the store
with an output and is told the answer, or `unknown`, with an input (`S3.handler`); what the
answer means and what is signed are the pure `Lanes.Services.S3.Basic`. Links and forms for a browser are
signed here too, at the time and with the credentials of the moment (`presignNow`,
`Post.formNow`), for no longer than those credentials last (`S3.expiryWithin`). Secrets are
never formatted or logged here.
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

/-- Does `op` on `b`: what it came to (`SigV4.Outcome`). Nothing is sent when the source gives
no credentials. -/
def attempt (b : Bucket) (creds : SigV4.Source) (op : Op) (config : Client.Config := {})
    (payload : Payload := .signed) : Async (SigV4.Outcome Answer) := do
  match SigV4.Outcome.ofSource (← observing creds.read) with
  | .error outcome => return outcome
  | .ok creds =>
    let call := S3.call b creds (← now) op payload
    return SigV4.Outcome.ofClient (interpret op) (← observing (Client.exchange call config))

/-- Does `op` on `b`: the answer, or `none` when there is none, which says nothing about whether
it took effect (`attempt`). -/
def exchange (b : Bucket) (creds : SigV4.Source) (op : Op) (config : Client.Config := {})
    (payload : Payload := .signed) : Async (Option Answer) :=
  SigV4.Outcome.answer? <$> attempt b creds op config payload

/-- Uploads `body` to `key` in parts, each with its SHA-256 (`Multipart.Flow.checksummed`), as
`flow` decides, backing off on retries, and returns where the flow ended: `done` with the
object's ETag, `failed` when no Complete was sent, or only one, which S3 refused for good, or
`unknown` when a Complete was sent and no `HEAD` found its object. -/
def upload (b : Bucket) (creds : SigV4.Source) (flow : Multipart.Flow) (body : ByteArray)
    (config : Client.Config := {}) (backoff_ms : Nat := 100) (backoffMax_ms : Nat := 2000) :
    Async Multipart.Phase := do
  if body.size != flow.plan.size then
    return .failed s!"upload body size {body.size} does not match plan size {flow.plan.size}"
  let mut f := flow.checksummed body
  for _ in [0:flow.bound] do
    let some step := f.next | break
    if 0 < f.attempts && 0 < backoff_ms then
      let shift := min (f.attempts - 1) 10
      Async.sleep (.ofNat (min backoffMax_ms (backoff_ms * 2 ^ shift)))
    let answer ← exchange b creds (f.op body step) config
    f := f.answer answer
  return f.phase

/-- Which outputs are calls to the store, and the input that answers one. -/
structure Port (σ : Signature) where
  called : σ.Out → Option (Rpc.Call Op)
  reply : (call : Nat) → Rpc.Reply Answer → σ.In

/-- Makes the call on a task of its own, waiting for the call's deadline or the client's timeout,
whichever is shorter, and hands the answer back as an input, or `unknown`. An answer that finds
the inbox full is dropped. -/
def handler {σ : Signature} (port : Port σ) (b : Bucket)
    (creds : SigV4.Source) (config : Client.Config := {}) (input : σ.In → BaseIO Bool) (out : σ.Out) :
    Async Unit := do
  if let some call := port.called out then
    background do
      let client := { config with timeout_ms := min config.timeout_ms call.deadline_ms }
      let answer ← exchange b creds call.request client
      discard <| input (port.reply call.id (match answer with
        | some a => .answer a
        | none => .unknown))

end Lanes.S3
