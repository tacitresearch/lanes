/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Services.Aws.Ses
public import Lanes.Web.IO.Client
public import Lanes.Web.IO.SigV4

/-!
The SES adapter's IO: credentials read from their source at each send, the wall clock to sign
with, the call `Ses.call` builds made through the HTTP client, and `Ses.interpret`'s reading of
the answer handed back, or `unknown`. Nothing here prints or logs a message, an address or a
secret.
-/

public section

namespace Aws.Ses

open Lanes Lanes.Http Std Std.Async

/-- Sends `m`: what it came to (`SigV4.Outcome`). Nothing is sent when the source gives no
credentials. -/
def attempt (e : Endpoint) (creds : SigV4.Source) (m : Message) (config : Client.Config := {}) :
    Async (SigV4.Outcome Answer) := do
  match SigV4.Outcome.ofSource (← observing creds.read) with
  | .error outcome => return outcome
  | .ok creds =>
    let call := call e creds (← SigV4.now) m
    return SigV4.Outcome.ofClient interpret (← observing (Client.exchange call config))

/-- Sends `m`: the answer, or `none` when there is none, which says nothing about whether it was
sent (`attempt`). -/
def exchange (e : Endpoint) (creds : SigV4.Source) (m : Message) (config : Client.Config := {}) :
    Async (Option Answer) :=
  SigV4.Outcome.answer? <$> attempt e creds m config

private def sendCall {σ : Signature} (port : Port σ)
    (e : Endpoint) (creds : SigV4.Source) (config : Client.Config) (input : σ.In → BaseIO Bool)
    (call : Rpc.Call Message) : Async Unit :=
  background do
    let client := { config with timeout_ms := min config.timeout_ms call.deadline_ms }
    let answer ← exchange e creds call.request client
    discard <| input (port.reply call.id (match answer with
      | some a => .answer a
      | none => .unknown))

/-- Sends on a task of its own, waiting for the call's deadline or the client's timeout, whichever
is shorter, as an attempt of an outbox does (`perform`), and hands the answer back as an input,
or `unknown`. An answer that finds the inbox full is dropped. -/
def handler {σ : Signature} (port : Port σ) (e : Endpoint)
    (creds : SigV4.Source) (config : Client.Config := {}) (input : σ.In → BaseIO Bool) (out : σ.Out) :
    Async Unit := do
  if let some call := port.called out then sendCall port e creds config input call

/-- An attempt of a job of an outbox (`Db.Worker.start`'s `perform`): the message
`render` makes of the job's work, sent once, waiting for the attempt's deadline or the client's
timeout, whichever is shorter (`Worker.Config.attempt_ms`). SES takes no idempotency key, so
the job's run is not sent (`Worker.callPort`). -/
def perform {W : Type} (render : W → Message) (e : Endpoint) (creds : SigV4.Source)
    (config : Client.Config := {}) : Db.Jobs.Run → Nat → W → Async (Option Answer) :=
  fun _ deadline_ms work =>
    exchange e creds (render work) { config with timeout_ms := min config.timeout_ms deadline_ms }

end Aws.Ses
