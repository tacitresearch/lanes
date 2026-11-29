/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Services.Stripe.Client
public import Lanes.Web.IO.Client

/-!
The Stripe adapter's IO: the call `Stripe.call` builds made through the HTTP client, unless
`Stripe.sendable` says the wall clock is past the job's key, and `Stripe.interpret`'s reading of
the answer handed back, or `none`. Nothing here prints or logs
a request or the secret key.
-/

public section

namespace Lanes.Stripe

open Lanes.Http Std.Async

/-- Makes the payment `c` under `key`: the answer as the payment model has it, or `none` when
there is none by the deadline or it says nothing the model has, and the payment may have been
made. -/
def exchange (a : Account) (key : String) (c : Create) (config : Client.Config := {}) :
    Async (Option (Payments.Answer String)) := do
  return (← Client.exchange (call a key c) config).bind interpret

/-- An attempt of a job of an outbox (`Postgres.Typed.Worker.start`'s `perform`): the payment
`render` makes of the job's work, under the run's key (`jobKey`), the same at every attempt of it,
waiting for the attempt's deadline or the client's timeout, whichever is shorter. Nothing is
sent, and the answer is `none`, once the wall clock is `key_ms` past `made_ms` of the work
(`sendable`). -/
def perform {W : Type} (render : W → Create) (made_ms : W → Nat) (a : Account) (name : Name)
    (key_ms : Fin keyLifetime_ms) (config : Client.Config := {}) :
    Db.Jobs.Run → Nat → W → Async (Option (Payments.Answer String)) :=
  fun run deadline_ms work => do
    let now ← Std.Time.Timestamp.now
    if sendable key_ms (made_ms work) now.toMillisecondsSinceUnixEpoch.toInt.toNat then
      exchange a (jobKey name run) (render work)
        { config with timeout_ms := min config.timeout_ms deadline_ms }
    else return none

end Lanes.Stripe
