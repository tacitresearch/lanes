import Shop.Web

/-!
# Serving the shop

The shop's typed router behind the gate (`Http.App.router`), each request's transaction run on the
store `main` chose (`webProgram`), and the decoupled outbox worker beside it
(`Db.Worker.startOnStore`), whose attempts are payments at Stripe (`Stripe.perform`): the payment
`Config.create` makes of the charge, under the shop's name and the job's run, the same at every
attempt (rule 3.4), cut off at the attempt's deadline, and not sent once the order is
`Config.key_ms` old. This file only performs (rule 3.9).
-/

namespace Shop.Serve

open Lanes Lanes.Http Lanes.Db Std.Async

structure Deployment where
  config : Config := {}
  web : Web.Settings
  stripe : Stripe.Account
  server : ServerConfig
  http : Client.Config := {}
  poll_ms : Nat := 1000

/-- A running shop: the server's port, and how to stop the server and the worker. -/
structure Running where
  port : UInt16
  stop : Async Unit
  /-- Serve until SIGTERM or SIGINT, wait `drain_ms` for the requests in flight, and stop. -/
  stopOnSignal : (drain_ms : Nat) → Async Unit

/-- Makes the payment `c` under `key`: what Stripe answered, or `none` when there is no answer
by the deadline, and the payment may have been made. -/
def stripeExchange (a : Stripe.Account) (key : String) (c : Stripe.Create)
    (config : Client.Config := {}) : Async (Option Stripe.Answer) := do
  return (← Client.exchange (Stripe.call a key c) config).map Stripe.interpret

/-- An attempt of a job of the outbox: sends the payment under the run's idempotency key while the
key is within `key_ms` of `made_ms`, and fails fast with a terminal rejection once expired. -/
def stripePerform {W : Type} (render : W → Stripe.Create) (made_ms : W → Nat) (a : Stripe.Account)
    (name : Stripe.Name) (key_ms : Fin Stripe.keyLifetime_ms) (config : Client.Config := {}) :
    Db.Jobs.Run → Nat → W → Async (Option Stripe.Answer) :=
  fun run deadline_ms work => do
    let now ← Std.Time.Timestamp.now
    if Stripe.sendable key_ms (made_ms work) now.toMillisecondsSinceUnixEpoch.toInt.toNat then
      stripeExchange a (Stripe.jobKey name run) (render work)
        { config with timeout_ms := min config.timeout_ms deadline_ms }
    else
      return some (.rejected 400 "idempotency_key_expired")

/-- Start the shop's HTTP router and decoupled worker on `store`; or the problems that stop it. -/
def start {S : Type} [WebStore S] (store : S) (d : Deployment) :
    Async (Except (List String) Running) := do
  let started ← match ← Http.start store webProgram with
    | .ok started => pure started
    | .error problems => return .error problems
  let worker ← match ← Db.Worker.startOnStore store d.config.worker charges
      (stripePerform d.config.create (·.placed_ms.toNatClampNeg) d.stripe d.config.name d.config.key_ms
        d.http) d.poll_ms with
    | .ok worker => pure worker
    | .error problems => return .error problems
  try
    let server ← serve (.router started (Web.router d.config d.web)) d.server
    return .ok { port := server.port, stop := do worker.stop; server.stop
                 stopOnSignal := fun drain_ms => do server.stopOnSignal drain_ms; worker.stop }
  catch e =>
    worker.stop
    throw e

end Shop.Serve
