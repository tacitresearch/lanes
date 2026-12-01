import Shop.Web

/-!
# Serving the shop

The shop's requests behind the gate, each one's transaction run on the store `main` chose
(`Http.App.calls`), and the worker of the outbox beside it (`Db.Worker.start`), whose
attempts are payments at Stripe (`Stripe.perform`): the payment `Config.create` makes of the
charge, under the shop's name and the job's run, the same at every attempt (rule 3.4), cut off
at the attempt's deadline, and not sent once the order is `Config.key_ms` old. This file only
performs (rule 3.9).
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
  port : Option UInt16
  stop : Async Unit
  /-- Serve until SIGTERM or SIGINT, wait `drain_ms` for the requests in flight, and stop. -/
  stopOnSignal : (drain_ms : Nat) → Async Unit

def nowSeconds : IO Nat :=
  return (← Std.Time.Timestamp.now).toMillisecondsSinceUnixEpoch.toInt.toNat / 1000

/-- Start the shop's program on `store` and serve it; or the problems that stop it, which the
store gives. -/
def start {S : Type} [WebStore S] (store : S) (d : Deployment) :
    Async (Except (List String) Running) := do
  let calls ← match ← Db.Store.start store (program d.config) with
    | .ok calls => pure calls
    | .error problems => return .error problems
  let app : App := .calls calls (WebStore.loops store (program d.config)) (Web.bridge d.config d.web)
    (WebStore.metrics store)
  let server ← match ← serve app
      { d.server with arrive := some fun r => return .ok (Web.stamp (← nowSeconds) r) } with
    | .ok server => pure server
    | .error problems => return .error problems
  let worker ← Db.Worker.start d.config.worker charges calls rfl
    (Stripe.perform d.config.create (·.placed_ms.toNatClampNeg) d.stripe d.config.name d.config.key_ms
      d.http) d.poll_ms
  return .ok { port := server.port, stop := do worker.stop; server.stop
               stopOnSignal := fun drain_ms => do server.stopOnSignal drain_ms; worker.stop }

end Shop.Serve
