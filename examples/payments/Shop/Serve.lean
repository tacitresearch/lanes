import Shop.Web

/-! Serving the shop: its router on the per-core loops, and its charge worker beside it. This file only performs. -/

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

/-- An attempt of a charge: sends the payment under the run's idempotency key while the key is
within `key_ms` of when the order was placed, and answers a rejection once it is not. -/
def stripePerform (config : Config) (a : Stripe.Account) (http : Client.Config := {}) :
    Db.Lease.Call Charge → Nat → Async (Rpc.Reply Stripe.Answer) :=
  fun call deadline_ms => do
    let now ← Std.Time.Timestamp.now
    if Stripe.sendable config.key_ms call.work.placed_ms.toNatClampNeg
        now.toMillisecondsSinceUnixEpoch.toInt.toNat then
      let answer ← stripeExchange a (Stripe.jobKey config.name call.run) (config.create call.work)
        { http with timeout_ms := min http.timeout_ms deadline_ms }
      return match answer with
        | some answer => .answer answer
        | none => .unknown
    else
      return .answer (.rejected 400 "idempotency_key_expired")

/-- Start the charge worker (`Shop.worker`) and periodic pruner on `store`, returning their stop
action (for `Lanes.App.run`'s `around` hook). -/
def startWorkers (config : Config) (stripe : Stripe.Account) (http : Client.Config := {})
    (poll_ms : Nat := 1000) (store : Db.Store ShopDb ShopError) : IO (IO Unit) := do
  let worker ← (Db.Worker.start config.jobs (Shop.worker config) store
    (stripePerform config stripe http) poll_ms).block
  let pruner ← Db.Pruner.start store [
    Db.PruneTask.jobs Shop.charges
      (name := "prune.charges") (retention_ms := config.key_ms),
    Db.PruneTask.keys Shop.placed
      (name := "prune.placed") (retention_ms := config.key_ms)
  ]
  return do Lanes.block pruner.stop; Lanes.block worker.stop

/-- Start the router, the charge worker (`Shop.worker`), and the periodic pruner on `store`. -/
def start (store : Db.Store ShopDb ShopError) (d : Deployment) : Async Running := do
  let worker ← Db.Worker.start d.config.jobs (Shop.worker d.config) store
    (stripePerform d.config d.stripe d.http) d.poll_ms
  let pruner ← Db.Pruner.start store [
    Db.PruneTask.jobs Shop.charges
      (name := "prune.charges") (retention_ms := d.config.key_ms),
    Db.PruneTask.keys Shop.placed
      (name := "prune.placed") (retention_ms := d.config.key_ms)
  ]
  try
    let server ← Http.serve (Http.App.serve (Web.router d.config d.web) store
      cmdHandler.run) d.server
    return { port := server.port, stop := do pruner.stop; worker.stop; server.stop
             stopOnSignal := fun drain_ms => do server.stopOnSignal drain_ms; pruner.stop; worker.stop }
  catch e =>
    pruner.stop
    worker.stop
    throw e

end Shop.Serve
