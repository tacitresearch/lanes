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

/-- How the worker reaches the store: a transaction or a query, counted under `kind`. -/
structure Store where
  txn : ∀ {β : Type}, String → ShopTxn β → Async (Db.Outcome ShopError β)
  query : ∀ {β : Type}, String → ShopQuery β → Async (Db.Outcome ShopError β)

/-- Start the router and the charge worker (`Shop.worker`). -/
def start (backend : Http.Cores.EffectBackend ShopQuery ShopCmd ShopError) (store : Store)
    (d : Deployment) : Async Running := do
  let worker ← Db.Worker.start d.config.jobs (Shop.worker d.config)
    { txn := store.txn, query := store.query, call := stripePerform d.config d.stripe d.http } d.poll_ms
  try
    let server ← Http.serve (Http.App.serveEffect (Web.router d.config d.web) backend) d.server
    return { port := server.port, stop := do worker.stop; server.stop
             stopOnSignal := fun drain_ms => do server.stopOnSignal drain_ms; worker.stop }
  catch e =>
    worker.stop
    throw e

end Shop.Serve
