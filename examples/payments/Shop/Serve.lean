import Shop.Web
import Lanes.Services.Postgres

/-!
# Serving the shop

The shop's requests behind the gate, each one's transaction run on PostgreSQL by the typed
store's driver, and the worker of the outbox beside it (`Postgres.Typed.Worker.start`), whose
attempts are payments at Stripe (`Stripe.perform`): the payment `Config.create` makes of the
charge, under `keyPrefix` and the job's id, the same at every attempt (rule 3.4), cut off at
the attempt's deadline. This file only performs (rule 3.9).
-/

namespace Shop.Serve

open Lanes Lanes.Http Lanes.Db Std.Async

structure Deployment where
  config : Config := {}
  web : Web.Settings
  stripe : Stripe.Account
  /-- What comes before a job's id in its idempotency key. Stripe remembers a key by the
  account, so two databases that charge one account take two prefixes. -/
  keyPrefix : String := "shop-"
  server : ServerConfig
  postgres : Postgres.Client.Config
  /-- Each a file's name and its text. -/
  migrations : List (String × String)
  http : Client.Config := {}
  poll_ms : Nat := 1000

/-- A running shop: the server's port, and how to stop the server and the worker. -/
structure Running where
  port : Option UInt16
  stop : Async Unit
  /-- Serve until SIGTERM or SIGINT, wait `drain_ms` for the requests in flight, and stop. -/
  stopOnSignal : (drain_ms : Nat) → Async Unit

/-- The sequence the charges' ids are drawn from, which a migration creates. -/
def ids : Postgres.Sql.Sequence := {}

def nowSeconds : IO Nat :=
  return (← Std.Time.Timestamp.now).toMillisecondsSinceUnixEpoch.toInt.toNat / 1000

/-- Run the migrations not yet run, check the tables and the sequence, and serve; or the
problems that stop it. -/
def start (d : Deployment) : Async (Except (List String) Running) := do
  let problems ← Postgres.Typed.prepare d.postgres schema d.migrations [ids]
  unless problems.isEmpty do return .error problems
  let store : Postgres.Typed.Store (Action ⊕ Jobs.Req) (Reply ⊕ Jobs.Ans Charge) :=
    { pool := ← Postgres.Pool.new d.postgres, handler := Shop.store d.config
      ids := ← Postgres.Typed.Source.new ids, queries := storeQueries d.config }
  let server ← Postgres.Typed.serve (Web.bridge d.web) store d.server
    (arrive := some fun r => return .ok (Web.stamp (← nowSeconds) r))
  let worker ← Postgres.Typed.Worker.start d.config.worker store
    (Stripe.perform d.config.create d.stripe d.keyPrefix d.http) d.poll_ms
  return .ok { port := server.port, stop := do worker.stop; server.stop
               stopOnSignal := fun drain_ms => do server.stopOnSignal drain_ms; worker.stop }

end Shop.Serve
