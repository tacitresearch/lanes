import Shop.Web

/-! Everything the shop writes with (`spec`), and how its charge worker asks Stripe. This file only performs. -/

namespace Shop.Serve

open Lanes Lanes.Http Lanes.Db Std.Async

/-- Makes the payment `c` under `key`: what Stripe answered, or why there is no answer, and the
payment may have been made. -/
def stripeExchange (a : Stripe.Account) (key : String) (c : Stripe.Create)
    (config : Client.Config := {}) : Async (Except Client.Failure Stripe.Answer) := do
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
        | .ok answer => .answer answer
        | .error .unwritable | .error (.noAddress _) | .error (.connect _)
        | .error (.proxyRejected _) | .error (.proxyFailed _) | .error (.tls _) | .error .timedOut
        | .error .incomplete | .error (.broken _) | .error .poolFull | .error .poolClosed
        | .error .noConnection => .unknown
    else
      return .answer (.rejected 400 "idempotency_key_expired")

/-- Execute one attempt of a recurring scheduled task (`schedules`). -/
def schedulePerform (onRun : Db.Lease.Call String → Async Unit := fun _ => pure ()) :
    Db.Lease.Call String → Nat → Async (Rpc.Reply Unit) :=
  fun call _ => do
    onRun call
    return .answer ()

/-- What the pruner deletes: placed keys and terminal schedule rows past their time. A charge row is
never pruned, since every order keeps its charge (`Charged`). -/
def pruneTasks (config : Config) : List (Db.PruneTask ShopDb ShopError) :=
  [ Db.PruneTask.keys Shop.placed (name := "prune.placed") (retention_ms := config.key_ms),
    Db.PruneTask.jobs Shop.schedules (name := "prune.schedules") (retention_ms := config.key_ms) ]

/-- Everything the shop writes with: its router's commands, its Stripe charge worker, its recurring
schedule worker, and the tasks of its pruner. -/
def spec (config : Config) (stripe : Stripe.Account) (http : Client.Config := {})
    (poll_ms : Nat := 1000)
    (onSchedule : Db.Lease.Call String → Async Unit := fun _ => pure ()) :
    App.Spec ShopDb ShopError ShopCmd where
  handler := cmdHandler
  workers := [
    { W := Charge, A := Stripe.Answer, queue := charges, lease := config.lease
      onEnd := onChargeFinished config, onAnswer := onChargeAnswered
      call := stripePerform config stripe http, poll_ms },
    { W := String, A := Unit, queue := schedules, lease := config.scheduleLease
      call := schedulePerform onSchedule, poll_ms } ]
  prunes := pruneTasks config

def appConfig (config : Config) (stripe : Stripe.Account) (settings : Web.Settings)
    (stores : List (App.StoreBackend ShopDb ShopError) := [])
    (env : Option App.EnvConfig := none)
    (poll_ms : Nat := 1000)
    (onSchedule : Db.Lease.Call String → Async Unit := fun _ => pure ()) :
    App.Config ShopDb ShopError ShopCmd :=
  { name := "shop"
    schema := ShopDb.schema
    migrations
    spec := spec config stripe (poll_ms := poll_ms) (onSchedule := onSchedule)
    router := fun _ => Web.router config settings
    stores
    liveTables := []
    env }

private def printOutcome (out : String → IO Unit) : Db.Outcome ShopError Reply → IO UInt32
  | .ok .placed => out "placed" *> pure 0
  | .ok .refused => out "this order was placed under another key" *> pure 1
  | .ok (.status (some s)) => out (TagName.tagName s) *> pure 0
  | .ok (.status none) => out "no such order" *> pure 1
  | .ok .noted => out "noted" *> pure 0
  | .aborted (.keyPayloadMismatch _) =>
    out "idempotency key already used with different order or amount" *> pure 1
  | .aborted (.chargeTaken _) => out "this order's charge is already taken" *> pure 1
  | .aborted (.jobError msg) => out msg *> pure 1
  | .failed _ => out "temporary store failure" *> pure 1
  | .unknown _ => out "outcome unknown" *> pure 1

/-- Sealed admin CLI executed over `App.withStore` (`client.query` and `client.command`), preserving
`ShopInv` (`AllKeyed ∧ Charged`) by type. -/
def runCli (cfg : App.Config ShopDb ShopError ShopCmd) (args : List String)
    (out : String → IO Unit := IO.println) : IO UInt32 :=
  App.withStore cfg args fun client =>
    match client.args with
    | ["status", rawOrder] =>
      match rawOrder.toInt?.map Int64.ofInt with
      | some order => client.query (statusQuery order) >>= printOutcome out
      | none => out "usage: shop cli status <order>" *> pure 2
    | ["place", key, rawOrder, rawAmount] =>
      match rawOrder.toInt?.map Int64.ofInt, rawAmount.toInt?.map Int64.ofInt with
      | some order, some amount =>
        if 0 ≤ order && 0 < amount then
          client.command (.place key order amount) >>= printOutcome out
        else out "order must be non-negative and amount positive" *> pure 2
      | _, _ => out "usage: shop cli place <key> <order> <amount>" *> pure 2
    | ["schedule", key, rawEveryMs] =>
      match rawEveryMs.toInt?.map Int64.ofInt with
      | some every_ms =>
        if 0 < every_ms then
          client.command (.schedule key key every_ms) >>= printOutcome out
        else out "every_ms must be positive" *> pure 2
      | none => out "usage: shop cli schedule <key> <every_ms>" *> pure 2
    | _ =>
      out "usage: shop cli (status <order> | place <key> <order> <amount> | schedule <key> <every_ms>)" *>
        pure 2

/-- Entry point shared by `Main` and live operational tests:
- `shop cli ...` runs one-shot commands/queries via `App.withStore`;
- `shop --worker-only [port]` runs background workers, pruners, and ops endpoints with zero public
  routes (`Http.Router.empty`);
- `shop [port]` runs the full HTTP server + workers + pruners. -/
def run (cfg : App.Config ShopDb ShopError ShopCmd) (args : List String)
    (out : String → IO Unit := IO.println) : IO UInt32 :=
  match args with
  | "cli" :: rest => runCli cfg rest out
  | _ =>
    if args.contains "--worker-only" then
      App.run { cfg with router := fun _ => Http.Router.empty } (args.filter (· != "--worker-only"))
    else
      App.run cfg args

end Shop.Serve
