import Shop.Migrations
import Shop.Web

/-! Everything the shop writes with (`writes`), and how its charge worker asks Stripe. This file only performs. -/

namespace Shop.Serve

open Lanes Lanes.Http Lanes.Db Std.Async

/-- Makes the payment `c` under `key`: what Stripe answered, or why there is no answer, and the
payment may have been made. -/
def stripeExchange (a : Stripe.Account) (key : String) (c : Stripe.Create)
    (config : Client.Config := {}) : Async (Except Client.Failure Stripe.Answer) := do
  return (← Client.exchange (Stripe.call a key c) config).map Stripe.interpret

/-- An attempt of a charge: reads the clock and performs what `Config.send` decides. -/
def stripePerform (config : Config) (a : Stripe.Account) (http : Client.Config := {}) :
    Db.Lease.Call Charge → Nat → Async (Rpc.Reply Stripe.Answer) :=
  fun call deadline_ms => do
    let now ← Std.Time.Timestamp.now
    match config.send call now.toMillisecondsSinceUnixEpoch.toInt.toNat with
    | .send key create =>
      let answer ← stripeExchange a key create
        { http with timeout_ms := min http.timeout_ms deadline_ms }
      return Client.Failure.toReply answer
    | .giveUp answer => return .answer answer

/-- The workers of `Shop.writes`, each with how it calls out: `chargeWorker` exchanges PaymentIntents
with Stripe. `App.Config` and `App.start` check by `rfl` that these are `writes`'s workers. -/
def workers (config : Config) (stripe : Stripe.Account) (http : Client.Config := {}) :
    List (App.BoundWorker ShopDb ShopError) :=
  [{ worker := Shop.chargeWorker config, call := stripePerform config stripe http }]

def appConfig (config : Config) (stripe : Stripe.Account) (settings : Web.Settings)
    (stores : List (App.LinkedStore ShopDb ShopError) := [])
    (env : Option App.EnvConfig := none) :
    App.Config ShopDb ShopError Cmd :=
  { name := appName.val
    schema := ShopDb.schema
    migrations
    writes := Shop.writes config
    workers := workers config stripe
    router := fun _ => Web.router config settings
    stores
    env }

/-- Prints what the shop says of a store call's outcome (`Web.Said`, the table the HTTP routes
answer by), and exits `0` when it is done or read. -/
private def printOutcome {α : Type} (out : String → IO Unit) (say : α → Web.Said) :
    Db.Outcome ShopError α → IO UInt32
  | .ok a => said (say a)
  | .aborted e => said (Web.Said.error e)
  | .failed _ => out "temporary store failure" *> pure 1
  | .unknown _ => out "outcome unknown" *> pure 1
where
  said : Web.Said → IO UInt32
    | .ok text => out text *> pure 0
    | .refused _ text => out text *> pure 1

/-- The number an argument writes, if it is an `Int64` written plainly. -/
private def int64? (s : String) : Option Int64 := Http.Path.parseInt64? s

/-- Sealed admin CLI executed over `App.withStore` (`client.query` and `client.command`), preserving
`ShopInv` (`AllKeyed ∧ Charged`) by type. -/
def runCli (cfg : App.Config ShopDb ShopError Cmd) (args : List String)
    (out : String → IO Unit := IO.println) : IO UInt32 :=
  App.withStore cfg args fun client =>
    match client.args with
    | ["status", rawOrder] =>
      match int64? rawOrder with
      | some raw =>
        -- A negative id is no order's, as `GET /orders/<order>` says.
        match OrderId.of? raw with
        | some order => client.query (statusQuery order) >>= printOutcome out Web.Said.status
        | none => printOutcome out Web.Said.status (.ok none)
      | none => out "usage: shop cli status <order>" *> pure 2
    | ["place", key, rawOrder, rawAmount] =>
      match (int64? rawOrder).bind OrderId.of?, (int64? rawAmount).bind Amount.of? with
      | some order, some amount =>
        client.command (.place key order amount) >>= printOutcome out Web.Said.placed
      | _, _ =>
        out "usage: shop cli place <key> <order> <amount>, the order not negative and the amount above zero"
          *> pure 2
    | _ => out "usage: shop cli (status <order> | place <key> <order> <amount>)" *> pure 2

/-- Entry point shared by `Main` and live operational tests:
- `shop cli ...` runs one-shot commands/queries via `App.withStore`;
- `shop --worker-only [port]` runs background workers, pruners, and ops endpoints with zero public
  routes (`Http.Router.of []`);
- `shop [port]` runs the full HTTP server + workers + pruners. -/
def run (cfg : App.Config ShopDb ShopError Cmd) (args : List String)
    (out : String → IO Unit := IO.println) : IO UInt32 :=
  match args with
  | "cli" :: rest => runCli cfg rest out
  | _ =>
    if args.contains "--worker-only" then
      App.run { cfg with router := fun _ => Http.Router.of [] } (args.filter (· != "--worker-only"))
    else
      App.run cfg args

end Shop.Serve
