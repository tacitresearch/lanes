import Shop.Migrations
import Shop.Web

/-!
How the shop runs: its `App.Config` made from what the environment set (`app`, pure), its
charge worker bound to Stripe (`workers`), and its one-shot commands (`cli`). `App.run` serves
it, as a worker-only replica too (`--worker-only`). It decides no policy: `stripePerform` reads
the clock and performs what `Config.send` says, and `cli` parses its arguments at the edge, as a
route does, then prints what `Web.Said` says.
-/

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
    match config.send call (← Lanes.Clock.wallMs) with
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

/-- Prints what the shop says of a store call's outcome (`Web.Said`, the table the HTTP routes
answer by), and exits `0` when it is done or read: `placed`, an order's status, or a webhook's
reply as its JSON. -/
private def printOutcome {α : Type} (out : String → IO Unit) (say : α → Web.Said) :
    Db.Outcome ShopError α → IO UInt32
  | .ok a => said (say a)
  | .aborted e => said (Web.Said.error e)
  | .failed _ => out "temporary store failure" *> pure 1
  | .unknown _ => out "outcome unknown" *> pure 1
where
  said : Web.Said → IO UInt32
    | .placed _ => out "placed" *> pure 0
    | .read status => out (TagName.tagName status) *> pure 0
    | .took reply => out (toJson reply).compress *> pure 0
    | .refused _ text => out text *> pure 1

/-- The shop's one-shot commands, `shop cli (status <order> | place <key> <order> <amount>)`,
on a sealed store handle: only read-only queries and `Shop.Cmd` commands, which keep `ShopInv`
(`Shop.cmd_preserves`). Each prints what the HTTP route answers and exits as `printOutcome`
says, or `2` on arguments it does not take. -/
def cli (out : String → IO Unit) (client : App.StoreHandle ShopDb ShopError Cmd) :
    IO UInt32 :=
  match client.args with
  | ["status", rawOrder] =>
    -- An id that is no `OrderId` is an argument the command does not take, as no route matches
    -- `GET /orders/<order>` with it.
    match (Http.Path.parseInt64? rawOrder).bind OrderId.of? with
    | some order =>
      client.query ((statusQuery order).mapError nofun) >>= printOutcome out Web.Said.order
    | none => out "usage: shop cli status <order>, the order not negative" *> pure 2
  | ["place", rawKey, rawOrder, rawAmount] =>
    match IdempotencyKeys.Key.parse rawKey, (Http.Path.parseInt64? rawOrder).bind OrderId.of?,
        (Http.Path.parseInt64? rawAmount).bind Amount.of? with
    | .ok key, some order, some amount =>
      client.command (.place key order amount) >>= printOutcome out (Web.Said.place order)
    | .error why, _, _ => out why.message *> pure 2
    | _, _, _ =>
      out "usage: shop cli place <key> <order> <amount>, the order not negative and the amount above zero"
        *> pure 2
  | _ => out "usage: shop cli (status <order> | place <key> <order> <amount>)" *> pure 2

/-- `shop` as `App.run` serves it under `s`, with no database driver: `Main` adds them. Its
charge worker calls the Stripe account `s.stripe`, and `shop cli` prints its answers to
standard output. -/
def app (s : Setup) : App.Config ShopDb ShopError Cmd :=
  { name := appName.val
    migrations
    writes := Shop.writes s.config
    workers := workers s.config s.stripe
    router := fun _ => Web.router s.config
    env := some s.env
    cli := some (cli IO.println) }

end Shop.Serve
