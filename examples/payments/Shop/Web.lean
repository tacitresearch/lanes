import Shop.Jobs

/-!
The shop over HTTP, in pure functions (`Http.Effect.EffectRouter`):
- `POST /orders`, a form of `order` and `amount` under the customer's `Idempotency-Key`, places
  an order (`409` on order conflict or `Idempotency-Key` payload mismatch).
- `GET /orders/<order>` reads its status.
- `POST /stripe/webhook` takes an event of Stripe's: refused unless Stripe signed it with the
  endpoint's secret no more than `tolerance_s` before `ctx.arrived_s` (`Stripe.verified`), and
  acknowledged with nothing done when it is not about a payment this shop made (`Config.hook?`).
-/

namespace Shop.Web

open Lanes Lanes.Http Lanes.Db Lanes.Db.Jobs

structure Settings where
  /-- The secret of the webhook's endpoint at Stripe, `whsec_…`. -/
  webhookSecret : Secret
  tolerance_s : Nat := 300

namespace Routes

def placeOrder : TypedRoute Unit Unit := .post (.seg "orders")
def orderStatus : TypedRoute Nat Unit := .get ("orders" /> .nat)
def stripeWebhook : TypedRoute Unit Unit := .post ("stripe" /> .seg "webhook")

end Routes

def Status.name : Status → String
  | .placed => "placed"
  | .paid => "paid"
  | .declined => "declined"

def answer : Reply → Response
  | .placed => .text "placed\n"
  | .refused => .text "this order was placed under another key\n" 409
  | .status (some s) => .text (Status.name s ++ "\n")
  | .status none => .text "no such order\n" 404
  | .noted => .text "noted\n"

/-- Map all 4 `Db.Outcome` cases: `.ok`, typed domain aborts (`.keyPayloadMismatch` / `.chargeTaken`
-> `409`, `.jobError` -> `503`), retryable `.failed` (`503`), and `.unknown` (`504`). -/
def onOutcome : Db.Outcome ShopError Reply → Response
  | .ok reply => answer reply
  | .aborted (.keyPayloadMismatch _) =>
    .text "idempotency key already used with different order or amount\n" 409
  | .aborted (.chargeTaken _) => .text "this order's charge is already taken\n" 409
  | .aborted (.jobError _) | .failed _ => .text "Nothing was changed. Try again.\n" 503
  | .unknown _ =>
    .text "It may or may not have been done. Send it again under the same key.\n" 504

def placeParams (r : Request) : Except Response (String × Int64 × Int64) :=
  match r.header? "idempotency-key", (r.field? "order").bind Payload.int64.decode,
    (r.field? "amount").bind Payload.int64.decode with
  | some key, some order, some amount =>
    if 0 ≤ order && 0 < amount then .ok (key, order, amount)
    else .error (.text "a non-negative order and an amount above zero\n" 400)
  | _, _, _ => .error (.text "an Idempotency-Key, an order and an amount\n" 400)

def webhookEvent (config : Config) (s : Settings) (ctx : Http.Effect.Ctx Unit) : Except Response Webhook :=
  let signature := (ctx.request.header? "stripe-signature").getD ""
  if Stripe.verified s.webhookSecret s.tolerance_s ctx.arrived_s signature ctx.request.body then
    match (Stripe.event? ctx.request.body).bind config.hook? with
    | some w => .ok w
    | none => .error (.text "ignored\n")
  else .error (.text "the signature does not verify\n" 400)

abbrev Router :=
  Http.Effect.EffectRouter ShopQuery ShopCmd Http.Effect.NoExt ShopError

def subRouter (config : Config) (s : Settings) :
    Http.Effect.SubRouter ShopQuery ShopCmd Unit Http.Effect.NoExt ShopError where
  endpoints := [
    .eff "placeOrder" Routes.placeOrder RoutePolicy.api fun () () ctx => do
      match placeParams ctx.request with
      | .error resp => return resp
      | .ok (key, order, amount) =>
        return onOutcome (← Http.Effect.RouteEff.runTxn (ShopCmd.place key order amount)),
    .eff "orderStatus" Routes.orderStatus RoutePolicy.api fun order () _ => do
      if order < 2 ^ 63 then
        return onOutcome (← Http.Effect.RouteEff.runQuery (statusQuery (Int64.ofNat order)))
      else
        return .text "not found\n" 404,
    .eff "stripeWebhook" Routes.stripeWebhook RoutePolicy.api fun () () ctx => do
      match webhookEvent config s ctx with
      | .error resp => return resp
      | .ok w =>
        return onOutcome (← Http.Effect.RouteEff.runTxn (ShopCmd.webhook w))
  ]

def router (config : Config) (s : Settings) : Router :=
  Http.Effect.EffectRouter.empty.mount (subRouter config s)

end Shop.Web
