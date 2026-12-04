import Shop.Domain

/-!
The shop over HTTP, in pure functions (`Http.Router`): a request becomes one of the shop's
transactions or is answered at once, and a transaction's answer becomes a response.

- `POST /orders`, a form of `order` and `amount` under the customer's `Idempotency-Key`, places
  an order.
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

def placeOrder : Route Unit := .post (.seg "orders")
def orderStatus : Route Nat := .get ("orders" /> .nat)
def stripeWebhook : Route Unit := .post ("stripe" /> .seg "webhook")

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

/-- A call that failed did nothing. One whose result is unknown may have committed: an order
sent again under its key is placed once, and Stripe sends a webhook again. -/
def onResult : Db.Result Reply → Response
  | .committed reply => answer reply
  | .failed _ => .text "Nothing was changed. Try again.\n" 503
  | .unknown =>
    .text "It may or may not have been done. Send it again under the same key.\n" 504

def placeAction (r : Request) : Except Response Action :=
  match r.header? "idempotency-key", (r.field? "order").bind Payload.int64.decode,
    (r.field? "amount").bind Payload.int64.decode with
  | some key, some order, some amount =>
    if 0 ≤ order && 0 < amount then .ok (.place key order amount)
    else .error (.text "a non-negative order and an amount above zero\n" 400)
  | _, _, _ => .error (.text "an Idempotency-Key, an order and an amount\n" 400)

def webhookAction (config : Config) (s : Settings) (ctx : Http.Ctx Unit) : Except Response Action :=
  let signature := (ctx.request.header? "stripe-signature").getD ""
  if Stripe.verified s.webhookSecret s.tolerance_s ctx.arrived_s signature ctx.request.body then
    match (Stripe.event? ctx.request.body).bind config.hook? with
    | some w => .ok (.webhook w)
    | none => .error (.text "ignored\n")
  else .error (.text "the signature does not verify\n" 400)

def router (config : Config) (s : Settings) : Router Unit Action Reply where
  endpoints := [
    Endpoint.txnRaw Routes.placeOrder (fun () ctx => do
      let act ← placeAction ctx.request
      .ok (act, onResult)) (RoutePolicy.api),
    Endpoint.queryRaw Routes.orderStatus (fun order _ =>
      if order < 2 ^ 63 then .ok (.status (Int64.ofNat order), onResult)
      else .error (.text "not found\n" 404)) (RoutePolicy.api),
    Endpoint.txnRaw Routes.stripeWebhook (fun () ctx => do
      let act ← webhookAction config s ctx
      .ok (act, onResult)) (RoutePolicy.api)
  ]

end Shop.Web
