import Shop.Jobs

/-!
The shop over HTTP, in pure functions (`Http.Router`):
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
def orderStatus : TypedRoute Int64 Unit := .get ("orders" /> .int64)
def stripeWebhook : TypedRoute Unit Unit := .post ("stripe" /> .seg "webhook")

end Routes

def answer : Reply → Response
  | .placed => .text "placed\n"
  | .refused => .text "this order was placed under another key\n" 409
  | .status (some s) => .text (TagName.tagName s ++ "\n")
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

private def missingPlaceMsg : String := "an Idempotency-Key, an order and an amount\n"

def placeForm : Form.Parser (Int64 × Int64) := do
  let _ ← Form.required "order" missingPlaceMsg
  let order ← Form.int64 "order" missingPlaceMsg
  let _ ← Form.required "amount" missingPlaceMsg
  let amount ← Form.int64 "amount" missingPlaceMsg
  if 0 ≤ order && 0 < amount then return (order, amount)
  else Form.failOn "order" "a non-negative order and an amount above zero\n"

def placeParams (r : Request) : Except Response (String × Int64 × Int64) := do
  let key ← (r.header? "idempotency-key").elim (.error (.text missingPlaceMsg 400)) .ok
  let (order, amount) ← (Form.runFirst placeForm r missingPlaceMsg).mapError fun msg => .text msg 400
  return (key, order, amount)

def webhookEvent (config : Config) (s : Settings) (ctx : Http.Ctx Unit) : Except Response Webhook :=
  let signature := (ctx.request.header? "stripe-signature").getD ""
  if Stripe.verified s.webhookSecret s.tolerance_s ctx.arrived_s signature ctx.request.body then
    match (Stripe.event? ctx.request.body).bind config.hook? with
    | some w => .ok w
    | none => .error (.text "ignored\n")
  else .error (.text "the signature does not verify\n" 400)

abbrev Router :=
  Http.Router ShopDb ShopCmd ShopError

def subRouter (config : Config) (s : Settings) :
    Http.SubRouter ShopDb ShopCmd Unit ShopError where
  endpoints := [
    .write "placeOrder" Routes.placeOrder .anon RoutePolicy.api fun () () ctx () => do
      match placeParams ctx.request with
      | .error resp => return resp
      | .ok (key, order, amount) =>
        return onOutcome (← Http.RouteProgram.runTxn (ShopCmd.place key order amount)),
    .read "orderStatus" Routes.orderStatus .anon RoutePolicy.api fun order () _ () => do
      return onOutcome (← Http.RouteProgram.runQuery (statusQuery order)),
    .write "stripeWebhook" Routes.stripeWebhook .anon RoutePolicy.api fun () () ctx () => do
      match webhookEvent config s ctx with
      | .error resp => return resp
      | .ok w =>
        return onOutcome (← Http.RouteProgram.runTxn (ShopCmd.webhook w))
  ]

def router (config : Config) (s : Settings) : Router :=
  Http.Router.of (subRouter config s).mount

end Shop.Web
