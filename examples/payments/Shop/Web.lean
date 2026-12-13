import Shop.Jobs

/-!
The shop over HTTP, in pure functions (`Http.Router`):
- `POST /orders`, a JSON body `{"order": …, "amount": …}` under the customer's `Idempotency-Key`,
  places an order (`409` on order conflict or `Idempotency-Key` payload mismatch).
- `GET /orders/<order>` reads its status as JSON.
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

def placeOrder : Route Unit Unit := .post (.seg "orders")
def orderStatus : Route Int64 Unit := .get ("orders" /> .int64)
def stripeWebhook : Route Unit Unit := .post ("stripe" /> .seg "webhook")

end Routes

/-- Typed JSON body for `POST /orders`. -/
lanes_data structure PlaceOrderBody where
  order : Int64
  amount : Int64
  deriving DecidableEq, Repr, ToJson, FromJson

/-- Typed JSON body for order status and acknowledgement responses. -/
lanes_data structure StatusBody where
  status : String
  deriving DecidableEq, Repr, ToJson, FromJson

/-- Typed JSON error body. -/
lanes_data structure ErrorBody where
  error : String
  deriving DecidableEq, Repr, ToJson, FromJson

def jsonError (msg : String) (status : Nat) : Response :=
  Response.ofJson (ErrorBody.mk msg) status

def answer : Reply → Response
  | .placed => Response.ofJson (StatusBody.mk "placed")
  | .refused => jsonError "this order was placed under another key" 409
  | .status (some s) => Response.ofJson (StatusBody.mk (TagName.tagName s))
  | .status none => jsonError "no such order" 404
  | .noted => Response.ofJson (StatusBody.mk "noted")

/-- Map all 4 `Db.Outcome` cases: `.ok`, typed domain aborts (`.keyPayloadMismatch` / `.chargeTaken`
-> `409`; `.jobTooLarge` / `.periodNotPositive` -> `422`, the same on every retry), what another
attempt may get past (`.idCollision` and `.failed`, `503`), and `.unknown` (`504`). The table is of
every `ShopError`, in step with `Serve.runCli`'s: a schedule's errors (`.periodNotPositive`,
`.idCollision`) come of no route here, and an order's charge is too small to be `.jobTooLarge`. -/
def onOutcome : Db.Outcome ShopError Reply → Response
  | .ok reply => answer reply
  | .aborted (.keyPayloadMismatch _) =>
    jsonError "idempotency key already used with different order or amount" 409
  | .aborted (.chargeTaken _) => jsonError "this order's charge is already taken" 409
  | .aborted .jobTooLarge => jsonError "the job is too large to queue" 422
  | .aborted .periodNotPositive => jsonError "every_ms must be positive" 422
  | .aborted .idCollision | .failed _ => jsonError "Nothing was changed. Try again." 503
  | .unknown _ =>
    jsonError "It may or may not have been done. Send it again under the same key." 504

private def missingPlaceMsg : String := "an Idempotency-Key, an order and an amount"

def placeParams (r : Request) : Except Response (String × Int64 × Int64) := do
  let key ← (r.header? "idempotency-key").elim (.error (jsonError missingPlaceMsg 400)) .ok
  let body ← (r.json? (α := PlaceOrderBody)).elim (.error (jsonError missingPlaceMsg 400)) .ok
  if 0 ≤ body.order && 0 < body.amount then return (key, body.order, body.amount)
  else .error (jsonError "a non-negative order and an amount above zero" 400)

def webhookEvent (config : Config) (s : Settings) (ctx : Http.Ctx Unit) : Except Response Webhook :=
  let signature := (ctx.request.header? "stripe-signature").getD ""
  if Stripe.verified s.webhookSecret s.tolerance_s ctx.arrived_s signature ctx.request.body then
    match (Stripe.event? ctx.request.body).bind config.hook? with
    | some w => .ok w
    | none => .error (Response.ofJson (StatusBody.mk "ignored"))
  else .error (jsonError "the signature does not verify" 400)

abbrev Router :=
  Http.Router ShopDb ShopError Cmd

def subRouter (config : Config) (s : Settings) :
    Http.SubRouter ShopDb ShopError Cmd where
  endpoints := [
    .write "placeOrder" Routes.placeOrder .anon RoutePolicy.api fun () () ctx () => do
      match placeParams ctx.request with
      | .error resp => return resp
      | .ok (key, order, amount) =>
        return onOutcome (← Http.RouteM.runCmd (Cmd.place key order amount)),
    .read "orderStatus" Routes.orderStatus .anon RoutePolicy.api fun order () _ () => do
      return onOutcome (← Http.RouteM.runQuery (statusQuery order)),
    .write "stripeWebhook" Routes.stripeWebhook .anon RoutePolicy.api fun () () ctx () => do
      match webhookEvent config s ctx with
      | .error resp => return resp
      | .ok w =>
        return onOutcome (← Http.RouteM.runCmd (Cmd.webhook w))
  ]

def router (config : Config) (s : Settings) : Router :=
  Http.Router.of (subRouter config s).mount

end Shop.Web
