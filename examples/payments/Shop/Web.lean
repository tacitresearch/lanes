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
/-- A negative id is no order's, so it matches no route: `404`, before the handler runs. -/
def orderStatus : Route OrderId Unit :=
  .get ("orders" /> Path.int64.refine OrderId.of? (·.val) OrderId.of?_val fun _ _ => OrderId.val_of?)
def stripeWebhook : Route Unit Unit := .post ("stripe" /> .seg "webhook")

end Routes

/-- Typed JSON body for `POST /orders`. -/
lanes_data structure PlaceOrderBody where
  order : OrderId
  amount : Amount
  deriving DecidableEq, Repr, ToJson, FromJson

/-- Typed JSON body for order status and acknowledgement responses. -/
lanes_data structure StatusBody where
  status : String
  deriving DecidableEq, Repr, ToJson, FromJson

/-- What the shop says of an outcome, over HTTP and on the CLI alike: the one table of its
messages. -/
inductive Said where
  /-- Done, or read: `200` and `{"status": text}`; the CLI exits `0`. -/
  | ok (text : String)
  /-- Not done: `status` and an `ErrorBody` (`Response.jsonError`); the CLI exits `1`. -/
  | refused (status : Nat) (text : String)
  deriving DecidableEq, Repr

namespace Said

def placed : Placed → Said
  | .placed => .ok "placed"
  | .refused => .refused 409 "this order was placed under another key"

def status : Option Status → Said
  | some s => .ok (TagName.tagName s)
  | none => .refused 404 "no such order"

def noted : Unit → Said := fun () => .ok "noted"

/-- A typed domain abort: `.keyPayloadMismatch` and `.chargeTaken` are `409`, `.jobTooLarge` is
`422`, each the same on every retry. An order's charge is three numbers, so no request is
answered `.jobTooLarge` today: the arm is there for the type. -/
def error : ShopError → Said
  | .keyPayloadMismatch _ => .refused 409 "idempotency key already used with different order or amount"
  | .chargeTaken _ => .refused 409 "this order's charge is already taken"
  | .jobTooLarge => .refused 422 "the job is too large to queue"

/-- A store call's answer, said by `say`, or its domain abort. A store fault never reaches it:
the endpoint answers `503` (the request changed nothing) or `504` (it may have taken effect, an
earlier step's commit or outside call included) with the sub-router's `formatError`, and the CLI
says so itself. -/
def outcome {α : Type} (say : α → Said) : Except ShopError α → Said
  | .ok a => say a
  | .error e => error e

def response : Said → Response
  | .ok text => Response.ofJson (StatusBody.mk text)
  | .refused status text => Response.jsonError text status

end Said

private def placeMsg : String :=
  "an Idempotency-Key, and a JSON body of an order not negative and an amount above zero"

/-- The key and order of a place request, or the answer that refuses it. Its refusals come before
any store call and are not `Said`'s: a body not declared JSON is `415` (`JsonRefusal`), anything
else missing or malformed `400`. -/
def placeParams (r : Request) : Except Response (String × OrderId × Amount) := do
  let key ← (r.header? "idempotency-key").elim (.error (Response.jsonError placeMsg 400)) .ok
  let body ← (r.decodeJson (α := PlaceOrderBody)).mapError fun
    | .unsupportedMediaType => Response.jsonError JsonRefusal.unsupportedMediaType.message 415
    | .malformed => Response.jsonError placeMsg 400
  return (key, body.order, body.amount)

def webhookEvent (config : Config) (s : Settings) (ctx : Http.Ctx Unit) : Except Response Webhook :=
  let signature := (ctx.request.header? "stripe-signature").getD ""
  if Stripe.verified s.webhookSecret s.tolerance_s ctx.arrived_s signature ctx.request.body then
    match (Stripe.event? ctx.request.body).bind config.hook? with
    | some w => .ok w
    | none => .error (Response.ofJson (StatusBody.mk "ignored"))
  else .error (Response.jsonError "the signature does not verify" 400)

abbrev Router :=
  Http.Router ShopDb ShopError Cmd

def subRouter (config : Config) (s : Settings) :
    Http.SubRouter ShopDb ShopError Cmd where
  name := "shop"
  -- Every error of this API is JSON, a store fault's included. An order placed again under its
  -- Idempotency-Key (`POST /orders`, `Routes.placeOrder`) is placed at most once, so that is how
  -- its client checks a `504`; no other route dedupes by the key.
  formatError := fun req status msg =>
    if status == 504 && (Routes.placeOrder.match? req).isSome then
      Response.jsonError s!"{msg} (send it again under the same Idempotency-Key)" status
    else Response.jsonError msg status
  endpoints := [
    .write "placeOrder" Routes.placeOrder .anon (policy := RoutePolicy.api) fun r => do
      match placeParams r.request with
      | .error resp => return resp
      | .ok (key, order, amount) =>
        return (Said.outcome Said.placed (← Http.HandlerM.cmd (Cmd.place key order amount))).response,
    .read "orderStatus" Routes.orderStatus .anon (policy := RoutePolicy.api) fun r => do
      return (Said.outcome Said.status (← Http.HandlerM.query (statusQuery r.captures))).response,
    .write "stripeWebhook" Routes.stripeWebhook .anon (policy := RoutePolicy.api) fun r => do
      match webhookEvent config s r with
      | .error resp => return resp
      | .ok w =>
        return (Said.outcome Said.noted (← Http.HandlerM.cmd (Cmd.webhook w))).response
  ]

def router (config : Config) (s : Settings) : Router :=
  Http.Router.of [(subRouter config s).mount]

end Shop.Web
