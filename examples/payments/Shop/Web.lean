import Shop.Jobs

/-!
The shop over HTTP, a JSON API (`Http.Router`):
- `POST /orders`, a JSON body `{"order": …, "amount": …}` under the customer's `Idempotency-Key`,
  places an order.
- `GET /orders/<order>` reads its status.
- `POST /stripe/webhook` takes an event of Stripe's: refused unless Stripe signed it with the
  endpoint's secret (`Stripe.verified`), and acknowledged with nothing done when it is not about
  a payment this shop made (`Config.hook?`).

Every answer is said by one table, `Said`, which the CLI prints too.
-/

namespace Shop.Web

open Lanes Lanes.Http Lanes.Db Lanes.Db.Jobs

namespace Routes

/-- `POST /orders`: place an order. -/
def placeOrder : Route Unit Unit := .post (.seg "orders")
/-- `GET /orders/<order>`: an order's status. -/
def orderStatus : Route Int64 Unit := .get ("orders" /> .int64)
/-- `POST /stripe/webhook`: an event of Stripe's, the endpoint registered at the account. -/
def stripeWebhook : Route Unit Unit := .post ("stripe" /> .seg "webhook")

end Routes

/-- The JSON body of `POST /orders`. -/
lanes_data structure PlaceOrderBody where
  order : OrderId
  amount : Amount
  deriving DecidableEq, Repr, ToJson, FromJson

/-- What the shop answers when a request is done or read: the API's whole vocabulary. -/
lanes_data inductive Reply where
  /-- An order placed, or placed already under the same key. -/
  | placed
  /-- An order paid. -/
  | paid
  /-- An order whose payment was declined, and not paid since. -/
  | declined
  /-- A webhook acted on. -/
  | noted
  /-- A webhook about a payment that is no order of this shop's. -/
  | ignored
  deriving DecidableEq, Repr, TagName, ToJson, FromJson

/-- An order's status as the API says it. -/
def Reply.ofStatus : Status → Reply
  | .placed => .placed
  | .paid => .paid
  | .declined => .declined

/-- The JSON body of an answer that is done or read: `{"status": "placed"}`. -/
lanes_data structure StatusBody where
  status : Reply
  deriving DecidableEq, Repr, ToJson, FromJson

/-- What the shop says of an outcome, over HTTP and on the CLI alike: the one table of its
answers. -/
inductive Said where
  /-- Done, or read: `200` and a `StatusBody`; the CLI prints the reply and exits `0`. -/
  | ok (reply : Reply)
  /-- Not done: `status` and an `ErrorBody` (`Response.jsonError`); the CLI prints `text` and
  exits `1`. -/
  | refused (status : Nat) (text : String)
  deriving DecidableEq, Repr

/-- Why `POST /orders` is no order to place, before anything is run. -/
inductive PlaceProblem where
  | noKey
  | badKey (why : IdempotencyKeys.KeyError)
  | badBody (why : JsonRefusal)
  deriving DecidableEq, Repr

/-- What a request to `POST /stripe/webhook` is. -/
inductive Hook where
  /-- Signed, and about a payment this shop made. -/
  | event (w : Webhook)
  /-- Signed, and about no payment of this shop's, or an event the shop does not act on. -/
  | ignored
  /-- Not signed with the endpoint's secret, or signed too long before or after it arrived. -/
  | unsigned
  deriving DecidableEq, Repr

namespace Said

/-- What placing an order answers. -/
def placed : Placed → Said
  | .placed => .ok .placed
  | .refused => .refused 409 "this order was placed under another key"

/-- What reading an order answers: its status, or `404`. -/
def status : Option Status → Said
  | some s => .ok (.ofStatus s)
  | none => .refused 404 "no such order"

/-- What a webhook acted on answers. -/
def noted : Unit → Said
  | () => .ok .noted

/-- What a request to `POST /orders` that is no order answers, saying which part is wrong: `415`
for a body not declared JSON, else `400`. -/
def problem : PlaceProblem → Said
  | .noKey => .refused 400 "an Idempotency-Key header is required"
  | .badKey why => .refused 400 why.message
  | .badBody .unsupportedMediaType =>
    .refused JsonRefusal.unsupportedMediaType.status JsonRefusal.unsupportedMediaType.message
  | .badBody .malformed =>
    .refused 400 "the body is not JSON of an order not negative and an amount above zero"

/-- What a webhook Stripe did not sign answers. -/
def unsigned : Said := .refused 400 "the signature does not verify"

/-- A typed domain abort: `.keyPayloadMismatch` and `.chargeTaken` are `409`, `.jobTooLarge` is
`422`, each the same on every retry. An order's charge is three numbers, so no request is
answered `.jobTooLarge` today: the arm is there for the type. -/
def error : ShopError → Said
  | .keyPayloadMismatch _ => .refused 409 "idempotency key already used with different order or amount"
  | .chargeTaken _ => .refused 409 "this order's charge is already taken"
  | .jobTooLarge => .refused 422 "the job is too large to queue"

/-- A command's answer, said by `say`, or its domain abort. A store fault never reaches it: the
endpoint answers `503` (the request changed nothing) or `504` (it may have taken effect, an
earlier step's commit or outside call included) with the sub-router's `formatError`, and the CLI
says so itself. -/
def outcome {α : Type} (say : α → Said) : Except ShopError α → Said
  | .ok a => say a
  | .error e => error e

/-- The HTTP response of what is said. -/
def response : Said → Response
  | .ok reply => Response.ofJson (StatusBody.mk reply)
  | .refused status text => Response.jsonError text status

end Said

/-- The key and the order of `POST /orders`, read once, or what is wrong with them. -/
def placeParams (r : Request) : Except PlaceProblem (IdempotencyKeys.Key × OrderId × Amount) := do
  let raw ← (r.header? "idempotency-key").elim (.error .noKey) .ok
  let key ← (IdempotencyKeys.Key.parse raw).mapError .badKey
  let body ← (r.decodeJson (α := PlaceOrderBody)).mapError .badBody
  return (key, body.order, body.amount)

/-- What a request to the webhook is: verified against the raw body and the time the server
stamped on the request, then read as an event about a payment of this shop's. -/
def webhookEvent (config : Config) (request : Request) : Hook :=
  let signature := (request.header? "stripe-signature").getD ""
  if Stripe.verified config.webhookSecret config.tolerance_s (request.arrived_ms / 1000) signature
      request.body then
    -- Signed, the body is Stripe's whatever a proxy made of its `Content-Type`: read as JSON.
    match ((request.text?.bind fun s => (Json.parse s).toOption).bind Stripe.event?).bind config.hook? with
    | some w => .event w
    | none => .ignored
  else .unsigned

/-- The shop's router, as its sub-router and its proofs name it. -/
abbrev Router :=
  Http.Router ShopDb ShopError Cmd

/-- The shop's routes: one group, anonymous, a JSON API with no CSRF check (`RoutePolicy.api`),
since no browser posts to it. -/
def subRouter (config : Config) : Http.SubRouter ShopDb ShopError Cmd where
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
      | .error p => return (Said.problem p).response
      | .ok (key, order, amount) =>
        return (Said.outcome Said.placed (← Http.HandlerM.cmd (.place key order amount))).response,
    .read "orderStatus" Routes.orderStatus .anon (policy := RoutePolicy.api) fun r => do
      -- A negative id is no order's: a capture refined to `OrderId` waits on the library.
      match OrderId.of? r.captures with
      | none => return (Said.status none).response
      | some order => return (Said.status (← Http.HandlerM.total (statusQuery order))).response,
    .write "stripeWebhook" Routes.stripeWebhook .anon (policy := RoutePolicy.api) fun r => do
      match webhookEvent config r.request with
      | .event w => return (Said.outcome Said.noted (← Http.HandlerM.cmd (.webhook w))).response
      | .ignored => return (Said.ok .ignored).response
      | .unsigned => return Said.unsigned.response
  ]

/-- The shop's router: its one sub-router, mounted. -/
def router (config : Config) : Router :=
  Http.Router.of [(subRouter config).mount]

end Shop.Web
