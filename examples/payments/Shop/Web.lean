import Shop.Jobs

/-!
The shop over HTTP, a JSON API (`Http.Router`):
- `POST /orders`, a JSON body `{"order": …, "amount": …}` under the customer's `Idempotency-Key`,
  places an order.
- `GET /orders/<order>` reads its status.
- `POST /stripe/webhook` takes an event of Stripe's: refused unless Stripe signed it with the
  endpoint's secret (`Stripe.verified`), answered with what it did to its order when it is about
  a payment this shop made (`Config.hook?`), and `ignored` with nothing done when it is not.

Each endpoint has its own reply (`PlacedBody`, `StatusBody`, `HookReply`), and every answer is
said by one table, `Said`, which the CLI prints too.
-/

namespace Shop.Web

open Lanes Lanes.Http Lanes.Db Lanes.Db.Jobs

namespace Routes

/-- `POST /orders`: place an order. -/
def placeOrder : Route Unit Unit := .post (.seg "orders")
/-- `GET /orders/<order>`: an order's status. A negative id is no order's, so it matches no
route: `404`, before the handler runs. -/
def orderStatus : Route OrderId Unit :=
  .get ("orders" /> Path.int64.refine OrderId.of? (·.val) OrderId.of?_val fun _ _ => OrderId.val_of?)
/-- `POST /stripe/webhook`: an event of Stripe's, the endpoint registered at the account. -/
def stripeWebhook : Route Unit Unit := .post ("stripe" /> .seg "webhook")

end Routes

/-- The JSON body of `POST /orders`. -/
lanes_data structure PlaceOrderBody where
  order : OrderId
  amount : Amount
  deriving DecidableEq, Repr, ToJson, FromJson

/-- What `POST /orders` answers when the order is placed, or was placed already under the same
key: `{"placed": <order>}`. -/
lanes_data structure PlacedBody where
  placed : OrderId
  deriving DecidableEq, Repr, ToJson, FromJson

/-- What `GET /orders/<order>` answers: `{"status": "placed"}`, `"paid"` or `"declined"`. -/
lanes_data structure StatusBody where
  status : Status
  deriving DecidableEq, Repr, ToJson, FromJson

/-- What `POST /stripe/webhook` answers when Stripe signed the event. -/
lanes_data inductive HookReply where
  /-- About this shop's payment, and its order entered `status`:
  `{"entered": {"status": "paid"}}`. -/
  | entered (status : Status)
  /-- About this shop's payment, and its order is as it was (`Settled.unchanged`): `"unchanged"`. -/
  | unchanged
  /-- About no payment this shop made, or an event that is not about a PaymentIntent's status
  the shop knows: `"ignored"`. -/
  | ignored
  deriving DecidableEq, Repr, ToJson, FromJson

/-- What a webhook about this shop's payment answers: what it did to its order. -/
def HookReply.ofSettled : Settled → HookReply
  | .entered status => .entered status
  | .unchanged => .unchanged

/-- What the shop says of an outcome, over HTTP and on the CLI alike: the one table of its
answers, an arm for each endpoint's reply and one for every refusal. -/
inductive Said where
  /-- `POST /orders` placed the order: `200` and a `PlacedBody`. -/
  | placed (order : OrderId)
  /-- `GET /orders/<order>` read the order's status: `200` and a `StatusBody`. -/
  | read (status : Status)
  /-- `POST /stripe/webhook` took a signed event: `200` and its `HookReply`. -/
  | took (reply : HookReply)
  /-- Not done: `status` and an `ErrorBody` (`Response.jsonError`); the CLI prints `text` and
  exits `1`. -/
  | refused (status : Nat) (text : String)
  deriving DecidableEq, Repr

/-- Why `POST /orders` is no order to place, before anything is run. -/
inductive PlaceProblem where
  /-- The request has no `Idempotency-Key` header. -/
  | noKey
  /-- The `Idempotency-Key` is no key (`IdempotencyKeys.Key.parse`). -/
  | badKey (why : IdempotencyKeys.KeyError)
  /-- The body is not JSON, or not a `PlaceOrderBody`. -/
  | badBody (why : JsonRefusal)
  deriving DecidableEq, Repr

/-- What a request to `POST /stripe/webhook` is. -/
inductive Hook where
  /-- Signed, and about a payment this shop made. -/
  | event (w : Webhook)
  /-- Signed, and about no payment of this shop's, or not an event about a PaymentIntent's status
  that the shop knows (`Stripe.event?`). -/
  | ignored
  /-- No `Stripe-Signature`, or not signed with the endpoint's secret, or signed too long before
  or after it arrived. -/
  | unsigned
  deriving DecidableEq, Repr

namespace Said

/-- What placing `order` answers. -/
def place (order : OrderId) : Placed → Said
  | .placed => .placed order
  | .refused => .refused 409 "this order was placed under another key"

/-- What reading an order answers: its status, or `404`. -/
def order : Option Status → Said
  | some s => .read s
  | none => .refused 404 "no such order"

/-- What a webhook about this shop's payment answers: what it did to its order. -/
def settled (s : Settled) : Said := .took (.ofSettled s)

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
  | .placed order => Response.ofJson (PlacedBody.mk order)
  | .read status => Response.ofJson (StatusBody.mk status)
  | .took reply => Response.ofJson reply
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
  match request.header? "stripe-signature" with
  | none => .unsigned
  | some signature =>
    if Stripe.verified config.webhookSecret config.tolerance_s (request.arrived_ms / 1000) signature
        request.body then
      -- Signed, the body is Stripe's whatever a proxy made of its `Content-Type`: read as JSON.
      match ((request.text?.bind fun s => (Json.parse s).toOption).bind Stripe.event?).bind
          config.hook? with
      | some w => .event w
      | none => .ignored
    else .unsigned

/-- `GET /orders/<order>`: the order's status as `statusQuery` reads it, or `404`. -/
def orderStatus (order : OrderId) : Http.ReadHandlerM ShopDb ShopError Response := do
  return (Said.order (← Http.HandlerM.total (statusQuery order))).response

/-- The status endpoint shared by the mount and its membership proof. -/
def orderStatusEndpoint : Http.Endpoint ShopDb ShopError Cmd :=
  .read "orderStatus" Routes.orderStatus .anon fun r => orderStatus r.captures

/-- The shop's router, as its sub-router and its proofs name it. -/
abbrev Router :=
  Http.Router ShopDb ShopError Cmd

/-- The shop's routes: one group, anonymous, a JSON API with no CSRF check (`RoutePolicy.api`).
A browser can post to it cross-site, but nothing in the request is a credential a browser adds
by itself (no cookie): a customer's order is guarded by its `Idempotency-Key`, and a webhook by
Stripe's signature. Do not copy the policy onto a route a cookie authenticates. -/
def subRouter (config : Config) : Http.SubRouter ShopDb ShopError Cmd where
  name := "shop"
  defaultPolicy := some (RoutePolicy.api none)
  -- Every error of this API is JSON, a store fault's included. An order placed again under its
  -- Idempotency-Key (`POST /orders`, `Routes.placeOrder`) is placed at most once, so that is how
  -- its client checks a `504`; no other route dedupes by the key.
  formatError := fun req status msg =>
    if status == 504 && (Routes.placeOrder.match? req).isSome then
      Response.jsonError s!"{msg} (send it again under the same Idempotency-Key)" status
    else Response.jsonError msg status
  endpoints := [
    .write "placeOrder" Routes.placeOrder .anon fun r => do
      match placeParams r.request with
      | .error p => return (Said.problem p).response
      | .ok (key, order, amount) =>
        return (Said.outcome (Said.place order) (← Http.HandlerM.cmd (.place key order amount))).response,
    orderStatusEndpoint,
    .write "stripeWebhook" Routes.stripeWebhook .anon fun r => do
      match webhookEvent config r.request with
      | .event w => return (Said.outcome Said.settled (← Http.HandlerM.cmd (.webhook w))).response
      | .ignored => return (Said.took .ignored).response
      | .unsigned => return Said.unsigned.response
  ]

/-- The shop's router: its one sub-router, mounted. -/
def router (config : Config) : Router :=
  Http.Router.of [(subRouter config).mount]

end Shop.Web
