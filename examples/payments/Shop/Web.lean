import Shop

/-!
The shop over HTTP, in pure functions: a request becomes one of the shop's transactions or is
answered at once, and a transaction's answer becomes a response.

- `POST /orders`, a form of `order` and `amount` under the customer's `Idempotency-Key`, places
  an order.
- `GET /orders/<order>` reads its status.
- `POST /stripe/webhook` takes an event of Stripe's: refused unless Stripe signed it with the
  endpoint's secret no more than `tolerance_s` before it arrived (`Stripe.verified`), and
  acknowledged with nothing done when it is not about a payment this shop made
  (`Config.hook?`).
-/

namespace Shop.Web

open Lanes Lanes.Http Lanes.Db Lanes.Db.Jobs

structure Settings where
  /-- The secret of the webhook's endpoint at Stripe, `whsec_…`. -/
  webhookSecret : Secret
  tolerance_s : Nat := 300

def arrivedHeader : String := "x-shop-arrived-s"

/-- The time a request arrived, in seconds since the epoch, as the server writes it. One a
client sends is dropped. -/
def stamp (now_s : Nat) (r : Request) : Request :=
  { r with headers := r.headers.filter (·.1 != arrivedHeader) ++ [(arrivedHeader, toString now_s)] }

def place (r : Request) : Except Response Action :=
  match r.header? "idempotency-key", (r.field? "order").bind Payload.int64.decode,
    (r.field? "amount").bind Payload.int64.decode with
  | some key, some order, some amount =>
    if 0 < amount then .ok (.place key order amount) else .error (.text "an amount above zero\n" 400)
  | _, _, _ => .error (.text "an Idempotency-Key, an order and an amount\n" 400)

def webhook (config : Config) (s : Settings) (r : Request) : Except Response Action :=
  match (r.header? arrivedHeader).bind Http.decimal? with
  | none => .error (.text "the time the request arrived is not known\n" 500)
  | some now_s =>
    let signature := (r.header? "stripe-signature").getD ""
    if Stripe.verified s.webhookSecret s.tolerance_s now_s signature r.body then
      match (Stripe.event? r.body).bind config.hook? with
      | some w => .ok (.webhook w)
      | none => .error (.text "ignored\n")
    else .error (.text "the signature does not verify\n" 400)

def action (config : Config) (s : Settings) (r : Request) : Except Response Action :=
  match r.method, r.path with
  | .post, ["orders"] => place r
  | .get, ["orders", order] =>
    match Payload.int64.decode order with
    | some order => .ok (.status order)
    | none => .error (.text "not found\n" 404)
  | .post, ["stripe", "webhook"] => webhook config s r
  | _, _ => .error (.text "not found\n" 404)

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
def bridge (config : Config) (s : Settings) : Bridge (Relay.sig (Action ⊕ Req) (Reply ⊕ Ans Charge)) where
  decode id r := (action config s r).map fun a => .request id (.inl a)
  encode
    | .answered id (.inl reply) => some (id, answer reply)
    | .answered id (.inr _) => some (id, .text "not a request of the shop\n" 500)
    | .failed id => some (id, .text "Nothing was changed. Try again.\n" 503)
    | .unknown id =>
      some (id, .text "It may or may not have been done. Send it again under the same key.\n" 504)
    | .call _ => none

end Shop.Web
