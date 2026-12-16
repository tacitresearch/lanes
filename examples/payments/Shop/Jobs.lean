import Shop.Domain

/-!
The shop's charge worker: how it asks Stripe for a charge's payment (`Config.send`), how it reads
Stripe's answers (`classify`) and webhooks (`Config.hook?`), and what it records when Stripe
answers (`onChargeAnswered`); and `writes`, everything the shop writes with.
-/

namespace Shop

open Lanes Lanes.Db Lanes.Db.Jobs

/-- A payment made, in whatever status, is the charge done: what it comes to, a webhook tells.
A refusal is a repeat while the first is being handled: try again, as after a `429` and an
answer that leaves the payment uncertain. Any other rejection no attempt will mend. The note of
all but a payment made is the status and Stripe's code (`Stripe.note`). -/
def classify : Stripe.Answer → Verdict
  | .made _ _ => .ok
  | .refused status code => .retry (Stripe.note status code)
  | .rejected status code =>
    if status = 429 then .retry (Stripe.note status code) else .fatal (Stripe.note status code)
  | .uncertain status code => .retry (Stripe.note status code)

/-- The charge worker's lease: the outbox's tuning, how long an attempt waits, and `classify`. -/
def Config.lease (config : Config) : Lease.Config Stripe.Answer :=
  { jobs := config.jobs, attempt_ms := config.attempt_ms, attempt_lt_lease := config.attempt_lt_lease
    classify }

/-- The payment Stripe is asked to make for a charge. Its metadata names the shop, the order
and when it was placed. -/
def Config.create (config : Config) (c : Charge) : Stripe.Create :=
  { amount := c.amount.toNat, currency := config.currency, method := config.method
    customer := config.customer
    metadata := [("shop", config.name.val), ("order", Payload.int64.encode c.order.val),
      ("placed_ms", Payload.int64.encode c.placed_ms)] }

/-- What an attempt of a charge does: sends the payment under a key, or answers without
sending. -/
inductive Send where
  /-- Ask Stripe for the payment `create` under the idempotency key `key`. -/
  | send (key : String) (create : Stripe.Create)
  /-- No request is made, and the attempt is answered `answer`. -/
  | giveUp (answer : Stripe.Answer)
  deriving DecidableEq, Repr

/-- The answer of an attempt not sent because Stripe may have forgotten its key: a rejection,
which fails the charge at once (`classify`). -/
def expired : Stripe.Answer := .rejected 400 (some "idempotency_key_expired")

/-- What an attempt of a charge does at `now_ms` by the worker's clock: within `key_ms` of when
the order was placed it sends the payment under the run's idempotency key, and after that it
gives up, since Stripe may have forgotten the key and would take a repeat for a new payment. -/
def Config.send (config : Config) (call : Lease.Call Charge) (now_ms : Nat) : Send :=
  if Stripe.sendable config.key_ms call.work.placed_ms.toNatClampNeg now_ms then
    .send (call.run.key config.name.toKeyName) (config.create call.work)
  else .giveUp expired

/-- The charge a payment was made for, if this shop made it: by its metadata and its amount. -/
def Config.charge? (config : Config) (e : Stripe.Event) : Option Charge :=
  if e.metadata.lookup "shop" = some config.name.val then
    (((e.metadata.lookup "order").bind Payload.int64.decode).bind OrderId.of?).bind fun order =>
      (Amount.ofNat? e.amount).bind fun amount =>
        ((e.metadata.lookup "placed_ms").bind Payload.int64.decode).map (⟨order, amount, ·⟩)
  else none

/-- What an event of Stripe's says to the shop, if its payment is one the shop made. The
account's endpoint is sent every payment's events, another shop's among them. -/
def Config.hook? (config : Config) (e : Stripe.Event) : Option Webhook :=
  (config.charge? e).map (⟨e.intent, e.status, ·⟩)

/-- Saves Stripe's PaymentIntent id on its order, in the lease-fenced transaction that records
the attempt's answer. A charge ends done only with a payment made, so this is how every order
charged comes to name its payment. -/
def onChargeAnswered (j : Job Charge) (a : Stripe.Answer) (_ : Verdict) :
    TxnM ShopDb ShopError Unit :=
  match a with
  | .made intent _ => do
    match ← ShopDb.ordersRef.get j.work.order with
    | some o => ShopDb.ordersRef.replace_ { o with stripeChargeId := some intent }
    | none => pure ()
  | .refused _ _ | .rejected _ _ | .uncertain _ _ => pure ()

/-- The pure half of the charge worker. `Serve.workers` pairs it with how it asks Stripe, and
`App.Config` checks that pairing against `writes` by `rfl`. -/
def chargeWorker (config : Config) : App.Worker ShopDb ShopError where
  W := Charge
  A := Stripe.Answer
  queue := ShopDb.chargesQueue
  lease := config.lease
  onAnswer := onChargeAnswered
  poll_ms := config.poll_ms

/-- Everything the shop writes with: its router's commands, its Stripe charge worker, and the
task of its pruner. -/
def writes (config : Config) : App.Writes ShopDb ShopError Cmd where
  commands := cmdHandler
  workers := [chargeWorker config]
  prunes := pruneTasks config

end Shop
