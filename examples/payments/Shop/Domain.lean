import Shop.Schema

/-!
# A shop that charges each order once

The shop's configuration (`Config`), and its pure transactions on `ShopDb`:
- **Placing an order** (`placeOrder`) runs under the customer's idempotency key
  (`IdempotencyKeys.once`): it adds the order and enqueues its charge in one transaction, and the
  key used again for another order or amount aborts (`ShopError.keyPayloadMismatch`).
- **A webhook** (`webhookTxn`) settles the order its payment was made for: paid, which nothing
  undoes, or declined while not paid.
- **Reading an order's status** (`statusQuery`) cannot fail.

`Cmd` and `cmdHandler` are the commands the router and the CLI issue. The charge worker and
`writes` are in `Shop/Jobs.lean`.
-/

namespace Shop

open Lanes Lanes.Db Lanes.Db.Jobs

/-- How the shop runs, made once at start (`Shop.Serve.config`): how its charge worker works the
outbox, what each order is charged in and to, and its webhook's secret. -/
structure Config where
  /-- How the outbox of charges is worked: attempts, lease and backoff. -/
  jobs : Jobs.Config := { attempts_max := 5, lease_ms := 30000, backoff_ms := 1000 }
  /-- How long an attempt waits for Stripe: under the lease, so that it has ended before another
  worker may claim its charge. -/
  attempt_ms : Nat := 10000
  attempt_lt_lease : attempt_ms < jobs.lease_ms := by decide
  /-- How long the charge worker waits between rounds that find nothing due. -/
  poll_ms : Nat := 1000
  /-- How long after an order was placed its charge is still sent: under the 24 hours Stripe
  keeps an idempotency key. -/
  key_ms : Fin Stripe.keyLifetime_ms := ⟨12 * 3600 * 1000, by decide⟩
  /-- What the shop is called at its Stripe account: before a charge's id in its idempotency
  key, and in the metadata of its payments. Two databases that charge one account take two
  names. -/
  name : Stripe.Name := appName
  /-- The currency of every order. -/
  currency : Currency := ⟨"usd", by decide⟩
  /-- The payment method every order is charged to, where a shop that keeps its customers'
  methods would name each order's. -/
  method : String := "pm_card_visa"
  /-- The customer the method is saved to. -/
  customer : Option String := none
  /-- The secret of the webhook's endpoint at Stripe, `whsec_…`. -/
  webhookSecret : Secret
  /-- How far from the time it arrives a webhook may have been signed, either way: Stripe's
  libraries take five minutes. -/
  tolerance_s : Nat := 300

/-- The charge payload as the outbox stores it: JSON. -/
def chargePayload : Payload Charge := Payload.json

/-- The key of an order's charge in the outbox: one charge for each order. -/
def chargeKey (order : OrderId) : String := s!"charge-{order.val.toInt}"

/-- The outbox of charges. -/
def charges : Queue ShopDb Charge := { ref := ShopDb.chargesRef, payload := chargePayload }

@[simp] theorem charges_ref : charges.ref = ShopDb.chargesRef := rfl

/-- The customers' idempotency keys, each with whether its order was placed. -/
def placed : IdempotencyKeys ShopDb Bool := { ref := ShopDb.placedRef, payload := Payload.bool }

@[simp] theorem placed_ref : placed.ref = ShopDb.placedRef := rfl

/-- What a verified webhook says to the shop: the PaymentIntent Stripe made for a charge of the
shop's, and the status it entered. -/
structure Webhook where
  intent : Stripe.IntentId
  status : Stripe.Status
  charge : Charge
  deriving DecidableEq, Repr, Hashable

/-- Why a command aborts. -/
inductive ShopError where
  /-- The outbox holds a job under the order's id, though the order is not stored: the
  `charges` table has no foreign key to `orders`, so the transaction checks it. -/
  | chargeTaken (order : OrderId)
  /-- The idempotency key was used before for another order or amount. -/
  | keyPayloadMismatch (key : IdempotencyKeys.Key)
  /-- A job's row leaves no headroom in its queue: the same request is refused again. -/
  | jobTooLarge
  deriving DecidableEq, Repr, Hashable

/-- Why the charge of `order` was not enqueued. Its job's id is the order's, so an id taken is a
charge taken. -/
def chargeError (order : OrderId) : Queue.EnqueueError → ShopError
  | .idTaken => .chargeTaken order
  | .noHeadroom => .jobTooLarge

/-- What placing an order answers. -/
inductive Placed where
  | placed
  /-- The order was placed already, under another key. -/
  | refused
  deriving DecidableEq, Repr, Hashable

/-- What an idempotency key records of a request, to tell another payload under it apart. -/
def placeHash (order : OrderId) (amount : Amount) : String :=
  s!"{order.val.toInt}:{amount.val.toInt}"

/-- Add the order and its charge, the job of the order's id due when it is placed, unless the
order is there. A charge that cannot be added aborts the transaction. -/
def addOrder (now_ms : Int64) (order : OrderId) (amount : Amount) : TxnM ShopDb ShopError Bool := do
  if ← ShopDb.ordersRef.insert { id := order, amount, status := .placed } then
    match ← charges.enqueueWithId
        { id := order.val, key := chargeKey order
          work := { order, amount, placed_ms := now_ms }
          due_ms := now_ms, created_at_ms := now_ms } (chargeError order) with
    | .added _ => pure true
    | .already _ => DbM.abort (.chargeTaken order)
  else pure false

/-- Place an order under `key`, rejecting reuse of `key` with a different `(order, amount)`. -/
def placeOrder (key : IdempotencyKeys.Key) (order : OrderId) (amount : Amount) :
    TxnM ShopDb ShopError Placed := do
  let added ← placed.once key.val (placeHash order amount)
    (do let now_ms ← DbM.nowMs; addOrder now_ms order amount)
    (.keyPayloadMismatch key)
  return if added then .placed else .refused

/-- What a webhook about the PaymentIntent `intent` of `amount` makes of order `o`: nothing
unless the order is of that amount; paid once the payment succeeded, which nothing undoes;
declined if not paid yet. -/
def settle (o : Order) (amount : Amount) (status : Stripe.Status) (intent : Stripe.IntentId) :
    Option Order :=
  if o.amount = amount then
    match status with
    | .succeeded => if o.status = .paid then none else some { o with status := .paid, intent }
    | .requiresPaymentMethod =>
      if o.status = .placed then some { o with status := .declined, intent } else none
    | _ => none
  else none

/-- Settle the order the webhook's charge is for (`settle`), if it is stored. -/
def webhookTxn (w : Webhook) : TxnM ShopDb ShopError Unit := do
  match ← ShopDb.ordersRef.get w.charge.order with
  | some o =>
    match settle o w.charge.amount w.status w.intent with
    | some o' => ShopDb.ordersRef.replace_ o'
    | none => pure ()
  | none => pure ()

/-- The status of an order, if it is placed. -/
def statusQuery (order : OrderId) : QueryM ShopDb Empty (Option Status) := do
  return (← ShopDb.ordersRef.get order).map (·.status)

/-- Every transaction the shop's router or CLI commits: placing an order, or handling a webhook.
The charge worker's are `Lease.Cmd`'s. -/
lanes_data inductive Cmd : Type → Type where
  | place (key : IdempotencyKeys.Key) (order : OrderId) (amount : Amount) : Cmd Placed
  | webhook (w : Webhook) : Cmd Unit
  deriving CmdKind

/-- The transaction of each command. -/
def cmdHandler : CmdHandler ShopDb ShopError Cmd where
  run
    | .place key order amount => placeOrder key order amount
    | .webhook w => webhookTxn w

/-- What the pruner deletes: placed keys past their time. A charge row is never pruned, since
every order keeps its charge (`Charged`). -/
def pruneTasks (config : Config) : List (Db.PruneTask ShopDb ShopError) :=
  [Db.PruneTask.keys Shop.placed (name := "prune.placed") (retention_ms := config.key_ms)]

end Shop
