import Shop.Schema

/-!
# A shop that charges each order once

The shop's pure transactions on `ShopDb`:
- **Placing an order** (`placeOrder`) runs under the customer's idempotency key
  (`IdempotencyKeys.once`): it adds the order and enqueues its charge in one transaction, and the
  key used again for another order or amount aborts (`ShopError.keyPayloadMismatch`).
- **A webhook** (`webhookTxn`) settles the order its payment was made for: paid, which nothing
  undoes, or declined while not paid; it says which (`Settled`).
- **Reading an order's status** (`statusQuery`) cannot fail.

`Cmd` and `cmdHandler` are the commands the router and the CLI issue, and `ShopInv` is the
invariant every write keeps, written once for the checks (`shopInv`). The charge worker and
`writes` are in `Shop/Jobs.lean`. No IO and no HTTP; the proofs are in `Proofs/`, and only
`@[simp]` facts of these definitions are here.
-/

namespace Shop

open Lanes Lanes.Db Lanes.Db.Jobs

/-- The charge payload as the outbox stores it: JSON. -/
def chargePayload : Payload Charge := Payload.json

/-- The key of an order's charge in the outbox: one charge for each order. -/
def chargeKey (order : OrderId) : String := s!"charge-{order.val.toInt}"

/-- The outbox of charges. -/
def charges : Queue ShopDb Charge := { ref := ShopDb.chargesRef, payload := chargePayload }

@[simp] theorem charges_ref : charges.ref = ShopDb.chargesRef := rfl

/-- What placing an order answers, and what its idempotency key records. -/
lanes_data inductive Placed where
  /-- The order is placed, with its charge. -/
  | placed
  /-- The order was placed already, under another key. -/
  | refused
  deriving DecidableEq, Repr, Hashable, ToJson, FromJson

/-- The customers' idempotency keys, each with what its request was answered. -/
def placed : IdempotencyKeys ShopDb Placed := { ref := ShopDb.placedRef, payload := Payload.json }

@[simp] theorem placed_ref : placed.ref = ShopDb.placedRef := rfl

/-- What a verified webhook says to the shop: the PaymentIntent Stripe made for a charge of the
shop's, and the status it entered. -/
structure Webhook where
  /-- The PaymentIntent the event is about. -/
  intent : Stripe.IntentId
  /-- The status the PaymentIntent entered. -/
  status : Stripe.Status
  /-- The charge the shop made the PaymentIntent for, by its metadata (`Config.charge?`). -/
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

/-- What an idempotency key records of a request, to tell another payload under it apart. -/
def placeHash (order : OrderId) (amount : Amount) : String :=
  s!"{order.val.toInt}:{amount.val.toInt}"

/-- Add the order and its charge, the job of the order's id due when it is placed, unless the
order is there. A charge that cannot be added aborts the transaction. -/
def addOrder (now_ms : Int64) (order : OrderId) (amount : Amount) :
    TxnM ShopDb ShopError Placed := do
  if ← ShopDb.ordersRef.insert { id := order, amount, status := .placed } then
    match ← charges.enqueueWithId
        { id := order.val, key := chargeKey order
          work := { order, amount, placed_ms := now_ms }
          due_ms := now_ms, created_at_ms := now_ms } (chargeError order) with
    | .added _ => pure .placed
    | .already _ => DbM.abort (.chargeTaken order)
  else pure .refused

/-- Place an order under `key`, rejecting reuse of `key` with a different `(order, amount)`. -/
def placeOrder (key : IdempotencyKeys.Key) (order : OrderId) (amount : Amount) :
    TxnM ShopDb ShopError Placed :=
  placed.once key.val (placeHash order amount)
    (do let now_ms ← DbM.nowMs; addOrder now_ms order amount)
    (.keyPayloadMismatch key)

/-- What a webhook about the PaymentIntent `intent` of `amount` makes of order `o`: nothing
unless the order is of that amount; paid once the payment succeeded, which nothing undoes;
declined if not paid yet. -/
def settle (o : Order) (amount : Amount) (status : Stripe.Status) (intent : Stripe.IntentId) :
    Option Order :=
  if o.amount = amount then
    match status with
    | .succeeded => if o.status = .paid then none else some { o with status := .paid, stripeChargeId := some intent }
    | .requiresPaymentMethod =>
      if o.status = .placed then some { o with status := .declined, stripeChargeId := some intent } else none
    | _ => none
  else none

/-- What a webhook did to the order its charge is for. -/
inductive Settled where
  /-- The order entered `status`: paid, or declined. -/
  | entered (status : Status)
  /-- The order is as it was: not stored, of another amount, already in what the payment says,
  paid when the payment says declined (nothing unpays an order), or the payment's status is one
  the shop does not act on. -/
  | unchanged
  deriving DecidableEq, Repr, Hashable

/-- Settle the order the webhook's charge is for (`settle`), if it is stored, and say what it
did. -/
def webhookTxn (w : Webhook) : TxnM ShopDb ShopError Settled := do
  match ← ShopDb.ordersRef.get w.charge.order with
  | some o =>
    match settle o w.charge.amount w.status w.intent with
    | some o' => do ShopDb.ordersRef.replace_ o'; return .entered o'.status
    | none => return .unchanged
  | none => return .unchanged

/-- The status of an order, if it is placed. -/
def statusQuery (order : OrderId) : QueryM ShopDb Empty (Option Status) := do
  return (← ShopDb.ordersRef.get order).map (·.status)

/-- Every transaction the shop's router or CLI commits: placing an order, or handling a webhook.
The charge worker's are `Lease.Cmd`'s. -/
lanes_data inductive Cmd : Type → Type where
  | place (key : IdempotencyKeys.Key) (order : OrderId) (amount : Amount) : Cmd Placed
  | webhook (w : Webhook) : Cmd Settled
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

/-! ## The invariant every write keeps -/

/-- The job is under its order's key, and runs once. -/
def Keyed (j : Job Charge) : Prop := j.key = chargeKey j.work.order ∧ j.every_ms = 0
  deriving Decidable

/-- Every row of `ShopDb.charges` is stored under its own id, and every job that decodes from one
is under its order's key, runs once, and has the row's id, its order's. -/
def AllKeyed (db : ShopDb) : Prop :=
  db.charges.EveryEntry fun id r =>
    r.id = id ∧ ∀ j ∈ charges.decodeJobRow r, Keyed j ∧ j.id = id ∧ j.work.order.val = id
  deriving Decidable

/-- Every order of `ShopDb.orders` has its charge in `ShopDb.charges`, under the order's id. -/
def Charged (db : ShopDb) : Prop :=
  db.orders.EveryEntry fun id _ =>
    ∃ r ∈ db.charges.get id.val, ∃ j ∈ charges.decodeJobRow r, j.id = id.val ∧ j.work.order = id
  deriving Decidable

/-- Every order of `ShopDb.orders` is stored under its own `o.id` (`TableRef.Keyed`). Every state
a database stores has it (`TableRef.keyed_of_stores`), but the preservation proofs quantify over
every typed state, so it is a conjunct of `ShopInv` until a preservation may assume a stored
pre-state (known-limit #1207). -/
def OrdersKeyed (db : ShopDb) : Prop := ShopDb.ordersRef.Keyed db
  deriving Decidable

/-- The shop's invariant: every charge row is keyed by its order and runs once, every order has
its charge, and every order is stored under its own id. -/
def ShopInv (db : ShopDb) : Prop := AllKeyed db ∧ Charged db ∧ OrdersKeyed db
  deriving Decidable

/-- `ShopInv`, as the model check and the counterexample search check it. -/
def shopInv : Invariant ShopDb :=
  { name := "every order has its charge, under its own key, run once", holds := ShopInv }

end Shop
