/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lanes
import Shop.Services.Stripe

/-!
# A shop that charges each order once

Typed schema (`lanes_data schema ShopDb`), `TableMap`, and pure `QueryM` / `TxnM` operations:
- **Placing an order** (`placeOrder`) uses `Keys.onceM` with `requestHash` payload-mismatch
  detection: adds the order and enqueues its charge job (`Jobs.Payload.json`) in one
  `SERIALIZABLE` `TxnM`. Reusing an `Idempotency-Key` with a different `(order, amount)` aborts
  with `ShopError.keyPayloadMismatch`.
- **The charge worker** (`Shop/Jobs.lean`) records a charge done and saves Stripe's PaymentIntent
  id (with its idempotency key as fallback) on the order in one lease-fenced transaction
  (`onChargeFinished`, `onChargeAnswered`).
- **Webhooks** (`webhookTxn`) settle orders matching the shop's name and amount; `paid` is terminal.
- **Migrations** (`migrations`) pin the Day-1 schema and `lanes_ids` sequence via
  `Db.Migration.ofOps`.
-/

namespace Shop

open Lanes Lanes.Db Lanes.Db.Jobs

abbrev IntentId := String

lanes_data structure Charge where
  order : Int64
  amount : Int64
  /-- When the order was placed, in milliseconds since the epoch. -/
  placed_ms : Int64
  deriving DecidableEq, Repr, Hashable, ToJson, FromJson

def chargePayload : Payload Charge := Payload.json

/-- The key of an order's charge in the outbox: one charge for each order. -/
def chargeKey (order : Int64) : String := s!"charge-{order.toInt}"

lanes_data inductive Status where
  | placed
  | paid
  | declined
  deriving DecidableEq, Repr, Hashable, Scalar, TagName

lanes_data structure Order where
  id : Int64
  amount : Int64
  status : Status
  stripeChargeId : Option String := none
  deriving DecidableEq, Repr, Hashable
  table orders key id

lanes_data schema ShopDb where
  orders : Rows orders
  charges : Rows (Jobs.JobRow.tableCodec "charges")
  placed : Rows (Keys.KeyEntry.tableCodec "placed")
  schedules : Rows (Jobs.JobRow.tableCodec "schedules")

/-- Pinned Day-1 migration creating `lanes_ids` and the `orders`, `charges`, `placed`, and `schedules` tables. -/
def migrations : List Db.Migration := [
  Db.Migration.ofOps "0001_initial" [
    .createSequence,
    .createTable {
      name := "orders", key := 1,
      columns := [
        { name := "id", ty := .int },
        { name := "amount", ty := .int },
        { name := "status", ty := .text },
        { name := "stripe_charge_id", ty := .text, nullable := true } ] },
    .createTable {
      name := "charges", key := 1,
      columns := [
        { name := "id", ty := .int },
        { name := "key", ty := .text },
        { name := "work", ty := .text },
        { name := "due_ms", ty := .int },
        { name := "status", ty := .int },
        { name := "attempts", ty := .int },
        { name := "lease", ty := .int },
        { name := "every_ms", ty := .int },
        { name := "note", ty := .text },
        { name := "created_at_ms", ty := .int },
        { name := "runs", ty := .int } ],
      indexes := [
        { name := "by_key", columns := [1], unique := true },
        { name := "by_due", columns := [4, 3, 0] } ] },
    .createTable {
      name := "placed", key := 1,
      columns := [
        { name := "key", ty := .text },
        { name := "request_hash", ty := .text },
        { name := "answer", ty := .text },
        { name := "created_at_ms", ty := .int } ],
      indexes := [{ name := "by_created", columns := [3] }] },
    .createTable {
      name := "schedules", key := 1,
      columns := [
        { name := "id", ty := .int },
        { name := "key", ty := .text },
        { name := "work", ty := .text },
        { name := "due_ms", ty := .int },
        { name := "status", ty := .int },
        { name := "attempts", ty := .int },
        { name := "lease", ty := .int },
        { name := "every_ms", ty := .int },
        { name := "note", ty := .text },
        { name := "created_at_ms", ty := .int },
        { name := "runs", ty := .int } ],
      indexes := [
        { name := "by_key", columns := [1], unique := true },
        { name := "by_due", columns := [4, 3, 0] } ] }
  ]
]

/-- The outbox of charges. -/
def charges : Queue ShopDb Charge := { ref := ShopDb.chargesRef, payload := chargePayload }

@[simp] theorem charges_ref : charges.ref = ShopDb.chargesRef := rfl

/-- The customers' idempotency keys (`Keys.onceM` with `requestHash` mismatch detection). -/
def placed : Keys ShopDb Bool := { ref := ShopDb.placedRef, payload := Payload.bool }

@[simp] theorem placed_ref : placed.ref = ShopDb.placedRef := rfl

/-- Recurring scheduled jobs (`every_ms > 0`). -/
def schedules : Queue ShopDb String := { ref := ShopDb.schedulesRef, payload := Payload.text }

@[simp] theorem schedules_ref : schedules.ref = ShopDb.schedulesRef := rfl

abbrev Webhook := Payments.Webhook IntentId Charge

inductive ShopError where
  | chargeTaken (order : Int64) -- Separate `charges` table has no SQL FK tying its keys to `orders`.
  | keyPayloadMismatch (key : String)
  | jobError (msg : String)
  deriving DecidableEq, Repr, Hashable

inductive Reply where
  | placed
  /-- The order was placed already, under another key. -/
  | refused
  | status (s : Option Status)
  | noted
  deriving DecidableEq, Repr, Hashable

/-- Deterministic payload fingerprint for `Idempotency-Key` mismatch detection. -/
def placeHash (order amount : Int64) : String :=
  s!"{order.toInt}:{amount.toInt}"

/-- Add the order and its charge, the job of the order's id due when it is placed, unless the
order is there. A charge that cannot be added aborts the transaction. -/
def addOrder (now_ms order amount : Int64) : TxnM ShopDb ShopError Bool := do
  match ← ShopDb.ordersRef.get order with
  | some _ => pure false
  | none =>
    if ← ShopDb.ordersRef.insert { id := order, amount, status := .placed, stripeChargeId := none } then
      match ← charges.enqueueWithIdM
          { id := order, key := chargeKey order, work := { order, amount, placed_ms := now_ms },
            due_ms := now_ms, created_at_ms := now_ms } ShopError.jobError with
      | .added _ => pure true
      | .already _ => DbM.abort (.chargeTaken order)
    else pure false

/-- Place an order under `key`, rejecting reuse of `key` with a different `(order, amount)`. -/
def placeOrder (key : String) (order amount : Int64) : TxnM ShopDb ShopError Reply := do
  let added ← placed.onceM key (placeHash order amount)
    (do let now_ms ← DbM.nowMs; addOrder now_ms order amount)
    (.keyPayloadMismatch key)
  return if added then .placed else .refused

/-- What a webhook about a payment of `amount` says of its order: nothing unless the order is
of that amount; paid once the payment succeeded, which nothing undoes; declined if not paid
yet. -/
def settle (o : Order) (amount : Int64) (status : Payments.Status)
    (intentId : Option String := none) : Option Order :=
  if o.amount = amount then
    let cid := intentId.orElse fun _ => o.stripeChargeId
    match status with
    | .succeeded => if o.status = .paid then none else some { o with status := .paid, stripeChargeId := cid }
    | .requiresPaymentMethod =>
      if o.status = .placed then some { o with status := .declined, stripeChargeId := cid } else none
    | _ => none
  else none

def webhookTxn (w : Webhook) : TxnM ShopDb ShopError Reply := do
  match ← ShopDb.ordersRef.get w.params.order with
  | some o =>
    match settle o w.params.amount w.state (some w.id) with
    | some o' => ShopDb.ordersRef.replace_ o'
    | none => pure ()
    pure .noted
  | none => pure .noted

def statusQuery (order : Int64) : QueryM ShopDb ShopError Reply := do
  return .status ((← ShopDb.ordersRef.get order).map (·.status))

def orderQuery (order : Int64) : QueryM ShopDb ShopError (Option Order) :=
  ShopDb.ordersRef.get order

/-- Enqueue a recurring scheduled job (`every_ms > 0`) under `key` (deduplicated on `key`). -/
def scheduleJob (key work : String) (every_ms : Int64) : TxnM ShopDb ShopError Reply := do
  if every_ms ≤ 0 then DbM.abort (.jobError "every_ms must be positive")
  else
    let id ← DbM.freshId
    let now_ms ← DbM.nowMs
    let _ ← schedules.enqueueWithIdM
      { id, key, work, due_ms := now_ms, every_ms, created_at_ms := now_ms }
      ShopError.jobError
    return .noted

def scheduleQuery (key : String) : QueryM ShopDb ShopError (Option (Job String)) :=
  schedules.findM key

/-- The job is under its order's key, and runs once. -/
def Keyed (j : Job Charge) : Prop := j.key = chargeKey j.work.order ∧ j.every_ms = 0

instance : DecidablePred Keyed := fun _ => inferInstanceAs (Decidable (_ = _ ∧ _ = _))

/-- Every row in `ShopDb.charges` is stored under its own `r.id`, and every decoded job is under
its order's key, runs once, and carries its own order/table id. -/
def AllKeyed (db : ShopDb) : Prop :=
  ∀ id r, db.charges.get id = some r →
    r.id = id ∧ ∀ j, charges.decodeJobRow r = some j → Keyed j ∧ j.id = id ∧ j.work.order = id

/-- Every order in `ShopDb.orders` has its corresponding charge row in `ShopDb.charges`. -/
def Charged (db : ShopDb) : Prop :=
  ∀ id o, db.orders.get id = some o →
    ∃ r j, db.charges.get id = some r ∧ charges.decodeJobRow r = some j ∧
      j.id = id ∧ j.work.order = id

/-- Every order in `ShopDb.orders` is stored under its own `o.id`. -/
def OrdersKeyed (db : ShopDb) : Prop :=
  ∀ id o, db.orders.get id = some o → o.id = id

/-- Once an order reaches `.paid`, no transaction ever deletes it, changes its `.paid` status, or
alters its `amount`. -/
def PaidMonotonic (db db' : ShopDb) : Prop :=
  ∀ id o, db.orders.get id = some o → o.status = .paid →
    ∃ o', db'.orders.get id = some o' ∧ o'.status = .paid ∧ o'.amount = o.amount

end Shop
