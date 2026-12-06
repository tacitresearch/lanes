/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lanes
import Shop.Services.Stripe

/-!
# A shop that charges each order once

Typed schema (`lanes_data schema ShopDb`), `TableMap`, and pure `QueryME` / `TxnME` operations:
- **Placing an order** (`placeOrder`) uses `Once.Keys.onceM` with `requestHash` payload-mismatch
  detection: adds the order and enqueues its charge job (`Jobs.Payload.ofJson`) in one
  `SERIALIZABLE` `TxnME`. Reusing an `Idempotency-Key` with a different `(order, amount)` aborts
  with `ShopError.keyPayloadMismatch`.
- **The outbox worker** (`Shop/Jobs.lean`) runs `Jobs.Queue.handlerWithM` with an atomic
  `onChargeFinished` saga hook that marks the charge job done and saves `stripe_charge_id` on
  `orders` in one `SERIALIZABLE` transaction.
- **Webhooks** (`webhookTxn`) settle orders matching the shop's name and amount; `paid` is terminal.
- **DDL** is generated directly from `ShopDb.schema` via `Migration.ofOps` (no hand-written SQL
  or unused `lanes_ids` sequence).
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

def chargePayload : Payload Charge := Payload.ofJson

/-- The outbox of charges. -/
def charges : Queue Charge := { name := "charges", payload := chargePayload }

/-- The key of an order's charge in the outbox: one charge for each order. -/
def chargeKey (order : Int64) : String := s!"charge-{order.toInt}"

lanes_data inductive Status where
  | placed
  | paid
  | declined
  deriving DecidableEq, Repr, Hashable, Scalar

lanes_data structure Order where
  id : Int64
  amount : Int64
  status : Status
  stripeChargeId : Option String := none
  deriving DecidableEq, Repr, Hashable
  table orders key id

/-- The customers' idempotency keys (`Once.Keys` `*M` with `requestHash` mismatch detection). -/
def placed : Keys Bool := { name := "placed", payload := Payload.bool }

lanes_data schema ShopDb where
  orders : Int64 => Order := orders
  charges : Int64 => Jobs.JobRow := Jobs.JobRow.tableCodec "charges"
  placed : String => Keys.KeyEntry := Keys.KeyEntry.tableCodec "placed"

instance : Hashable ShopDb where
  hash db := mixHash (hash db.orders) (mixHash (hash db.charges) (hash db.placed))

/-- Initial migration generated directly from `ShopDb.schema` via `Migration.ofOps` (zero unused
`lanes_ids` sequence). -/
def first : Db.Migration :=
  Db.Migration.ofOps "0001_shop.sql" (ShopDb.schema.map .createTable)

def migrations : List Db.Migration := [first]

def postgresMigrations : List (String × String) :=
  Db.Migration.postgresFiles migrations

abbrev Webhook := Payments.Webhook IntentId Charge

inductive ShopError where
  | chargeTaken (order : Int64)
  | keyPayloadMismatch (key : String)
  | jobError (msg : String)
  deriving DecidableEq, Repr, Hashable

abbrev ShopQuery := QueryME ShopDb ShopError
abbrev ShopTxn := TxnME ShopDb ShopError

inductive Action where
  /-- Place an order, under the customer's idempotency key. -/
  | place (key : String) (order amount : Int64)
  | webhook (w : Webhook)
  | status (order : Int64)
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
def addOrder (now_ms order amount : Int64) : ShopTxn Bool := do
  match ← ShopDb.ordersRef.get order with
  | some _ => pure false
  | none =>
    if ← ShopDb.ordersRef.insert { id := order, amount, status := .placed, stripeChargeId := none } then
      match ← charges.enqueueWithIdM ShopDb.chargesRef order (chargeKey order)
          { order, amount, placed_ms := now_ms } now_ms 0 now_ms ShopError.jobError with
      | .added _ => pure true
      | .already _ => DbM.abort (.chargeTaken order)
    else pure false

/-- Place an order under `key`, rejecting reuse of `key` with a different `(order, amount)`. -/
def placeOrder (key : String) (order amount : Int64) : ShopTxn Reply := do
  let added ← placed.onceM ShopDb.placedRef key (placeHash order amount)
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

def webhookTxn (w : Webhook) : ShopTxn Reply := do
  match ← ShopDb.ordersRef.get w.params.order with
  | some o =>
    match settle o w.params.amount w.state (some w.id) with
    | some o' => discard <| ShopDb.ordersRef.replace o'
    | none => pure ()
    pure .noted
  | none => pure .noted

def statusQuery (order : Int64) : ShopQuery Reply := do
  return .status ((← ShopDb.ordersRef.get order).map (·.status))

def orderQuery (order : Int64) : ShopQuery (Option Order) :=
  ShopDb.ordersRef.get order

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

end Shop
