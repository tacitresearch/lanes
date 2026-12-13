/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Shop.Schema
import Shop.Services.Stripe

/-!
# A shop that charges each order once

Pure `QueryM` / `TxnM` operations on `ShopDb` (`Shop/Schema.lean`):
- **Placing an order** (`placeOrder`) uses `IdempotencyKeys.once` with `requestHash` payload-mismatch
  detection: adds the order and enqueues its charge job (`Jobs.Payload.json`) in one
  `SERIALIZABLE` `TxnM`. Reusing an `Idempotency-Key` with a different `(order, amount)` aborts
  with `ShopError.keyPayloadMismatch`.
- **The charge worker** (`Shop/Jobs.lean`) records a charge done and saves Stripe's PaymentIntent
  id (with its idempotency key as fallback) on the order in one lease-fenced transaction
  (`onChargeFinished`, `onChargeAnswered`).
- **Webhooks** (`webhookTxn`) settle orders matching the shop's name and amount; `paid` is terminal.
-/

namespace Shop

open Lanes Lanes.Db Lanes.Db.Jobs

def chargePayload : Payload Charge := Payload.json

/-- The key of an order's charge in the outbox: one charge for each order. -/
def chargeKey (order : Int64) : String := s!"charge-{order.toInt}"

/-- The outbox of charges. -/
def charges : Queue ShopDb Charge := { ref := ShopDb.chargesRef, payload := chargePayload }

@[simp] theorem charges_ref : charges.ref = ShopDb.chargesRef := rfl

/-- The customers' idempotency keys (`IdempotencyKeys.once` with `requestHash` mismatch detection). -/
def placed : IdempotencyKeys ShopDb Bool := { ref := ShopDb.placedRef, payload := Payload.bool }

@[simp] theorem placed_ref : placed.ref = ShopDb.placedRef := rfl

abbrev Webhook := Payments.Webhook IntentId Charge

inductive ShopError where
  | chargeTaken (order : Int64) -- Separate `charges` table has no SQL FK tying its keys to `orders`.
  | keyPayloadMismatch (key : String)
  /-- A job's row leaves no headroom in its queue: the same request is refused again. -/
  | jobTooLarge
  deriving DecidableEq, Repr, Hashable

/-- Why the charge of `order` was not enqueued. Its job's id is the order's, so an id taken is a
charge taken. -/
def chargeError (order : Int64) : Queue.EnqueueError → ShopError
  | .idTaken => .chargeTaken order
  | .noHeadroom => .jobTooLarge

/-- What placing an order answers. -/
inductive Placed where
  | placed
  /-- The order was placed already, under another key. -/
  | refused
  deriving DecidableEq, Repr, Hashable

/-- Deterministic payload fingerprint for `Idempotency-Key` mismatch detection. -/
def placeHash (order : OrderId) (amount : Amount) : String :=
  s!"{order.val.toInt}:{amount.val.toInt}"

/-- Add the order and its charge, the job of the order's id due when it is placed, unless the
order is there. A charge that cannot be added aborts the transaction. -/
def addOrder (now_ms : Int64) (order : OrderId) (amount : Amount) : TxnM ShopDb ShopError Bool := do
  match ← ShopDb.ordersRef.get order.val with
  | some _ => pure false
  | none =>
    if ← ShopDb.ordersRef.insert { id := order.val, amount, status := .placed, stripeChargeId := none } then
      match ← charges.enqueueWithId
          { id := order.val, key := chargeKey order.val
            work := { order := order.val, amount, placed_ms := now_ms }
            due_ms := now_ms, created_at_ms := now_ms } (chargeError order.val) with
      | .added _ => pure true
      | .already _ => DbM.abort (.chargeTaken order.val)
    else pure false

/-- Place an order under `key`, rejecting reuse of `key` with a different `(order, amount)`. -/
def placeOrder (key : String) (order : OrderId) (amount : Amount) : TxnM ShopDb ShopError Placed := do
  let added ← placed.once key (placeHash order amount)
    (do let now_ms ← DbM.nowMs; addOrder now_ms order amount)
    (.keyPayloadMismatch key)
  return if added then .placed else .refused

/-- What a webhook about a payment of `amount` says of its order: nothing unless the order is
of that amount; paid once the payment succeeded, which nothing undoes; declined if not paid
yet. -/
def settle (o : Order) (amount : Amount) (status : Payments.Status)
    (intentId : Option String := none) : Option Order :=
  if o.amount = amount then
    let cid := intentId.orElse fun _ => o.stripeChargeId
    match status with
    | .succeeded => if o.status = .paid then none else some { o with status := .paid, stripeChargeId := cid }
    | .requiresPaymentMethod =>
      if o.status = .placed then some { o with status := .declined, stripeChargeId := cid } else none
    | _ => none
  else none

def webhookTxn (w : Webhook) : TxnM ShopDb ShopError Unit := do
  match ← ShopDb.ordersRef.get w.params.order with
  | some o =>
    match settle o w.params.amount w.state (some w.id) with
    | some o' => ShopDb.ordersRef.replace_ o'
    | none => pure ()
  | none => pure ()

/-- The status of an order, if it is placed. -/
def statusQuery (order : OrderId) : QueryM ShopDb ShopError (Option Status) := do
  return (← ShopDb.ordersRef.get order.val).map (·.status)

def orderQuery (order : OrderId) : QueryM ShopDb ShopError (Option Order) :=
  ShopDb.ordersRef.get order.val

end Shop
