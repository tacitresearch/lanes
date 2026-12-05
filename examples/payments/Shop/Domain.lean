/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lanes
import Shop.Services.Stripe

/-!
# A shop that charges each order once

The shop keeps its orders in PostgreSQL through the typed store (`Lanes/Db/`), and charges each
through a payment service (`Shop/Services/Stripe.lean`) from an outbox (`Lanes/Db/Jobs.lean`):

- **Placing an order** is one transaction under the customer's idempotency key
  (`Keys.once`): it adds the order and, in the same transaction, a charge to the outbox: the
  job of the order's id, under the key `charge-<order>`, due at once. If the charge cannot be
  added, the transaction aborts. A request that arrives twice, or whose `COMMIT` was lost and that
  runs again, places the order once; an order placed twice under two keys is refused the second
  time.
- **The worker** (`Lanes/Db/Worker.lean`) makes each charge with the job's run as the payment's
  idempotency key, again after a backoff while the service refuses for now or does not answer,
  and again under the same key after a restart. A charge Stripe rejects (a `401`, a `400`) is
  failed at once, and its job's note is the status and Stripe's error code (`classify`). A
  charge failed so is not an order unpaid: an earlier attempt may have made the payment, and
  only a webhook says what became of it. Its
  attempt is named by the job and its lease, not by a counter that a restart sets back. The payment is a PaymentIntent at Stripe
  (`Config.create`), with the shop's name, the order and when it was placed in its metadata.
  A charge is sent only within `Config.key_ms` of its order's placing (`Stripe.sendable`):
  Stripe forgets a key after 24 hours, and a charge that old is left failed, for a person to
  resolve, since a repeat would be a second payment.
- **An order is paid** only by a webhook's transaction that says its payment succeeded; a
  webhook that says it was declined declines an order not yet paid. The answer to a charge says
  only that the payment exists. A webhook counts only when its payment carries this shop's name
  (`Config.hook?`), and only for an order of the payment's amount (`settle`): Stripe sends an
  endpoint the events of every payment of the account.
- **An order's status** is read by a query (`status`, named in `queries`).

`Shop/Web.lean` is the shop over HTTP and `Shop/Serve.lean` runs it on PostgreSQL and Stripe.

`Proofs/Domain.lean` proves that the service makes at most one payment for each order, in every
run, with restarts (`Shop.charged_at_most_once`).
-/

namespace Shop

open Lanes Lanes.Db Lanes.Db.Jobs

abbrev IntentId := String

lanes_data structure Charge where
  order : Int64
  amount : Int64
  /-- When the order was placed, in milliseconds since the epoch. -/
  placed_ms : Int64
  deriving DecidableEq, Repr, Hashable, Sample

def chargePayload : Payload Charge :=
  (Payload.pair Payload.int64 (Payload.pair Payload.int64 Payload.int64 Payload.int64_colon)
    Payload.int64_colon).iso (fun c => (c.order, c.amount, c.placed_ms)) (fun p => ⟨p.1, p.2.1, p.2.2⟩)
    (fun _ => rfl)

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
  deriving DecidableEq, Repr, Hashable
  table orders key id

def boolPayload : Payload Bool where
  encode b := if b then "1" else "0"
  decode s := if s = "1" then some true else if s = "0" then some false else none
  decode_encode b := by cases b <;> rfl

/-- The customers' idempotency keys, with whether the order was placed. -/
def placed : Keys Bool := { name := "placed", payload := boolPayload }

def schema : Schema := [orders.table, charges.table, placed.table]

/-- The tables as `migrations/0001_shop.sql` makes them, before `runs`. -/
def first : Db.Migration :=
  { name := "0001_shop.sql", tables := [orders.table, charges.tableBeforeRuns, placed.table] }

def runs : Db.Migration := charges.addRuns "0002_runs.sql"

/-- The migrations of `migrations/`, as Lean sees them (`Shop.first_keeps`, `Shop.runs_keeps`). -/
def migrations : List Db.Migration := [first, runs]

abbrev Answer := Payments.Answer IntentId

abbrev Webhook := Payments.Webhook IntentId Charge

lanes_data inductive Action where
  /-- Place an order, under the customer's idempotency key. -/
  | place (key : String) (order amount : Int64)
  | webhook (w : Webhook)
  | status (order : Int64)
  deriving DecidableEq, Repr, Hashable, Sample

inductive Reply where
  | placed
  /-- The order was placed already, under another key. -/
  | refused
  | status (s : Option Status)
  | noted
  deriving DecidableEq, Repr, Hashable

/-- Add the order and its charge, the job of the order's id due when it is placed, unless the
order is there. A charge that cannot be added aborts the transaction. -/
def add (now_ms order amount : Int64) : Txn Bool := do
  match ← orders.key.get order with
  | some _ => pure false
  | none =>
    if ← orders.insert { id := order, amount, status := .placed } then
      match ← charges.enqueue order (chargeKey order) { order, amount, placed_ms := now_ms } now_ms (created_at_ms := now_ms) with
      | .added _ => pure true
      | .already _ => .abort "the order's charge is taken"
    else pure false

def place (now_ms : Int64) (key : String) (order amount : Int64) : Txn Reply := do
  if ← placed.once key (add now_ms order amount) now_ms then pure .placed else pure .refused

/-- What a webhook about a payment of `amount` says of its order: nothing unless the order is
of that amount; paid once the payment succeeded, which nothing undoes; declined if not paid
yet. -/
def settle (o : Order) (amount : Int64) (status : Payments.Status) : Option Order :=
  if o.amount = amount then
    match status with
    | .succeeded => if o.status = .paid then none else some { o with status := .paid }
    | .requiresPaymentMethod => if o.status = .placed then some { o with status := .declined } else none
    | _ => none
  else none

def webhook (w : Webhook) : Txn Reply := do
  match ← orders.key.get w.params.order with
  | some o =>
    match settle o w.params.amount w.state with
    | some o' => discard <| orders.update o'
    | none => pure ()
    pure .noted
  | none => pure .noted

def status (order : Int64) : Query Reply := do
  return .status ((← orders.key.queryGet order).map (·.status))

/-- The charge of an order is the job of the order's id, so a call takes no fresh id. -/
def handler : Handler Action Reply where
  ids := 0
  txnAt c
    | .place key order amount => place (Int64.ofNat c.now_ms) key order amount
    | .webhook w => webhook w
    | .status order => (status order).txn

def queries : Queries handler
  | .status order => some ⟨status order, fun _ => rfl⟩
  | _ => none

def Action.kind : Action → String
  | .place .. => "place"
  | .webhook _ => "webhook"
  | .status _ => "status"

/-- The HTTP edge's program, decoupled from the background worker (`Worker.startOnStore`). -/
def webProgram : Program Action Reply :=
  { schema, handler, queries, kind := Action.kind }

/-- The job is under its order's key, and runs once. -/
def Keyed (j : Job Charge) : Prop := j.key = chargeKey j.work.order ∧ j.every_ms = 0

instance : DecidablePred Keyed := fun _ => inferInstanceAs (Decidable (_ = _ ∧ _ = _))

end Shop
