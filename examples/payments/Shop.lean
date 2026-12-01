/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lanes
import Lanes.Services.Stripe

/-!
# A shop that charges each order once

The shop keeps its orders in PostgreSQL through the typed store (`Lanes/Db/`), and charges each
through a payment service (`Lanes.Payments`) from an outbox (`Lanes/Db/Jobs.lean`):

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

`Shop/Proofs.lean` proves that the service makes at most one payment for each order, in every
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

inductive Status where
  | placed
  | paid
  | declined
  deriving DecidableEq, Repr, Hashable

def Status.code : Status → Int64
  | .placed => 0
  | .paid => 1
  | .declined => 2

def Status.ofCode (i : Int64) : Option Status :=
  if i = 0 then some .placed else if i = 1 then some .paid else if i = 2 then some .declined else none

structure Order where
  id : Int64
  amount : Int64
  status : Status
  deriving DecidableEq, Repr, Hashable

def orders : TableOf Order where
  table := { name := "orders", key := 1,
             columns := [{ name := "id", ty := .int }, { name := "amount", ty := .int }, { name := "status", ty := .int }] }
  toRow o := [.int o.id, .int o.amount, .int o.status.code]
  ofRow
    | [.int id, .int amount, .int status] => (Status.ofCode status).map fun status => { id, amount, status }
    | _ => none
  ofRow_toRow o := by cases o with | mk id amount status => cases status <;> rfl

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
  match ← orders.get [.int order] with
  | some _ => pure false
  | none =>
    if ← orders.insert { id := order, amount, status := .placed } then
      match ← charges.enqueue order (chargeKey order) { order, amount, placed_ms := now_ms } now_ms with
      | .added _ => pure true
      | .already _ => .abort "the order's charge is taken"
    else pure false

def place (now_ms : Int64) (key : String) (order amount : Int64) : Txn Reply := do
  if ← placed.once key (add now_ms order amount) then pure .placed else pure .refused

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
  match ← orders.get [.int w.params.order] with
  | some o =>
    match settle o w.params.amount w.state with
    | some o' => discard <| orders.update o'
    | none => pure ()
    pure .noted
  | none => pure .noted

def status (order : Int64) : Query Reply := do
  return .status ((← orders.query.get [.int order]).map (·.status))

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

/-- The job is under its order's key, and runs once. -/
def Keyed (j : Job Charge) : Prop := j.key = chargeKey j.work.order ∧ j.every_ms = 0

instance : DecidablePred Keyed := fun _ => inferInstanceAs (Decidable (_ = _ ∧ _ = _))

/-! ## The worker -/

/-- A payment made, in whatever status, is the charge done: what it comes to, a webhook tells.
A refusal is a repeat while the first is being handled: try again, as after a `429` and an
answer that leaves the payment uncertain. Any other rejection no attempt will mend. The note of
all but a payment made is the status and Stripe's code. -/
def classify : Stripe.Answer → Verdict
  | .made _ _ => .ok
  | .refused status code => .retry s!"{status} {code}"
  | .rejected status code =>
    if status = 429 then .retry s!"{status} {code}" else .fatal s!"{status} {code}"
  | .uncertain status code => .retry s!"{status} {code}"

structure Config where
  jobs : Jobs.Config := { attempts_max := 5, lease_ms := 30000, backoff_ms := 1000 }
  attempt_ms : Nat := 10000
  /-- What the shop is called at its Stripe account: before a charge's id in its idempotency
  key, and in the metadata of its payments. Two databases that charge one account take two
  names. -/
  name : Stripe.Name := ⟨"shop", by decide⟩
  /-- How long after an order was placed its charge is still sent: under the 24 hours Stripe
  keeps an idempotency key. -/
  key_ms : Fin Stripe.keyLifetime_ms := ⟨12 * 3600 * 1000, by decide⟩
  currency : String := "usd"
  /-- The payment method every order is charged to, where a shop that keeps its customers'
  methods would name each order's. -/
  method : String := "pm_card_visa"
  /-- The customer the method is saved to. -/
  customer : Option String := none

def Config.worker (config : Config) : Worker.Config Stripe.Answer :=
  { jobs := config.jobs, attempt_ms := config.attempt_ms, claim_ms := config.attempt_ms, classify }

/-- The payment Stripe is asked to make for a charge. Its metadata names the shop, the order
and when it was placed. -/
def Config.create (config : Config) (c : Charge) : Stripe.Create :=
  { amount := c.amount.toNatClampNeg, currency := config.currency, method := config.method
    customer := config.customer
    metadata := [("shop", config.name.val), ("order", Payload.int64.encode c.order),
      ("placed_ms", Payload.int64.encode c.placed_ms)] }

/-- The charge a payment was made for, if this shop made it: by its metadata and its amount. -/
def Config.charge? (config : Config) (e : Stripe.Event) : Option Charge :=
  if e.metadata.lookup "shop" = some config.name.val then
    ((e.metadata.lookup "order").bind Payload.int64.decode).bind fun order =>
      ((e.metadata.lookup "placed_ms").bind Payload.int64.decode).map
        (⟨order, Int64.ofNat e.amount, ·⟩)
  else none

/-- What an event of Stripe's says to the shop, if its payment is one the shop made. The
account's endpoint is sent every payment's events, another shop's among them. -/
def Config.hook? (config : Config) (e : Stripe.Event) : Option Webhook :=
  (config.charge? e).map (⟨e.intent, e.status, ·⟩)

/-- The store's handler: the shop's transactions and the worker's. -/
def store (config : Config) : Handler (Action ⊕ Req) (Reply ⊕ Ans Charge) :=
  beside handler (charges.handler config.jobs)

def storeQueries (config : Config) : Queries (store config) :=
  besideQueries queries (charges.queries config.jobs)

/-- What the shop runs on its store. -/
def program (config : Config) : Program (Action ⊕ Req) (Reply ⊕ Ans Charge) :=
  { schema, handler := store config, queries := storeQueries config }

/-- The transactions that carry an event of the payment service: webhooks. -/
def event : Action → Option Webhook
  | .webhook w => some w
  | _ => none

abbrev sig := Worker.sig Action Reply Charge Stripe.Answer

abbrev worker (config : Config) : System sig :=
  Worker.system (Q := Action) (A := Reply) (W := Charge) config.worker

/-- The payment service behind keys, each webhook delivered at most `maxDeliveries` times. -/
def service (maxDeliveries : Nat) :
    Rpc.Server (Effects.Model Jobs.Run IntentId Payments.Status Charge) (Idempotent.Keyed Jobs.Run Charge)
      Answer Webhook :=
  Effects.service Payments.lifecycle maxDeliveries

/-- The worker's outsides: any clients, the store with the shop's transactions, each call at one
of the contexts `ctxs` gives it, and the payment service, which sends the webhooks and reads
what Stripe answered as `Stripe.Answer.modelled` says. -/
def world {D : Type} (clients : Outside sig D) (dbcfg : Db.Config) (config : Config) (start : Db)
    (maxDeliveries : Nat)
    (ctxs : Db.Call (Action ⊕ Req) → List (Handler.Ctx (store config).ids) := fun _ => [{}]) :=
  Worker.world clients dbcfg (store config) start ((service maxDeliveries).read Stripe.Answer.modelled)
    event ctxs

/-- The payments the service may have made for `order`, seen by the shop or not. -/
def chargesFor {S : Type} (held : Rpc.State (Idempotent.State Jobs.Run Charge Answer S)) (order : Int64) : Nat :=
  (held.server.slots.filter (·.request.order == order)).length

end Shop
