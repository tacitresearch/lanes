/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Proofs.Service

/-! What the shop reads of Stripe's answers and webhooks, that its migration keeps its tables, that an order placed twice under its key is placed once, and that each write command commits and what it then stores. -/

namespace Shop

open Lanes Lanes.Db Lanes.Db.DbM Lanes.Db.Jobs Lanes.Model

/-! ## A charge failed at once -/

/-- A charge is failed at once only when Stripe rejected it, with a status other than `429`:
never after a repeat refused or an answer that leaves the payment uncertain. Its note is the
status and Stripe's code. -/
theorem classify_fatal {a : Stripe.Answer} {why : String} (h : classify a = .fatal why) :
    ∃ status code, a = .rejected status code ∧ status ≠ 429 ∧ why = s!"{status} {code}" := by
  cases a with
  | rejected status code =>
    simp only [classify] at h
    split at h
    · cases h
    · next hs => exact ⟨status, code, rfl, hs, by cases h; rfl⟩
  | made | refused | uncertain => cases h

/-- A rejection other than a `429` fails the charge at once. -/
theorem classify_rejected (status : Nat) (code : String) (h : status ≠ 429) :
    classify (.rejected status code) = .fatal s!"{status} {code}" := by
  simp [classify, h]

/-! ## A webhook is the shop's own -/

/-- A webhook about the payment this shop made for a charge names that charge: the order and
when it was placed by the payment's metadata, the amount by the payment's. -/
theorem hook?_create (config : Config) (c : Charge) (h : 0 ≤ c.amount) (intent : String)
    (status : Payments.Status) :
    config.hook? ⟨intent, status, (config.create c).amount, (config.create c).metadata⟩
      = some ⟨intent, status, c⟩ := by
  simp [Config.hook?, Config.charge?, Config.create, List.lookup, Payload.decode_encode (p := Payload.int64),
    Int64.ofNat_toNatClampNeg _ h]

/-- A webhook about a payment another shop of the account made says nothing to this one. -/
theorem hook?_other (config other : Config) (hne : other.name ≠ config.name) (c : Charge)
    (intent : String) (status : Payments.Status) :
    config.hook? ⟨intent, status, (other.create c).amount, (other.create c).metadata⟩ = none := by
  have : other.name.val ≠ config.name.val := fun h => hne (Subtype.ext h)
  simp [Config.hook?, Config.charge?, Config.create, this]

/-- A webhook the shop takes is about a payment that carries the shop's name. -/
theorem hook?_named {config : Config} {e : Stripe.Event} {w : Webhook} (h : config.hook? e = some w) :
    e.metadata.lookup "shop" = some config.name.val ∧ w.id = e.intent ∧ w.state = e.status ∧
      w.params.amount = Int64.ofNat e.amount := by
  simp only [Config.hook?, Config.charge?, Option.map_eq_some_iff] at h
  obtain ⟨c, hc, rfl⟩ := h
  split at hc
  · next hname =>
    simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hc
    obtain ⟨_, _, _, _, rfl⟩ := hc
    exact ⟨hname, rfl, rfl, rfl⟩
  · simp at hc

/-- A webhook changes an order only of its payment's amount, and keeps its id and amount unchanged. -/
theorem settle_amount {o o' : Order} {amount : Int64} {status : Payments.Status}
    {intentId : Option String} (h : settle o amount status intentId = some o') :
    o.amount = amount ∧ o'.id = o.id ∧ o'.amount = o.amount := by
  unfold settle at h
  split at h
  · next ha =>
    refine ⟨ha, ?_⟩
    split at h <;> (try split at h) <;> simp_all <;> (subst h; exact ⟨rfl, rfl⟩)
  · simp at h

/-! ## Schema migration, idempotency replay / payload mismatch, and atomic `onEnd` -/

/-- The shop's pinned migrations (`Shop.migrations`) create `ShopDb.schema` with every table empty,
and `ShopDb.empty` satisfies `AllKeyed ∧ Charged`. -/
theorem first_keeps :
    migrations.foldl (fun s m => m.schema s) [] = ShopDb.schema ∧
    (∀ t ∈ ShopDb.schema,
      (migrations.foldl (fun db m => m.apply db) (Sql.State.empty [])).rows t.name = []) ∧
    ShopInv ShopDb.empty := by
  refine ⟨by decide, ?_, shopInv_empty⟩
  intro t ht
  simp only [ShopDb.schema, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl <;> decide

/-- Replaying `placeOrder` under the same idempotency key and `(order, amount)` returns the
recorded `Reply` without mutating the database. -/
theorem placeOrder_idempotent (key : String) (order amount : Int64)
    (m m' : Moment) (ids ids' : Nat → Int64) (i i' i₂ : Nat) {db db' : ShopDb} {r : Reply}
    (h : (placeOrder key order amount).run m ids i db = .ok (r, db', i')) :
    (placeOrder key order amount).run m' ids' i₂ db' = .ok (r, db', i₂) := by
  unfold placeOrder at h ⊢
  rw [DbM.bind_eq, DbM.run_bind] at h ⊢
  cases h1 : (placed.once key (placeHash order amount)
      (do let now_ms ← DbM.nowMs; addOrder now_ms order amount)
      (.keyPayloadMismatch key)).run m ids i db with
  | error e => simp [h1] at h
  | ok res =>
    rcases res with ⟨added, db₁, i₁⟩
    simp only [h1, DbM.pure_eq, DbM.run, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    have hrep := placed.once_replay key (placeHash order amount)
      (do let now_ms ← DbM.nowMs; addOrder now_ms order amount)
      (do let now_ms ← DbM.nowMs; addOrder now_ms order amount)
      (ShopError.keyPayloadMismatch key) (ShopError.keyPayloadMismatch key) m m' ids ids' i i₁ i₂ h1
    simp [hrep, DbM.pure_eq, DbM.run]

/-- Reusing an `Idempotency-Key` with a different `(order', amount')` whose `placeHash` differs
aborts with `ShopError.keyPayloadMismatch key`. -/
theorem placeOrder_payload_mismatch (key : String) (order amount order' amount' : Int64)
    (hne : placeHash order' amount' ≠ placeHash order amount)
    (m m' : Moment) (ids ids' : Nat → Int64) (i i' i₂ : Nat) {db db' : ShopDb} {r : Reply}
    (h : (placeOrder key order amount).run m ids i db = .ok (r, db', i')) :
    (placeOrder key order' amount').run m' ids' i₂ db' = .error (.keyPayloadMismatch key) := by
  unfold placeOrder at h ⊢
  rw [DbM.bind_eq, DbM.run_bind] at h ⊢
  cases h1 : (placed.once key (placeHash order amount)
      (do let now_ms ← DbM.nowMs; addOrder now_ms order amount)
      (.keyPayloadMismatch key)).run m ids i db with
  | error e => simp [h1] at h
  | ok res =>
    rcases res with ⟨added, db₁, i₁⟩
    simp only [h1, DbM.pure_eq, DbM.run, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    have hmis := placed.once_mismatch key
      (placeHash order amount) (placeHash order' amount') hne
      (do let now_ms ← DbM.nowMs; addOrder now_ms order amount)
      (do let now_ms ← DbM.nowMs; addOrder now_ms order' amount')
      (ShopError.keyPayloadMismatch key) (ShopError.keyPayloadMismatch key) m m' ids ids' i i₁ i₂ h1
    simp [hmis]

/-- Atomic `onEnd` saga rollback: if `onChargeFinished` aborts with `e`, the enclosing
`finishWith` transaction aborts with `e` so neither the job row nor the order commits partially. -/
theorem onChargeFinished_atomic (config : Config) (id lease now_ms : Int64) (v : Verdict)
    (m : Moment) (ids : Nat → Int64) (i : Nat) (db : ShopDb) {raw : JobRow} {j : Job Charge}
    {ending : Ending Charge} {e : ShopError}
    (hget : db.charges.get id = some raw)
    (hdec : charges.decodeJobRow raw = some j)
    (hmatch : j.status = .pending ∧ j.lease = lease)
    (hid : j.id = id)
    (hadmit : charges.table.admits (JobRow.toRow (charges.encodeJobRow (config.jobs.finished now_ms j v))) = true)
    (hclash : ShopDb.chargesRef.clashes db.charges (charges.encodeJobRow (config.jobs.finished now_ms j v)) = false)
    (hend : Ending.of? (config.jobs.finished now_ms j v) = some ending)
    (habort : (onChargeFinished config ending).run m ids i
      { db with charges := (db.charges.update id (fun _ => charges.encodeJobRow (config.jobs.finished now_ms j v))).2 } =
      .error e) :
    (charges.finishWith config.jobs (onChargeFinished config) id lease now_ms v).run m ids i db =
      .error e :=
  charges.finishWith_abort config.jobs (onChargeFinished config)
    id lease now_ms v m ids i db hget hdec hmatch hid hadmit hclash hend habort

/-- Lease-fencing of `onChargeAnswered`: when `charges.finishWith` returns `false` (for example on
a stale lease), `Lease.finish` with `onChargeAnswered` commits `(false, db₁, i₁)` without modifying
`orders` (`db₁.orders = db.orders`). -/
theorem onChargeAnswered_fenced (config : Config) (job : Job Charge) (verdict : Verdict)
    (intent : String) (st : Payments.Status)
    {m : Moment} {ids : Nat → Int64} {i i₁ : Nat} {db db₁ : ShopDb}
    (hfalse : (charges.finishWith config.jobs (onChargeFinished config) job.id job.lease
      (Int64.ofNat m.now_ms) verdict).run m ids i db = .ok (false, db₁, i₁)) :
    (Lease.finish charges config.jobs (onChargeFinished config) job verdict
      (some (.made intent st)) onChargeAnswered).run m ids i db = .ok (false, db₁, i₁) ∧
      db₁.orders = db.orders := by
  refine ⟨Lease.finish_uncounted charges config.jobs (onChargeFinished config) job verdict
    (some (.made intent st)) onChargeAnswered hfalse, ?_⟩
  rcases charges.finishWith_run hfalse with ⟨-, rfl, -⟩ | ⟨_, _, _, _, _, _, _, _, _, htrue⟩
  · rfl
  · cases htrue

/-! ## Each command commits, and what it stores -/

/-- **A payment made is saved on its order.** When Stripe answers a charge with a payment made
and the charge's order is stored under its id, `onChargeAnswered` commits, saves the
PaymentIntent's id on that order, and leaves every other order and every other table as it was. -/
theorem onChargeAnswered_saves (j : Job Charge) (intent : String) (st : Payments.Status)
    (v : Verdict) {m : Moment} {db : ShopDb} {o : Order}
    (hget : db.orders.get j.work.order = some o) (hid : o.id = j.work.order) :
    (onChargeAnswered j (.made intent st) v).wpTotal (fun _ db' =>
      db'.orders.get j.work.order = some { o with stripeChargeId := some intent } ∧
      (∀ k, k ≠ j.work.order → db'.orders.get k = db.orders.get k) ∧
      db'.charges = db.charges ∧ db'.placed = db.placed ∧ db'.schedules = db.schedules) m db := by
  unfold onChargeAnswered
  db_wp [ShopDb.ordersRef_getMap, ShopDb.ordersRef_setMap]
  rw [hget]
  db_wp [ShopDb.ordersRef_getMap, ShopDb.ordersRef_setMap]
  simp_all [TableMap.get_update_snd]

/-- **A charge done is saved on its order.** When a charge ends done, its order is stored under
its id and has no charge id yet, `onChargeFinished` commits, saves the charge's idempotency key
on that order, and leaves every other order and every other table as it was. -/
theorem onChargeFinished_saves (config : Config) (j : Job Charge) {m : Moment} {db : ShopDb}
    {o : Order} (hget : db.orders.get j.work.order = some o) (hid : o.id = j.work.order)
    (hnone : o.stripeChargeId = none) :
    (onChargeFinished config (.done j)).wpTotal (fun _ db' =>
      db'.orders.get j.work.order =
        some { o with stripeChargeId := some (Stripe.jobKey config.name j.run) } ∧
      (∀ k, k ≠ j.work.order → db'.orders.get k = db.orders.get k) ∧
      db'.charges = db.charges ∧ db'.placed = db.placed ∧ db'.schedules = db.schedules) m db := by
  unfold onChargeFinished
  db_wp [ShopDb.ordersRef_getMap, ShopDb.ordersRef_setMap]
  rw [hget]
  db_wp [ShopDb.ordersRef_getMap, ShopDb.ordersRef_setMap]
  simp_all [TableMap.get_update_snd]

/-- **A charge done leaves Stripe's id on its order.** When a charge ends done and its order
already has a charge id, as it has once Stripe answered (`onChargeAnswered_saves`),
`onChargeFinished` commits and leaves the database as it was. -/
theorem onChargeFinished_keeps_id (config : Config) (j : Job Charge) {m : Moment} {db : ShopDb}
    {o : Order} {id : String} (hget : db.orders.get j.work.order = some o)
    (hsome : o.stripeChargeId = some id) :
    (onChargeFinished config (.done j)).wpTotal (fun _ db' => db' = db) m db := by
  unfold onChargeFinished
  db_wp [ShopDb.ordersRef_getMap, ShopDb.ordersRef_setMap]
  rw [hget]
  db_wp [ShopDb.ordersRef_getMap, ShopDb.ordersRef_setMap]
  simp [hsome]

/-- **A payment succeeded pays its order.** When a webhook says the payment of an order's amount
succeeded, the order is stored under its id and is not paid yet, `webhookTxn` commits, answers
`noted`, stores the order paid with the PaymentIntent's id, and leaves every other order and
every other table as it was. -/
theorem webhookTxn_pays (w : Webhook) {m : Moment} {db : ShopDb} {o : Order}
    (hget : db.orders.get w.params.order = some o) (hid : o.id = w.params.order)
    (hamount : o.amount = w.params.amount) (hstate : w.state = .succeeded)
    (hunpaid : o.status ≠ .paid) :
    (webhookTxn w).wpTotal (fun r db' =>
      r = .noted ∧
      db'.orders.get w.params.order =
        some { o with status := .paid, stripeChargeId := some w.id } ∧
      (∀ k, k ≠ w.params.order → db'.orders.get k = db.orders.get k) ∧
      db'.charges = db.charges ∧ db'.placed = db.placed ∧ db'.schedules = db.schedules) m db := by
  have hsettle : settle o w.params.amount w.state (some w.id) =
      some { o with status := .paid, stripeChargeId := some w.id } := by
    simp [settle, hamount, hstate, hunpaid]
  unfold webhookTxn
  db_wp [ShopDb.ordersRef_getMap, ShopDb.ordersRef_setMap]
  rw [hget]
  db_wp [ShopDb.ordersRef_getMap, ShopDb.ordersRef_setMap]
  rw [hsettle]
  db_wp [ShopDb.ordersRef_getMap, ShopDb.ordersRef_setMap]
  simp_all [TableMap.get_update_snd]

/-- **A payment declined declines its order.** When a webhook says the payment of an order's
amount was declined (`requiresPaymentMethod`), the order is stored under its id and is still
`placed`, `webhookTxn` commits, answers `noted`, stores the order declined with the
PaymentIntent's id, and leaves every other order and every other table as it was. -/
theorem webhookTxn_declines (w : Webhook) {m : Moment} {db : ShopDb} {o : Order}
    (hget : db.orders.get w.params.order = some o) (hid : o.id = w.params.order)
    (hamount : o.amount = w.params.amount) (hstate : w.state = .requiresPaymentMethod)
    (hplaced : o.status = .placed) :
    (webhookTxn w).wpTotal (fun r db' =>
      r = .noted ∧
      db'.orders.get w.params.order =
        some { o with status := .declined, stripeChargeId := some w.id } ∧
      (∀ k, k ≠ w.params.order → db'.orders.get k = db.orders.get k) ∧
      db'.charges = db.charges ∧ db'.placed = db.placed ∧ db'.schedules = db.schedules) m db := by
  have hsettle : settle o w.params.amount w.state (some w.id) =
      some { o with status := .declined, stripeChargeId := some w.id } := by
    simp [settle, hamount, hstate, hplaced]
  unfold webhookTxn
  db_wp [ShopDb.ordersRef_getMap, ShopDb.ordersRef_setMap]
  rw [hget]
  db_wp [ShopDb.ordersRef_getMap, ShopDb.ordersRef_setMap]
  rw [hsettle]
  db_wp [ShopDb.ordersRef_getMap, ShopDb.ordersRef_setMap]
  simp_all [TableMap.get_update_snd]

/-- The charge `placeOrder` enqueues for an order placed at `now_ms`. -/
def placedCharge (now_ms order amount : Int64) : Job Charge :=
  { id := order, key := chargeKey order, work := { order, amount, placed_ms := now_ms }
    due_ms := now_ms, status := .pending, attempts := 0, lease := 0, every_ms := 0
    created_at_ms := now_ms }

/-- The entry `placeOrder` records under an idempotency key used at `now_ms`. -/
def placedEntry (key : String) (order amount now_ms : Int64) : IdempotencyKeys.Entry where
  key := key
  requestHash := placeHash order amount
  answer := placed.payload.encode true
  created_at_ms := now_ms

/-- **An order placed is stored with its charge and its key.** Under a key not used yet, for an
order not placed yet whose charge the outbox can take (no row at its id or under its key, and
the row fits), `placeOrder` commits, answers `placed`, and stores the order, its pending charge
and the key's entry, leaving every other row of the three tables and the schedules as they were. -/
theorem placeOrder_places (key : String) (order amount : Int64) {m : Moment} {db : ShopDb}
    (hkey : db.placed.get key = none) (horder : db.orders.get order = none)
    (hcharge : db.charges.get order = none)
    (hfit : charges.fitsHeadroom (placedCharge (Int64.ofNat m.now_ms) order amount) = true)
    (hclash : ShopDb.chargesRef.clashes db.charges
      (charges.encodeJobRow (placedCharge (Int64.ofNat m.now_ms) order amount)) = false) :
    (placeOrder key order amount).wpTotal (fun r db' =>
      r = .placed ∧
      db'.orders.get order = some { id := order, amount, status := .placed, stripeChargeId := none } ∧
      (∀ k, k ≠ order → db'.orders.get k = db.orders.get k) ∧
      db'.charges.get order =
        some (charges.encodeJobRow (placedCharge (Int64.ofNat m.now_ms) order amount)) ∧
      (∀ k, k ≠ order → db'.charges.get k = db.charges.get k) ∧
      db'.placed.get key = some (placedEntry key order amount (Int64.ofNat m.now_ms)) ∧
      (∀ k, k ≠ key → db'.placed.get k = db.placed.get k) ∧
      db'.schedules = db.schedules) m db := by
  unfold placeOrder IdempotencyKeys.once IdempotencyKeys.check IdempotencyKeys.record addOrder
    Queue.enqueueWithId
  db_wp [placed_ref, charges_ref, ShopDb.placedRef_getMap, ShopDb.placedRef_setMap,
    ShopDb.ordersRef_getMap, ShopDb.ordersRef_setMap, ShopDb.chargesRef_getMap,
    ShopDb.chargesRef_setMap]
  rw [hkey]
  db_wp [placed_ref, charges_ref, ShopDb.placedRef_getMap, ShopDb.placedRef_setMap,
    ShopDb.ordersRef_getMap, ShopDb.ordersRef_setMap, ShopDb.chargesRef_getMap,
    ShopDb.chargesRef_setMap]
  rw [horder]
  have hno : db.orders.contains order = false := by simp [TableMap.contains, horder]
  have hnc : db.charges.contains order = false := by simp [TableMap.contains, hcharge]
  have hnk : db.placed.contains key = false := by simp [TableMap.contains, hkey]
  unfold placedCharge at hfit hclash
  db_wp [placed_ref, charges_ref, ShopDb.placedRef_getMap, ShopDb.placedRef_setMap,
    ShopDb.ordersRef_getMap, ShopDb.ordersRef_setMap, ShopDb.chargesRef_getMap,
    ShopDb.chargesRef_setMap, TableMap.insert, hfit]
  have hkc : ∀ j : Job Charge, ShopDb.chargesCodec.keyOf (charges.encodeJobRow j) = j.id :=
    fun _ => rfl
  have hkp : ∀ e : IdempotencyKeys.Entry, ShopDb.placedCodec.keyOf e = e.key := fun _ => rfl
  simp [hkc, hkp, hno, hnc, hnk, hclash, placedCharge, placedEntry]
  exact ⟨fun _ h h' => absurd h' h, fun _ h h' => absurd h' h, fun _ h h' => absurd h' h⟩

/-- The entry `placeOrder` records under a key whose order was placed already. -/
def refusedEntry (key : String) (order amount now_ms : Int64) : IdempotencyKeys.Entry :=
  { placedEntry key order amount now_ms with answer := placed.payload.encode false }

/-- **An order placed already is refused under a new key.** Under a key not used yet, for an
order that is stored, `placeOrder` commits, answers `refused`, and records the key with that
answer, leaving the orders, the charges, every other key and the schedules as they were. -/
theorem placeOrder_refuses (key : String) (order amount : Int64) {m : Moment} {db : ShopDb}
    {o : Order} (hkey : db.placed.get key = none) (horder : db.orders.get order = some o) :
    (placeOrder key order amount).wpTotal (fun r db' =>
      r = .refused ∧ db'.orders = db.orders ∧ db'.charges = db.charges ∧
      db'.placed.get key = some (refusedEntry key order amount (Int64.ofNat m.now_ms)) ∧
      (∀ k, k ≠ key → db'.placed.get k = db.placed.get k) ∧
      db'.schedules = db.schedules) m db := by
  unfold placeOrder IdempotencyKeys.once IdempotencyKeys.check IdempotencyKeys.record addOrder
  db_wp [placed_ref, ShopDb.placedRef_getMap, ShopDb.placedRef_setMap, ShopDb.ordersRef_getMap,
    ShopDb.ordersRef_setMap]
  rw [hkey]
  db_wp [placed_ref, ShopDb.placedRef_getMap, ShopDb.placedRef_setMap, ShopDb.ordersRef_getMap,
    ShopDb.ordersRef_setMap]
  rw [horder]
  have hnk : db.placed.contains key = false := by simp [TableMap.contains, hkey]
  have hkp : ∀ e : IdempotencyKeys.Entry, ShopDb.placedCodec.keyOf e = e.key := fun _ => rfl
  db_wp [placed_ref, ShopDb.placedRef_getMap, ShopDb.placedRef_setMap, TableMap.insert]
  simp [hkp, hnk, refusedEntry, placedEntry]
  exact fun _ h h' => absurd h' h

/-- The job `scheduleJob` enqueues under the fresh id `id` at `now_ms`. -/
def scheduledJob (id : Int64) (key work : String) (every_ms now_ms : Int64) : Job String :=
  { id, key, work, due_ms := now_ms, status := .pending, attempts := 0, lease := 0, every_ms
    created_at_ms := now_ms }

/-- **The first schedule is stored.** With a positive period, no schedule stored yet and a row
that fits under whichever id is drawn, `scheduleJob` commits, answers `noted`, and stores exactly
one schedule: the pending job of `key` and `work`, due now and repeating every `every_ms`, under
its fresh id, leaving the other tables as they were. -/
theorem scheduleJob_schedules (key work : String) (every_ms : Int64) {m : Moment} {db : ShopDb}
    (hpos : 0 < every_ms) (hempty : ∀ id : Int64, db.schedules.get id = none)
    (hfit : ∀ id, schedules.fitsHeadroom
      (scheduledJob id key work every_ms (Int64.ofNat m.now_ms)) = true) :
    (scheduleJob key work every_ms).wpTotal (fun r db' =>
      r = .noted ∧
      (∃ id, db'.schedules.get id =
          some (schedules.encodeJobRow (scheduledJob id key work every_ms (Int64.ofNat m.now_ms))) ∧
        ∀ k : Int64, k ≠ id → db'.schedules.get k = none) ∧
      db'.orders = db.orders ∧ db'.charges = db.charges ∧ db'.placed = db.placed) m db := by
  have hclash : ∀ r, ShopDb.schedulesRef.clashes db.schedules r = false := fun r => by
    rw [← schedules_ref, Queue.KeyIndexed.of_codec schedules rfl, Bool.eq_false_iff]
    intro hany
    obtain ⟨⟨k, u⟩, hmem, -⟩ := List.any_eq_true.mp hany
    have := (TableMap.get_some_iff_mem _ _ _).mpr hmem
    rw [hempty] at this
    cases this
  have hkc : ∀ j : Job String, ShopDb.schedulesCodec.keyOf (schedules.encodeJobRow j) = j.id :=
    fun _ => rfl
  unfold scheduleJob Queue.enqueueWithId
  unfold scheduledJob at hfit
  db_wp [schedules_ref, ShopDb.schedulesRef_getMap, ShopDb.schedulesRef_setMap, TableMap.insert,
    hfit, hclash]
  have hnc : ∀ id, db.schedules.contains id = false := fun id => by
    simp [TableMap.contains, hempty]
  refine ⟨fun h => absurd hpos (Int64.not_lt.mpr h), fun _ id => ?_⟩
  simp [hkc, hnc, scheduledJob]
  exact ⟨id, by simp, fun k hk => by simp [hk, hempty]⟩

/-- No stored schedule is under `key`. -/
def Unscheduled (db : ShopDb) (key : String) : Prop :=
  ∀ id r, db.schedules.get id = some r → r.key ≠ key

/-- A job row under a key no stored schedule has clashes with none. -/
theorem schedules_noClash {db : ShopDb} {key : String} (hkey : Unscheduled db key) (r : JobRow)
    (hr : r.key = key) : ShopDb.schedulesRef.clashes db.schedules r = false := by
  rw [← schedules_ref, Queue.KeyIndexed.of_codec schedules rfl, Bool.eq_false_iff]
  intro hany
  obtain ⟨⟨k, u⟩, hmem, hp⟩ := List.any_eq_true.mp hany
  simp only [Bool.and_eq_true, beq_iff_eq] at hp
  exact hkey k u ((TableMap.get_some_iff_mem _ _ _).mpr hmem) (hp.2.trans hr)

/-- A lookup that only rows under `key` answer finds nothing while no stored schedule is under
it. -/
theorem schedules_scan_nil {db : ShopDb} {key : String} (hkey : Unscheduled db key)
    (p : JobRow → Bool) (hp : ∀ r, p r = true → r.key = key) (cmp : JobRow → JobRow → Bool)
    (limit : Nat) : db.schedules.scanInOrder p cmp limit = [] := by
  have hnone : db.schedules.filter p = [] := by
    simp only [TableMap.filter, List.map_eq_nil_iff, List.filter_eq_nil_iff]
    rintro ⟨k, u⟩ hmem hpu
    exact hkey k u ((TableMap.get_some_iff_mem _ _ _).mpr hmem) (hp u hpu)
  rw [TableMap.scanInOrder, hnone]
  simp

/-- A lookup a stored schedule answers finds a row. -/
theorem schedules_scan_ne_nil {db : ShopDb} {id : Int64} {r : JobRow}
    (hget : db.schedules.get id = some r) (p : JobRow → Bool) (hp : p r = true)
    (cmp : JobRow → JobRow → Bool) : db.schedules.scanInOrder p cmp 1 ≠ [] := by
  have hmem : r ∈ (db.schedules.filter p).mergeSort cmp :=
    List.mem_mergeSort.mpr (List.mem_map.mpr ⟨(id, r), List.mem_filter.mpr
      ⟨(TableMap.get_some_iff_mem _ _ _).mp hget, hp⟩, rfl⟩)
  rw [TableMap.scanInOrder]
  intro hnil
  cases hsort : (db.schedules.filter p).mergeSort cmp with
  | nil => rw [hsort] at hmem; cases hmem
  | cons r' rest => simp [hsort] at hnil

/-- **A schedule is stored, or its drawn id is taken.** With a positive period, no schedule
stored under `key` yet and a row that fits under whichever id is drawn, `scheduleJob` on any
database either commits, answers `noted`, and stores the pending job of `key` and `work` under
the drawn id, which no row had, leaving every other schedule and the other tables as they were;
or it aborts, with the error that the job's id is taken, and nothing else. -/
theorem scheduleJob_schedules_or_collides (key work : String) (every_ms : Int64) {m : Moment}
    {db : ShopDb} (hpos : 0 < every_ms) (hkey : Unscheduled db key)
    (hfit : ∀ id, schedules.fitsHeadroom
      (scheduledJob id key work every_ms (Int64.ofNat m.now_ms)) = true) :
    (scheduleJob key work every_ms).wpResult (fun r db' =>
      r = .noted ∧
      (∃ id, db.schedules.get id = none ∧
        db'.schedules.get id =
          some (schedules.encodeJobRow (scheduledJob id key work every_ms (Int64.ofNat m.now_ms))) ∧
        ∀ k : Int64, k ≠ id → db'.schedules.get k = db.schedules.get k) ∧
      db'.orders = db.orders ∧ db'.charges = db.charges ∧ db'.placed = db.placed)
      (fun e => e = .jobError "the job's id is taken") m db := by
  have hkc : ∀ j : Job String, ShopDb.schedulesCodec.keyOf (schedules.encodeJobRow j) = j.id :=
    fun _ => rfl
  unfold scheduleJob Queue.enqueueWithId
  unfold scheduledJob at hfit
  db_wp [schedules_ref, ShopDb.schedulesRef_getMap, ShopDb.schedulesRef_setMap, TableMap.insert,
    hfit, hkc]
  refine ⟨fun h => absurd hpos (Int64.not_lt.mpr h), fun _ id => ?_⟩
  rw [schedules_noClash hkey _ rfl]
  cases hc : db.schedules.contains id
  · simp [hkc, hc, scheduledJob]
    have hnone : db.schedules.get id = none := by simpa [TableMap.contains] using hc
    exact ⟨id, hnone, by simp, fun k hk hki => absurd hki hk⟩
  · simp [hkc, hc]
    split
    · next heq =>
      refine absurd ((schedules_scan_nil hkey _ ?_ _ _).symm.trans heq) (by simp)
      intro r h
      simpa [Column.eq, JobRow.colKey, Column.of] using h
    · simp

/-- **A key scheduled already is not scheduled again.** With a positive period, a schedule
stored under `key` at its own id and a row that fits under whichever id is drawn, `scheduleJob`
commits, answers `noted`, and leaves the database as it was. -/
theorem scheduleJob_dedupes (key work : String) (every_ms : Int64) {m : Moment} {db : ShopDb}
    {id₀ : Int64} {r₀ : JobRow} (hpos : 0 < every_ms) (hget : db.schedules.get id₀ = some r₀)
    (hid : r₀.id = id₀) (hkey : r₀.key = key)
    (hfit : ∀ id, schedules.fitsHeadroom
      (scheduledJob id key work every_ms (Int64.ofNat m.now_ms)) = true) :
    (scheduleJob key work every_ms).wpTotal (fun r db' => r = .noted ∧ db' = db) m db := by
  have hkc : ∀ j : Job String, ShopDb.schedulesCodec.keyOf (schedules.encodeJobRow j) = j.id :=
    fun _ => rfl
  have hfound := schedules_scan_ne_nil hget ((JobRow.colKey schedules.layout).eq key).eval
    (by simp [Column.eq, JobRow.colKey, Column.of, hkey])
  have hhas : ∀ row : JobRow, ShopDb.schedulesRef.clashes db.schedules row = false →
      row.key = key → db.schedules.contains row.id = true :=
    fun row hcl hrow => by
      rw [← schedules_ref, Queue.KeyIndexed.of_codec schedules rfl, List.any_eq_false] at hcl
      have := hcl (id₀, r₀) ((TableMap.get_some_iff_mem _ _ _).mp hget)
      have hsame : r₀.id = row.id := by simpa [hkey, hrow] using this
      simp [TableMap.contains, ← hsame, hid, hget]
  unfold scheduleJob Queue.enqueueWithId
  unfold scheduledJob at hfit
  db_wp [schedules_ref, ShopDb.schedulesRef_getMap, ShopDb.schedulesRef_setMap, TableMap.insert,
    hfit, hkc]
  refine ⟨fun h => absurd hpos (Int64.not_lt.mpr h), fun _ id => ?_⟩
  have hsame : ShopDb.schedulesRef.clashes db.schedules (schedules.encodeJobRow
      (scheduledJob id key work every_ms (Int64.ofNat m.now_ms))) = false →
      db.schedules.contains id = true := fun hcl => hhas _ hcl rfl
  unfold scheduledJob at hsame
  cases hcl : ShopDb.schedulesRef.clashes db.schedules (schedules.encodeJobRow
      { id, key, work, due_ms := Int64.ofNat m.now_ms, status := .pending, attempts := 0,
        lease := 0, every_ms, created_at_ms := Int64.ofNat m.now_ms })
  · simp [hkc, hsame hcl]
    split
    · simp
    · next hnil => exact absurd hnil (hfound _)
  · simp
    split
    · simp
    · next hnil => exact absurd hnil (hfound _)

end Shop
