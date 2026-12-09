/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Proofs.Service

/-! What the shop reads of Stripe's answers and webhooks, that its migration keeps its tables, and that an order placed twice under its key is placed once. -/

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
      (migrations.foldl (fun db m => m.apply db) (Db.empty [])).rows t.name = []) ∧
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
  cases h1 : (placed.onceM key (placeHash order amount)
      (do let now_ms ← DbM.nowMs; addOrder now_ms order amount)
      (.keyPayloadMismatch key)).run m ids i db with
  | error e => simp [h1] at h
  | ok res =>
    rcases res with ⟨added, db₁, i₁⟩
    simp only [h1, DbM.pure_eq, DbM.run, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    have hrep := placed.onceM_replay key (placeHash order amount)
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
  cases h1 : (placed.onceM key (placeHash order amount)
      (do let now_ms ← DbM.nowMs; addOrder now_ms order amount)
      (.keyPayloadMismatch key)).run m ids i db with
  | error e => simp [h1] at h
  | ok res =>
    rcases res with ⟨added, db₁, i₁⟩
    simp only [h1, DbM.pure_eq, DbM.run, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    have hmis := placed.onceM_mismatch key
      (placeHash order amount) (placeHash order' amount') hne
      (do let now_ms ← DbM.nowMs; addOrder now_ms order amount)
      (do let now_ms ← DbM.nowMs; addOrder now_ms order' amount')
      (ShopError.keyPayloadMismatch key) (ShopError.keyPayloadMismatch key) m m' ids ids' i i₁ i₂ h1
    simp [hmis]

/-- Atomic `onEnd` saga rollback: if `onChargeFinished` aborts with `e`, the enclosing
`finishWithM` transaction aborts with `e` so neither the job row nor the order commits partially. -/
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
    (charges.finishWithM config.jobs (onChargeFinished config) id lease now_ms v).run m ids i db =
      .error e :=
  charges.finishWithM_abort config.jobs (onChargeFinished config)
    id lease now_ms v m ids i db hget hdec hmatch hid hadmit hclash hend habort

/-- Lease-fencing of `onChargeAnswered`: when `charges.finishWithM` returns `false` (for example on
a stale lease), `Lease.finishM` with `onChargeAnswered` commits `(false, db₁, i₁)` without modifying
`orders` (`db₁.orders = db.orders`). -/
theorem onChargeAnswered_fenced (config : Config) (job : Job Charge) (verdict : Verdict)
    (intent : String) (st : Payments.Status)
    {m : Moment} {ids : Nat → Int64} {i i₁ : Nat} {db db₁ : ShopDb}
    (hfalse : (charges.finishWithM config.jobs (onChargeFinished config) job.id job.lease
      (Int64.ofNat m.now_ms) verdict).run m ids i db = .ok (false, db₁, i₁)) :
    (Lease.finishM charges config.jobs (onChargeFinished config) job verdict
      (some (.made intent st)) onChargeAnswered).run m ids i db = .ok (false, db₁, i₁) ∧
      db₁.orders = db.orders := by
  refine ⟨Lease.finishM_uncounted charges config.jobs (onChargeFinished config) job verdict
    (some (.made intent st)) onChargeAnswered hfalse, ?_⟩
  rcases charges.finishWithM_run hfalse with ⟨-, rfl, -⟩ | ⟨_, _, _, _, _, _, _, _, _, htrue⟩
  · rfl
  · cases htrue

end Shop
