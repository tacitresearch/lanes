/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Proofs.Service

/-! The lease worker's invariants of the shop: one lease an attempt, and a charge done was answered. -/

namespace Shop

open Lanes Lanes.Db Lanes.Db.Jobs Lanes.Check

/-- The charges table has no unique index but its key. -/
theorem charges_keyIndexed : Queue.KeyIndexed charges :=
  Queue.KeyIndexed.of_codec _ rfl

/-- The charges of `db'` are those of `db`, or those and one more: a pending job under lease 0,
at an id the table had no row of, that clashes with no row. -/
def Grew (db db' : ShopDb) : Prop :=
  db'.charges = db.charges ∨
    ∃ j : Job Charge, j.status = .pending ∧ j.lease = 0 ∧ db.charges.get j.id = none ∧
      ShopDb.chargesRef.clashes db.charges (charges.encodeJobRow j) = false ∧
      db'.charges = db.charges.upsert j.id (charges.encodeJobRow j)

theorem addOrder_grew (now_ms order amount : Int64) (m : Moment) (db : ShopDb) :
    (addOrder now_ms order amount).wp (fun _ db' => Grew db db') m db := by
  unfold addOrder
  rw [DbM.bind_eq, DbM.wp_bind, TableRef.wp_get, ShopDb.ordersRef_getMap]
  cases hget : db.orders.get order with
  | some _ =>
    dsimp only
    rw [DbM.pure_eq, DbM.wp_pure]
    exact .inl rfl
  | none =>
    dsimp only
    rw [DbM.bind_eq, DbM.wp_bind, TableRef.wp_insert, ShopDb.ordersRef_getMap, ShopDb.ordersRef_setMap]
    have hnotcon : db.orders.contains order = false := by
      simp [TableMap.contains, hget]
    have hclash : ShopDb.ordersRef.clashes db.orders { id := order, amount, status := .placed, stripeChargeId := none } = false :=
      TableRef.clashes_eq_false_of_no_unique (t := ShopDb.ordersRef) (by decide) _ _
    have hkey : ShopDb.ordersRef.codec.keyOf { id := order, amount, status := .placed, stripeChargeId := none } = order := rfl
    rw [hclash, hkey]
    simp only [Bool.false_eq_true, ↓reduceIte, TableMap.insert, hnotcon]
    rw [DbM.bind_eq, DbM.wp_bind]
    unfold Queue.enqueueWithId
    dsimp only
    split
    · rw [DbM.bind_eq, DbM.wp_bind, TableRef.wp_insert]
      simp only [charges_ref, ShopDb.chargesRef_getMap, ShopDb.chargesRef_setMap]
      let jNew : Job Charge :=
        { id := order, key := chargeKey order, work := { order, amount, placed_ms := now_ms }
          due_ms := now_ms, status := .pending, attempts := 0, lease := 0, every_ms := 0
          created_at_ms := now_ms }
      have hkeyCh : ShopDb.chargesRef.codec.keyOf (charges.encodeJobRow jNew) = order := rfl
      by_cases hcl : ShopDb.chargesRef.clashes db.charges (charges.encodeJobRow jNew) = true
      · simp only [jNew] at hcl
        simp only [hcl, ↓reduceIte, Bool.false_eq_true]
        rw [DbM.bind_eq, DbM.wp_bind, TableRef.wp_scanWhere]
        cases (TableMap.scanInOrder _ _ _ 1) with
        | nil => dsimp only; rw [DbM.wp_abort]; trivial
        | cons _ _ => dsimp only; rw [DbM.pure_eq, DbM.wp_pure]; dsimp only; rw [DbM.wp_abort]; trivial
      · simp only [jNew] at hcl hkeyCh
        simp only [hcl, Bool.false_eq_true, ↓reduceIte, hkeyCh]
        by_cases hcon : db.charges.contains order = true
        · simp only [TableMap.insert, hcon, Bool.false_eq_true, ↓reduceIte]
          rw [DbM.bind_eq, DbM.wp_bind, TableRef.wp_scanWhere]
          cases (TableMap.scanInOrder _ _ _ 1) with
          | nil => dsimp only; rw [DbM.wp_abort]; trivial
          | cons _ _ => dsimp only; rw [DbM.pure_eq, DbM.wp_pure]; dsimp only; rw [DbM.wp_abort]; trivial
        · simp only [TableMap.insert, hcon, Bool.false_eq_true, ↓reduceIte]
          rw [DbM.pure_eq, DbM.wp_pure]
          dsimp only
          rw [DbM.pure_eq, DbM.wp_pure]
          have hnone : db.charges.get order = none := by
            cases hg : db.charges.get order with
            | none => rfl
            | some _ => simp [TableMap.contains, hg] at hcon
          exact .inr ⟨jNew, rfl, rfl, hnone, by simpa using hcl, rfl⟩
    · rw [DbM.wp_abort]; trivial

theorem placeOrder_grew (key : String) (order amount : Int64) (m : Moment) (db : ShopDb) :
    (placeOrder key order amount).wp (fun _ db' => Grew db db') m db := by
  unfold placeOrder IdempotencyKeys.once IdempotencyKeys.check IdempotencyKeys.record
  rw [DbM.bind_eq, DbM.wp_bind, DbM.bind_eq, DbM.wp_bind, DbM.bind_eq, DbM.wp_bind,
    TableRef.wp_get, placed_ref, ShopDb.placedRef_getMap]
  cases hget : db.placed.get key with
  | some entry =>
    dsimp only
    split
    · cases placed.payload.decode entry.answer with
      | some _ =>
        dsimp only
        rw [DbM.pure_eq, DbM.wp_pure]
        dsimp only
        rw [DbM.pure_eq, DbM.wp_pure, DbM.pure_eq, DbM.wp_pure]
        exact .inl rfl
      | none =>
        dsimp only
        rw [DbM.pure_eq, DbM.wp_pure]
        dsimp only
        rw [DbM.wp_abort]; trivial
    · rw [DbM.pure_eq, DbM.wp_pure]
      dsimp only
      rw [DbM.wp_abort]; trivial
  | none =>
    dsimp only
    rw [DbM.pure_eq, DbM.wp_pure]
    dsimp only
    rw [DbM.bind_eq, DbM.wp_bind, DbM.wp_nowMs,
      DbM.bind_eq, DbM.wp_bind, DbM.bind_eq, DbM.wp_bind, DbM.wp_nowMs]
    refine DbM.wp_mono (addOrder_grew (Int64.ofNat m.now_ms) order amount m db) ?_
    intro a db₁ hgrew
    rw [DbM.bind_eq, DbM.wp_bind, TableRef.wp_insert]
    split
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [DbM.wp_abort]; trivial
    · split
      · rw [DbM.pure_eq, DbM.wp_pure, DbM.pure_eq, DbM.wp_pure, ShopDb.placedRef_setMap]
        exact hgrew
      · rw [DbM.wp_abort]; trivial

theorem webhookTxn_charges (w : Webhook) (m : Moment) (db : ShopDb) :
    (webhookTxn w).wp (fun _ db' => db'.charges = db.charges) m db := by
  unfold webhookTxn
  rw [DbM.bind_eq, DbM.wp_bind, TableRef.wp_get, ShopDb.ordersRef_getMap]
  cases hget : db.orders.get w.params.order with
  | none =>
    dsimp only
    rw [DbM.pure_eq, DbM.wp_pure]
  | some o =>
    dsimp only
    cases hset : settle o w.params.amount w.state (some w.id) with
    | none =>
      dsimp only
      rw [DbM.pure_eq, DbM.wp_pure]
    | some o' =>
      dsimp only
      rw [DbM.bind_eq, DbM.wp_bind]
      show (DbM.bind (ShopDb.ordersRef.replace o') (fun _ => DbM.pure PUnit.unit)).wp _ _ _
      rw [DbM.wp_bind, TableRef.wp_replace, ShopDb.ordersRef_getMap, ShopDb.ordersRef_setMap]
      split <;> rw [DbM.wp_pure, DbM.pure_eq, DbM.wp_pure]

theorem request_grew {β : Type} {t : TxnM ShopDb ShopError β} (h : IsRequest t)
    (m : Moment) (db : ShopDb) : t.wp (fun _ db' => Grew db db') m db := by
  obtain ⟨cmd, rfl⟩ := h
  cases cmd with
  | place key order amount => exact placeOrder_grew key order amount m db
  | webhook w => exact DbM.wp_mono (webhookTxn_charges w m db) fun _ _ h => .inl h
  | schedule key work every_ms =>
    exact DbM.wp_mono (scheduleJob_same key work every_ms m db) fun _ _ h => .inl h.2

namespace Grew

variable {db db' : ShopDb}

/-- A row of `db` is a row of `db'`. -/
theorem get (h : Grew db db') {id : Int64} {raw : JobRow} (hget : db.charges.get id = some raw) :
    db'.charges.get id = some raw := by
  rcases h with h | ⟨j, -, -, hnone, -, h⟩
  · rw [h]; exact hget
  · have hne : id ≠ j.id := fun e => by rw [e, hnone] at hget; cases hget
    rw [h, TableMap.get_upsert]
    simp [hne, hget]

/-- A row of `db'` is a row of `db`, or the pending job added, which clashes with no row. -/
theorem row (h : Grew db db') {id : Int64} {raw : JobRow} (hget : db'.charges.get id = some raw) :
    db.charges.get id = some raw ∨
      ∃ j : Job Charge, j.status = .pending ∧ j.lease = 0 ∧ j.id = id ∧
        raw = charges.encodeJobRow j ∧ db.charges.get id = none ∧
        ShopDb.chargesRef.clashes db.charges raw = false := by
  rcases h with h | ⟨j, hpending, hlease, hnone, hclash, h⟩
  · exact .inl (h ▸ hget)
  · rw [h, TableMap.get_upsert] at hget
    by_cases hid : id = j.id
    · subst hid
      simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hget
      exact .inr ⟨j, hpending, hlease, rfl, hget.symm, hnone, hget ▸ hclash⟩
    · simp only [beq_eq_false_iff_ne.mpr hid, Bool.false_eq_true, ↓reduceIte] at hget
      exact .inl hget

/-- Two ids `db` had no row of and `db'` has are one: the id of the job added. -/
theorem fresh (h : Grew db db') {id k : Int64} {raw u : JobRow}
    (hnone : db.charges.get id = none) (hget : db'.charges.get id = some raw)
    (hnone' : db.charges.get k = none) (hget' : db'.charges.get k = some u) : id = k := by
  rcases h with h | ⟨j, -, -, -, -, h⟩
  · rw [h, hnone] at hget; cases hget
  · rw [h, TableMap.get_upsert] at hget hget'
    by_cases hid : id = j.id
    · by_cases hk : k = j.id
      · exact hid.trans hk.symm
      · simp [hk, hnone'] at hget'
    · simp [hid, hnone] at hget

end Grew

/-- A row of another id under a row's key clashes with it. -/
theorem charges_clash {m : TableMap Int64 JobRow} {k : Int64} {u v : JobRow}
    (hget : m.get k = some u) (hid : u.id ≠ v.id) (hkey : u.key = v.key) :
    ShopDb.chargesRef.clashes m v = true := by
  rw [← charges_ref, charges_keyIndexed]
  exact List.any_eq_true.mpr ⟨(k, u), (TableMap.get_some_iff_mem _ _ _).mp hget, by simp [hid, hkey]⟩

/-- What `Grew` keeps of the charges' leases: the ids, the keys apart, no lease negative and
none taken back. -/
theorem Grew.leases {db db' : ShopDb} (h : Grew db db') (hwell : Queue.IdWell charges db)
    (hnc : Queue.KeyNoClash charges db) (hnn : Queue.LeaseNonNeg charges db) :
    Queue.IdWell charges db' ∧ Queue.KeyNoClash charges db' ∧
      Queue.LeaseNonNeg charges db' ∧ Queue.LeaseMono charges db db' := by
  simp only [Queue.IdWell, Queue.KeyNoClash, Queue.LeaseNonNeg, Queue.LeaseMono,
    charges_ref, ShopDb.chargesRef_getMap] at hwell hnc hnn ⊢
  refine ⟨fun id raw hget => ?_, fun id raw r' hget hid hkey => ?_, fun id raw hget => ?_,
    fun id raw hget => ⟨raw, h.get hget, Int.le_refl _⟩⟩
  · rcases h.row hget with hold | ⟨j, -, -, hj, rfl, -, -⟩
    · exact hwell id raw hold
    · exact hj
  · rw [Bool.eq_false_iff]
    intro hany
    rw [← charges_ref, charges_keyIndexed] at hany
    obtain ⟨⟨k, u⟩, hmem, hp⟩ := List.any_eq_true.mp hany
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at hp
    have hu := (TableMap.get_some_iff_mem _ _ _).mpr hmem
    rcases h.row hget with hold | ⟨j, -, -, hj, hraw, hnone, hclash⟩
    · rcases h.row hu with huold | ⟨j', -, -, hj', hu', hnone', hclash'⟩
      · have := charges_clash huold hp.1 hp.2
        rw [hnc id raw r' hold hid hkey] at this
        cases this
      · have hne : raw.id ≠ u.id := by
          rw [hwell id raw hold, hu']
          rintro rfl
          rw [show (charges.encodeJobRow j').id = k from hj', hnone'] at hold
          cases hold
        have := charges_clash hold hne (hkey.symm.trans hp.2.symm)
        rw [hclash'] at this
        cases this
    · rcases h.row hu with huold | ⟨j', -, -, hj', hu', hnone', -⟩
      · have := charges_clash huold (hid ▸ hp.1) (hp.2.trans hkey)
        rw [hclash] at this
        cases this
      · refine hp.1 ?_
        rw [hid, hraw, hu']
        show j'.id = j.id
        rw [hj', hj]
        exact h.fresh hnone' hu hnone hget
  · rcases h.row hget with hold | ⟨j, -, hlease, -, rfl, -, -⟩
    · exact hnn id raw hold
    · show 0 ≤ j.lease.toInt
      rw [hlease]; decide

/-- A command a request issues keeps the charges' ids, their keys apart and every lease. -/
theorem request_leaseKeeps {β : Type} {t : TxnM ShopDb ShopError β} (h : IsRequest t) :
    Queue.LeaseKeeps charges t := fun m ids i db a db' i' hwell hnc hnn hrun =>
  (DbM.wp_sound _ _ m db (request_grew h m db) ids i a db' i' hrun).leases hwell hnc hnn

/-- A command a request issues keeps every job of the charges table, and records none done. -/
theorem request_keeps {β : Type} {t : TxnM ShopDb ShopError β} (h : IsRequest t) :
    charges.Keeps t ∧ charges.KeepsDone t := by
  refine ⟨fun m ids i db a db' i' hwell hrun => ?_, fun m ids i db a db' i' hrun j' hj' => ?_⟩
  · have hgrew := DbM.wp_sound _ _ m db (request_grew h m db) ids i a db' i' hrun
    simp only [Queue.IdWell, Queue.Has, charges_ref, ShopDb.chargesRef_getMap] at hwell ⊢
    refine ⟨fun id raw hget => ?_, fun run w ⟨raw, j, hget, hrest⟩ => ⟨raw, j, hgrew.get hget, hrest⟩⟩
    rcases hgrew.row hget with hold | ⟨j, -, -, hj, rfl, -, -⟩
    · exact hwell id raw hold
    · exact hj
  · have hgrew := DbM.wp_sound _ _ m db (request_grew h m db) ids i a db' i' hrun
    simp only [Queue.Done, charges_ref, ShopDb.chargesRef_getMap] at hj' ⊢
    obtain ⟨id, raw, hget, hdec, hdone⟩ := hj'
    rcases hgrew.row hget with hold | ⟨j, hpending, -, -, rfl, -, -⟩
    · exact ⟨j', ⟨id, raw, hold, hdec, hdone⟩, rfl⟩
    · rw [charges.decodeJobRow_encodeJobRow, Option.some.injEq] at hdec
      rw [← hdec, hpending] at hdone
      cases hdone

/-- Recording a charge ended keeps every lease and its bound, and records no job done. -/
theorem onChargeFinished_leases (config : Config) (e : Ending Charge) :
    Queue.LeaseKeeps charges (onChargeFinished config e) ∧
      charges.KeepsDone (onChargeFinished config e) ∧
      charges.BoundKeeps (onChargeFinished config e) := by
  have hsame : ∀ m ids i db a db' i',
      (onChargeFinished config e).run m ids i db = .ok (a, db', i') → db'.charges = db.charges :=
    fun m ids i db a db' i' hrun =>
      DbM.wp_sound _ _ m db (onChargeFinished_charges config e m db) ids i a db' i' hrun
  refine ⟨fun m ids i db a db' i' hwell hnc hnn hrun =>
    (show Grew db db' from .inl (hsame m ids i db a db' i' hrun)).leases hwell hnc hnn,
    fun m ids i db a db' i' hrun j' hj' => ?_, fun m ids i db a db' i' B hlb hrun => ?_⟩
  · have h := hsame m ids i db a db' i' hrun
    simp only [Queue.Done, charges_ref, ShopDb.chargesRef_getMap, h] at hj' ⊢
    exact ⟨j', hj', rfl⟩
  · have h := hsame m ids i db a db' i' hrun
    simpa only [Queue.LeaseBound, charges_ref, ShopDb.chargesRef_getMap, h] using hlb

/-- Recording Stripe's answer on the order keeps every lease and its bound, and records no job done. -/
theorem onChargeAnswered_leases (j : Job Charge) (a : Stripe.Answer) (v : Jobs.Verdict) :
    Queue.LeaseKeeps charges (onChargeAnswered j a v) ∧
      charges.KeepsDone (onChargeAnswered j a v) ∧
      charges.BoundKeeps (onChargeAnswered j a v) := by
  have hsame : ∀ m ids i db res db' i',
      (onChargeAnswered j a v).run m ids i db = .ok (res, db', i') → db'.charges = db.charges :=
    fun m ids i db res db' i' hrun =>
      DbM.wp_sound _ _ m db (onChargeAnswered_charges j a v m db) ids i res db' i' hrun
  refine ⟨fun m ids i db res db' i' hwell hnc hnn hrun =>
    (show Grew db db' from .inl (hsame m ids i db res db' i' hrun)).leases hwell hnc hnn,
    fun m ids i db res db' i' hrun j' hj' => ?_, fun m ids i db res db' i' B hlb hrun => ?_⟩
  · have h := hsame m ids i db res db' i' hrun
    simp only [Queue.Done, charges_ref, ShopDb.chargesRef_getMap, h] at hj' ⊢
    exact ⟨j', hj', rfl⟩
  · have h := hsame m ids i db res db' i' hrun
    simpa only [Queue.LeaseBound, charges_ref, ShopDb.chargesRef_getMap, h] using hlb

theorem onChargeAnswered_keepsDone (j : Job Charge) (a : Stripe.Answer) (v : Jobs.Verdict) :
    charges.KeepsDone (onChargeAnswered j a v) :=
  (onChargeAnswered_leases j a v).2.1

theorem charges_empty (id : Int64) : (charges.ref.getMap ShopDb.empty).get id = none := by
  simp [charges_ref, ShopDb.chargesRef_getMap, ShopDb.empty, EmptyCollection.emptyCollection, TableMap.get_empty]

/-- The payment service records each answer the shop's `classify` reads as `ok`: a payment made,
never a repeat refused. -/
theorem stripe_records (config : Config) (maxDeliveries : Nat) :
    Lease.Records (stripe maxDeliveries) fun a => decide (config.lease.classify a = .ok) :=
  (Lease.records (K := Jobs.Run) (Lanes.Outside.Events.bounded maxDeliveries (Outside.Resource.server Payments.lifecycle))
    Outside.Resource.Answer.isRefused (fun a => !a.isRefused) (fun a h => by simp [h])).read
      Stripe.Answer.modelled _ fun t ht => by
        cases t with
        | made id status => exact ⟨.made id status, rfl, rfl⟩
        | refused _ _ => simp [Config.lease, classify] at ht
        | rejected status _ => by_cases h : status = 429 <;> simp [Config.lease, classify, h] at ht
        | uncertain _ _ => simp [Config.lease, classify] at ht

section Workers

variable {F R : Type} [BEq (F ⊕ Lease.Of Charge)] [LawfulBEq (F ⊕ Lease.Of Charge)]
  (config : Config) (front : F → Workflow ShopDb ShopError (Lease.Call Charge) Stripe.Answer R)
  (hfront : ∀ f, Service.NoCalls (fun {_} t => IsRequest t) (front f)) (workers : Nat)
  (answers : Held → Nat → List Stripe.Answer) (todo : List F)
  (events : Held → List (Event × List F)) (faults : Service.Faults) (maxDeliveries : Nat)
  (idleRounds : Bool) (tasks_max : Nat)

include hfront in
/-- **No two attempts in flight are of one charge under one lease.** In every state
`Check.Service.model` reaches of the shop's charge workers beside any tasks that commit only
what a request issues (an order placed, a webhook), by runs whose leases stay within
`Lease.lease_max`: at most one attempt in flight holds the lease its charge's pending row has,
whatever crashes, fails, is not answered or commits late. -/
theorem charges_oneLease :
    ((Service.model (service config front workers answers todo events faults maxDeliveries
      idleRounds tasks_max)).constrainedSpec fun s => Lease.fits charges s.db).Invariant fun s =>
      Lease.OneLease (Lease.World.view charges s) = true ∧
        Lease.LeasesApart (Lease.World.view charges s) = true :=
  Lease.oneLease (Queue.KeyIndexed.clash_same charges charges_keyIndexed)
    (fun id raw h => by rw [charges_empty] at h; cases h)
    (fun id raw _ h => by rw [charges_empty] at h; cases h)
    (fun id raw h => by rw [charges_empty] at h; cases h)
    (fun f => (hfront f).imp fun _ h => request_leaseKeeps h)
    (fun e => (onChargeFinished_leases config e).1)
    (fun e => (onChargeFinished_leases config e).2.2)
    fun j a v => (onChargeAnswered_leases j a v).1

include hfront in
/-- **A charge recorded done had the call of its run answered.** In every state
`Check.Service.model` reaches of the shop's charge workers beside any tasks that commit only
what a request issues, and the payment service's model: the service answered a call under the
run of every charge done, also when the finish was not answered and commits late. -/
theorem charges_doneAnswered :
    (Service.model (service config front workers answers todo events faults maxDeliveries
      idleRounds tasks_max)).toSpec.Invariant fun s =>
      Lease.DoneAnswered (Lease.World.view charges s) = true :=
  Lease.doneAnswered (fun id raw h => by rw [charges_empty] at h; cases h)
    (fun j ⟨id, raw, h, _⟩ => by rw [charges_empty] at h; cases h)
    (stripe_records config maxDeliveries)
    (fun f => (hfront f).imp fun _ h => request_keeps h) (onChargeFinished_keeps config)
    (fun e => (onChargeFinished_leases config e).2.1)
    onChargeAnswered_keeps onChargeAnswered_keepsDone

end Workers

end Shop
