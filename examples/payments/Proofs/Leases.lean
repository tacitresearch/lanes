/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Proofs.Service

/-! The lease worker's invariants of the shop: one lease an attempt, and a charge done was answered. -/

namespace Shop

open Lanes Lanes.Db Lanes.Db.Jobs Lanes.Check

/-- The charges table has no unique index but its key. -/
theorem charges_keyIndexed : Queue.KeyIndexed ShopDb.chargesRef := by
  intro m v
  simp only [TableRef.clashes, Table.clashes, ShopDb.chargesRef, JobRow.tableCodec,
    JobRow.tableOf, JobRow.table, byKey, byDue, List.any_map, Table.keyOf, JobRow.toRow, Index.project,
    List.any_cons, List.any_nil, Bool.true_and, Bool.false_and, Bool.or_false]
  congr 1; funext kv
  rw [Bool.eq_iff_iff]
  simp [bne_iff_ne]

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
    have hkey : ShopDb.ordersRef.codec.key.keyOf { id := order, amount, status := .placed, stripeChargeId := none } = order := rfl
    rw [hclash, hkey]
    simp only [Bool.false_eq_true, ↓reduceIte, TableMap.insert, hnotcon]
    rw [DbM.bind_eq, DbM.wp_bind]
    unfold Queue.enqueueWithIdM
    dsimp only
    split
    · rw [DbM.bind_eq, DbM.wp_bind, TableRef.wp_insert, ShopDb.chargesRef_getMap, ShopDb.chargesRef_setMap]
      let jNew : Job Charge :=
        { id := order, key := chargeKey order, work := { order, amount, placed_ms := now_ms }
          due_ms := now_ms, status := .pending, attempts := 0, lease := 0, every_ms := 0
          created_at_ms := now_ms }
      have hkeyCh : ShopDb.chargesRef.codec.key.keyOf (charges.encodeJobRow jNew) = order := rfl
      split
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [DbM.bind_eq, DbM.wp_bind, TableRef.wp_scanWhere]
        cases (TableMap.scanInOrder _ _ _ 1) with
        | nil => dsimp only; rw [DbM.wp_abort]; trivial
        | cons _ _ => dsimp only; rw [DbM.pure_eq, DbM.wp_pure]; dsimp only; rw [DbM.wp_abort]; trivial
      · next hnoclash =>
        dsimp only
        rw [hkeyCh]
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
          exact .inr ⟨jNew, rfl, rfl, hnone, by simpa using hnoclash, rfl⟩
    · rw [DbM.wp_abort]; trivial

theorem placeOrder_grew (key : String) (order amount : Int64) (m : Moment) (db : ShopDb) :
    (placeOrder key order amount).wp (fun _ db' => Grew db db') m db := by
  unfold placeOrder Keys.onceM Keys.checkM Keys.recordM
  rw [DbM.bind_eq, DbM.wp_bind, DbM.bind_eq, DbM.wp_bind, DbM.bind_eq, DbM.wp_bind,
    TableRef.wp_get, ShopDb.placedRef_getMap]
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

/-- A command a request to the shop issues: an order placed or a webhook, not the charge worker's
claim or finish. -/
def ShopCmd.ofRequest : ∀ {β : Type}, ShopCmd β → Prop
  | _, .place .. | _, .webhook _ => True
  | _, .claim _ | _, .finish .. => False

/-- The transaction is a command a request issues. -/
def IsRequest (config : Config) {β : Type} (t : ShopTxn β) : Prop :=
  ∃ cmd : ShopCmd β, cmd.ofRequest ∧ t = (cmdHandler config).run cmd

theorem request_grew {config : Config} {β : Type} {t : ShopTxn β} (h : IsRequest config t)
    (m : Moment) (db : ShopDb) : t.wp (fun _ db' => Grew db db') m db := by
  obtain ⟨cmd, hreq, rfl⟩ := h
  cases cmd with
  | place key order amount => exact placeOrder_grew key order amount m db
  | webhook w => exact DbM.wp_mono (webhookTxn_charges w m db) fun _ _ h => .inl h
  | claim _ => exact hreq.elim
  | finish _ _ _ => exact hreq.elim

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
  rw [charges_keyIndexed]
  exact List.any_eq_true.mpr ⟨(k, u), (TableMap.get_some_iff_mem _ _ _).mp hget, by simp [hid, hkey]⟩

/-- What `Grew` keeps of the charges' leases: the ids, the keys apart, no lease negative and
none taken back. -/
theorem Grew.leases {db db' : ShopDb} (h : Grew db db') (hwell : Queue.IdWell ShopDb.chargesRef db)
    (hnc : Queue.KeyNoClashM ShopDb.chargesRef db) (hnn : Queue.LeaseNonNegM ShopDb.chargesRef db) :
    Queue.IdWell ShopDb.chargesRef db' ∧ Queue.KeyNoClashM ShopDb.chargesRef db' ∧
      Queue.LeaseNonNegM ShopDb.chargesRef db' ∧ Queue.LeaseMonoM ShopDb.chargesRef db db' := by
  simp only [Queue.IdWell, Queue.KeyNoClashM, Queue.LeaseNonNegM, Queue.LeaseMonoM,
    ShopDb.chargesRef_getMap] at hwell hnc hnn ⊢
  refine ⟨fun id raw hget => ?_, fun id raw r' hget hid hkey => ?_, fun id raw hget => ?_,
    fun id raw hget => ⟨raw, h.get hget, Int.le_refl _⟩⟩
  · rcases h.row hget with hold | ⟨j, -, -, hj, rfl, -, -⟩
    · exact hwell id raw hold
    · exact hj
  · rw [Bool.eq_false_iff]
    intro hany
    rw [charges_keyIndexed] at hany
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
theorem request_leaseKeeps {config : Config} {β : Type} {t : ShopTxn β} (h : IsRequest config t) :
    Queue.LeaseKeepsM ShopDb.chargesRef t := fun m ids i db a db' i' hwell hnc hnn hrun =>
  (DbM.wp_sound _ _ m db (request_grew h m db) ids i a db' i' hrun).leases hwell hnc hnn

/-- A command a request issues keeps every job of the charges table, and records none done. -/
theorem request_keeps {config : Config} {β : Type} {t : ShopTxn β} (h : IsRequest config t) :
    charges.KeepsM ShopDb.chargesRef t ∧ charges.KeepsDoneM ShopDb.chargesRef t := by
  refine ⟨fun m ids i db a db' i' hwell hrun => ?_, fun m ids i db a db' i' hrun j' hj' => ?_⟩
  · have hgrew := DbM.wp_sound _ _ m db (request_grew h m db) ids i a db' i' hrun
    simp only [Queue.IdWell, Queue.HasM, ShopDb.chargesRef_getMap] at hwell ⊢
    refine ⟨fun id raw hget => ?_, fun run w ⟨raw, j, hget, hrest⟩ => ⟨raw, j, hgrew.get hget, hrest⟩⟩
    rcases hgrew.row hget with hold | ⟨j, -, -, hj, rfl, -, -⟩
    · exact hwell id raw hold
    · exact hj
  · have hgrew := DbM.wp_sound _ _ m db (request_grew h m db) ids i a db' i' hrun
    simp only [Queue.DoneM, ShopDb.chargesRef_getMap] at hj' ⊢
    obtain ⟨id, raw, hget, hdec, hdone⟩ := hj'
    rcases hgrew.row hget with hold | ⟨j, hpending, -, -, rfl, -, -⟩
    · exact ⟨j', ⟨id, raw, hold, hdec, hdone⟩, rfl⟩
    · rw [charges.decodeJobRow_encodeJobRow, Option.some.injEq] at hdec
      rw [← hdec, hpending] at hdone
      cases hdone

/-- Recording a charge finished keeps every lease and records no job done. -/
theorem onChargeFinished_leases (config : Config) (j : Job Charge) (v : Jobs.Verdict) :
    Queue.LeaseKeepsM ShopDb.chargesRef (onChargeFinished config j v) ∧
      charges.KeepsDoneM ShopDb.chargesRef (onChargeFinished config j v) := by
  have hsame : ∀ m ids i db a db' i',
      (onChargeFinished config j v).run m ids i db = .ok (a, db', i') → Grew db db' :=
    fun m ids i db a db' i' hrun =>
      .inl (DbM.wp_sound _ _ m db (onChargeFinished_charges config j v m db) ids i a db' i' hrun)
  refine ⟨fun m ids i db a db' i' hwell hnc hnn hrun =>
    (hsame m ids i db a db' i' hrun).leases hwell hnc hnn, fun m ids i db a db' i' hrun j' hj' => ?_⟩
  have h : db'.charges = db.charges :=
    DbM.wp_sound _ _ m db (onChargeFinished_charges config j v m db) ids i a db' i' hrun
  simp only [Queue.DoneM, ShopDb.chargesRef_getMap, h] at hj' ⊢
  exact ⟨j', hj', rfl⟩

theorem charges_empty (id : Int64) : (ShopDb.chargesRef.getMap ShopDb.empty).get id = none := by
  simp [ShopDb.chargesRef_getMap, ShopDb.empty, EmptyCollection.emptyCollection, TableMap.get_empty]

/-- The payment service records each answer the shop's `classify` reads as `ok`: a payment made,
never a repeat refused. -/
theorem stripe_records (config : Config) (maxDeliveries : Nat) :
    Lease.Records (stripe maxDeliveries) fun a => decide (config.lease.classify a = .ok) :=
  (Lease.records (K := Jobs.Run) (Lanes.Events.bounded maxDeliveries (Effects.server Payments.lifecycle))
    Effects.Answer.isRefused (fun a => !a.isRefused) (fun a h => by simp [h])).read
      Stripe.Answer.modelled _ fun t ht => by
        cases t with
        | made id status => exact ⟨.made id status, rfl, rfl⟩
        | refused _ _ => simp [Config.lease, classify] at ht
        | rejected status _ => by_cases h : status = 429 <;> simp [Config.lease, classify, h] at ht
        | uncertain _ _ => simp [Config.lease, classify] at ht

section Workers

variable {F R : Type} [BEq (F ⊕ Lease.Of Charge)] [LawfulBEq (F ⊕ Lease.Of Charge)]
  (config : Config) (front : F → Program ShopDb ShopError (Lease.Call Charge) Stripe.Answer R)
  (hfront : ∀ f, Service.Front (fun {_} t => IsRequest config t) (front f)) (workers : Nat)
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
      idleRounds tasks_max)).constrainedSpec fun s => Lease.fits ShopDb.chargesRef s.db).Invariant fun s =>
      Lease.OneLease (Lease.World.view charges ShopDb.chargesRef s) = true ∧
        Lease.LeasesApart (Lease.World.view charges ShopDb.chargesRef s) = true :=
  Lease.oneLease (fun _ => rfl) charges_keyIndexed.clash_same
    (fun id raw h => by rw [charges_empty] at h; cases h)
    (fun id raw _ h => by rw [charges_empty] at h; cases h)
    (fun id raw h => by rw [charges_empty] at h; cases h)
    (fun f => (hfront f).imp fun _ h => request_leaseKeeps h)
    fun j v => (onChargeFinished_leases config j v).1

include hfront in
/-- **A charge recorded done had the call of its run answered.** In every state
`Check.Service.model` reaches of the shop's charge workers beside any tasks that commit only
what a request issues, and the payment service's model: the service answered a call under the
run of every charge done, also when the finish was not answered and commits late. -/
theorem charges_doneAnswered :
    (Service.model (service config front workers answers todo events faults maxDeliveries
      idleRounds tasks_max)).toSpec.Invariant fun s =>
      Lease.DoneAnswered (Lease.World.view charges ShopDb.chargesRef s) = true :=
  Lease.doneAnswered (fun _ => rfl) (fun id raw h => by rw [charges_empty] at h; cases h)
    (fun j ⟨id, raw, h, _⟩ => by rw [charges_empty] at h; cases h)
    (stripe_records config maxDeliveries)
    (fun f => (hfront f).imp fun _ h => request_keeps h) (onChargeFinished_keeps config)
    fun j v => (onChargeFinished_leases config j v).2

end Workers

end Shop
