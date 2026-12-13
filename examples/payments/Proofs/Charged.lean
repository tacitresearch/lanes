/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lanes.Proofs
import Shop.Jobs
import Proofs.Stripe
import Proofs.Invariants

/-! Every command of the shop keeps each charge row under its order and each order with its charge, and keeps every job of the charges table. -/

namespace Shop

open Lanes Lanes.Db Lanes.Db.DbM Lanes.Db.Jobs

instance : charges.payload.Lawful := inferInstanceAs (Payload.json (W := Charge)).Lawful
instance : placed.payload.Lawful := inferInstanceAs Payload.bool.Lawful

/-- Combined database invariant: every charge row is keyed by its own order id and runs once,
every placed order has its corresponding charge row, and every order row is keyed by its own id. -/
def ShopInv (db : ShopDb) : Prop := AllKeyed db ∧ Charged db ∧ OrdersKeyed db

/-- A charge job for `(run, work)` is present in `db.charges` and decodes cleanly. -/
def HasCharge (run : Jobs.Run) (work : Charge) (db : ShopDb) : Prop :=
  ∃ r j, db.charges.get run.job = some r ∧ charges.decodeJobRow r = some j ∧
    j.id = run.job ∧ j.work = work ∧ j.runs = run.number

theorem paidMonotonic_refl (db : ShopDb) : PaidMonotonic db db :=
  fun _ o hget hpaid => ⟨o, hget, hpaid, rfl⟩

theorem paidMonotonic_trans {a b c : ShopDb}
    (hab : PaidMonotonic a b) (hbc : PaidMonotonic b c) : PaidMonotonic a c := by
  intro id o hget hpaid
  obtain ⟨o₁, hget₁, hpaid₁, hamt₁⟩ := hab id o hget hpaid
  obtain ⟨o₂, hget₂, hpaid₂, hamt₂⟩ := hbc id o₁ hget₁ hpaid₁
  exact ⟨o₂, hget₂, hpaid₂, hamt₂.trans hamt₁⟩

theorem idWell_of_allKeyed {db : ShopDb} (hK : AllKeyed db) : Queue.IdWell charges db :=
  fun id raw h => (hK id raw (by simpa [charges_ref, ShopDb.chargesRef_getMap] using h)).1

private def StepPost (db db' : ShopDb) : Prop :=
  ShopInv db' ∧
    (∀ run work, HasCharge run work db → HasCharge run work db') ∧
    PaidMonotonic db db'

private theorem stepPost_refl {db : ShopDb} (hInv : ShopInv db) : StepPost db db :=
  ⟨hInv, fun _ _ h => h, paidMonotonic_refl db⟩

private theorem stepPost_trans {a b c : ShopDb}
    (hab : StepPost a b) (hbc : StepPost b c) : StepPost a c :=
  ⟨hbc.1, fun r w h => hbc.2.1 r w (hab.2.1 r w h), paidMonotonic_trans hab.2.2 hbc.2.2⟩

private theorem replace_orders_stepPost {db : ShopDb} {k : Int64} {o o' : Order} {m : Moment}
    (hInv : ShopInv db) (hget : db.orders.get k = some o) (hid : o'.id = k)
    (hpaid : o.status = .paid → o'.status = .paid ∧ o'.amount = o.amount) :
    (ShopDb.ordersRef.replace_ (E := ShopError) o').wp (fun _ db' => StepPost db db') m db := by
  obtain ⟨hK, hC, hO⟩ := hInv
  db_wp [ShopDb.ordersRef_codec, orders.keyOf_eq]
  refine ⟨⟨hK, ?_, ?_⟩, fun _ _ h => h, ?_⟩
  · intro id ox hg
    rw [TableMap.get_update_snd] at hg
    by_cases hkeq : id = o'.id
    · subst hkeq; exact hC o'.id o (hid.symm ▸ hget)
    · simp only [beq_eq_false_iff_ne.mpr hkeq, Bool.false_eq_true, ↓reduceIte] at hg
      exact hC id ox hg
  · intro id ox hg
    rw [TableMap.get_update_snd] at hg
    by_cases hkeq : id = o'.id
    · subst hkeq
      simp only [beq_self_eq_true, ↓reduceIte, Option.map_eq_some_iff] at hg
      obtain ⟨_, _, rfl⟩ := hg
      rfl
    · simp only [beq_eq_false_iff_ne.mpr hkeq, Bool.false_eq_true, ↓reduceIte] at hg
      exact hO id ox hg
  · intro id op hg hp
    by_cases hkeq : id = o'.id
    · have hkop : id = k := hkeq.trans hid
      subst hkop
      rw [hget, Option.some.injEq] at hg
      subst hg
      obtain ⟨hp', hamt'⟩ := hpaid hp
      refine ⟨o', ?_, hp', hamt'⟩
      rw [hid, TableMap.get_update_snd]
      simp [hget]
    · refine ⟨op, ?_, hp, rfl⟩
      rw [TableMap.get_update_snd]
      simp [beq_eq_false_iff_ne.mpr hkeq, hg]

private theorem onChargeFinished_preserves_all (config : Config) (e : Ending Charge)
    (m : Moment) (db : ShopDb) (hInv : ShopInv db) :
    (onChargeFinished config e).wp (fun _ db' => StepPost db db') m db := by
  cases e with
  | failed _ | cancelled _ | unreadable _ =>
    unfold onChargeFinished
    db_wp
    exact stepPost_refl hInv
  | done j =>
    unfold onChargeFinished
    dsimp only
    rw [DbM.bind_eq, DbM.wp_bind, TableRef.wp_get, ShopDb.ordersRef_getMap]
    cases hget : db.orders.get j.work.order with
    | none =>
      dsimp only; db_wp; exact stepPost_refl hInv
    | some o =>
      dsimp only
      split
      · exact replace_orders_stepPost hInv hget (hInv.2.2 j.work.order o hget) (fun hp => ⟨hp, rfl⟩)
      · db_wp; exact stepPost_refl hInv

private theorem onChargeAnswered_preserves_all (j : Job Charge) (a : Stripe.Answer) (v : Verdict)
    (m : Moment) (db : ShopDb) (hInv : ShopInv db) :
    (onChargeAnswered j a v).wp (fun _ db' => StepPost db db') m db := by
  cases a with
  | refused _ _ | rejected _ _ | uncertain _ _ =>
    unfold onChargeAnswered
    db_wp
    exact stepPost_refl hInv
  | made intent _ =>
    unfold onChargeAnswered
    dsimp only
    rw [DbM.bind_eq, DbM.wp_bind, TableRef.wp_get, ShopDb.ordersRef_getMap]
    cases hget : db.orders.get j.work.order with
    | none =>
      dsimp only; db_wp; exact stepPost_refl hInv
    | some o =>
      dsimp only
      exact replace_orders_stepPost hInv hget (hInv.2.2 j.work.order o hget) (fun hp => ⟨hp, rfl⟩)

private theorem addOrder_preserves_all (now_ms order amount : Int64) (m : Moment) (db : ShopDb)
    (hInv : ShopInv db) :
    (addOrder now_ms order amount).wp (fun _ db' => StepPost db db') m db := by
  obtain ⟨hK, hC, hO⟩ := hInv
  unfold addOrder
  db_wp [ShopDb.ordersRef_codec, orders.keyOf_eq]
  cases hget : db.orders.get order with
  | some _ => db_wp; exact stepPost_refl ⟨hK, hC, hO⟩
  | none =>
    db_wp [ShopDb.ordersRef_codec, orders.keyOf_eq, TableMap.insert_of_get_none hget, true_implies,
      not_true_eq_false, false_implies]
    refine charges.wp_enqueueWithId _ _ _ m _ ?_ (fun _ _ => by simp [DbM.wp_abort])
    intro jNew rNew _ hcon
    db_wp [charges_ref]
    rw [TableMap.insert_of_get_none (by simpa [TableMap.contains] using hcon)]
    have hgetChNone : db.charges.get order = none := by
      cases hg : db.charges.get order with
      | none => rfl
      | some _ => simp [TableMap.contains, hg] at hcon
    refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
    · intro id r hg
      rw [TableMap.get_upsert] at hg
      by_cases heq : id = order
      · subst heq
        simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hg; subst hg
        refine ⟨rfl, fun j hj => ?_⟩
        rw [charges.decodeJobRow_encodeJobRow, Option.some.injEq] at hj; subst hj
        exact ⟨⟨rfl, rfl⟩, rfl, rfl⟩
      · simp only [beq_eq_false_iff_ne.mpr heq, Bool.false_eq_true, ↓reduceIte] at hg
        exact hK id r hg
    · intro id o hg
      rw [TableMap.get_upsert] at hg
      by_cases heq : id = order
      · subst heq
        exact ⟨rNew, jNew, by simp [rNew], charges.decodeJobRow_encodeJobRow jNew, rfl, rfl⟩
      · simp only [beq_eq_false_iff_ne.mpr heq, Bool.false_eq_true, ↓reduceIte] at hg
        obtain ⟨r₀, j₀, hcg, hdec, hid, hord⟩ := hC id o hg
        refine ⟨r₀, j₀, ?_, hdec, hid, hord⟩
        rw [TableMap.get_upsert]; simp [beq_eq_false_iff_ne.mpr heq, hcg]
    · intro id o hg
      rw [TableMap.get_upsert] at hg
      by_cases heq : id = order
      · subst heq
        simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hg; subst hg
        rfl
      · simp only [beq_eq_false_iff_ne.mpr heq, Bool.false_eq_true, ↓reduceIte] at hg
        exact hO id o hg
    · intro run work ⟨r₀, j₀, hcg, hdec, hid, hwork, hruns⟩
      have hne : run.job ≠ order := fun h => by rw [h, hgetChNone] at hcg; cases hcg
      refine ⟨r₀, j₀, ?_, hdec, hid, hwork, hruns⟩
      rw [TableMap.get_upsert]; simp [beq_eq_false_iff_ne.mpr hne, hcg]
    · intro id o hg hp
      have hne : id ≠ order := fun h => by rw [h, hget] at hg; cases hg
      refine ⟨o, ?_, hp, rfl⟩
      rw [TableMap.get_upsert]; simp [beq_eq_false_iff_ne.mpr hne, hg]

private theorem placeOrder_preserves_all (key : String) (order amount : Int64)
    (m : Moment) (db : ShopDb) (hInv : ShopInv db) :
    (placeOrder key order amount).wp (fun _ db' => StepPost db db') m db := by
  unfold placeOrder
  rw [DbM.bind_eq, DbM.wp_bind]
  refine placed.wp_once key (placeHash order amount) _ (ShopError.keyPayloadMismatch key) _ m db
    (fun _ _ _ _ _ => by simp only [DbM.pure_eq, DbM.wp_pure]; exact stepPost_refl hInv) ?_
  intro _
  rw [DbM.bind_eq, DbM.wp_bind, DbM.wp_nowMs]
  refine DbM.wp_mono (addOrder_preserves_all (Int64.ofNat m.now_ms) order amount m db hInv) ?_
  intro _ db₁ hpost _ _ _
  simp only [placed_ref, ShopDb.placedRef_setMap, DbM.pure_eq, DbM.wp_pure]
  exact hpost

private theorem settle_some {o o' : Order} {amount : Int64} {status : Payments.Status}
    {intentId : Option String} (h : settle o amount status intentId = some o') :
    o'.id = o.id ∧ o.status ≠ .paid := by
  unfold settle at h
  split at h
  · split at h
    · split at h
      · cases h
      · next hne => simp only [Option.some.injEq] at h; subst h; exact ⟨rfl, hne⟩
    · split at h
      · next hpl => simp only [Option.some.injEq] at h; subst h; exact ⟨rfl, by rw [hpl]; decide⟩
      · cases h
    · cases h
  · cases h

private theorem webhookTxn_preserves_all (w : Webhook) (m : Moment) (db : ShopDb)
    (hInv : ShopInv db) :
    (webhookTxn w).wp (fun _ db' => StepPost db db') m db := by
  unfold webhookTxn
  rw [DbM.bind_eq, DbM.wp_bind, TableRef.wp_get, ShopDb.ordersRef_getMap]
  cases hget : db.orders.get w.params.order with
  | none =>
    dsimp only
    rw [DbM.pure_eq, DbM.wp_pure]
    exact stepPost_refl hInv
  | some o =>
    dsimp only
    cases hset : settle o w.params.amount w.state (some w.id) with
    | none =>
      dsimp only
      rw [DbM.pure_eq, DbM.wp_pure]
      exact stepPost_refl hInv
    | some o' =>
      dsimp only
      rw [DbM.bind_eq, DbM.wp_bind]
      obtain ⟨hid, hnotpaid⟩ := settle_some hset
      refine DbM.wp_mono (replace_orders_stepPost hInv hget (hid.trans (hInv.2.2 _ _ hget))
        (fun hp => absurd hp hnotpaid)) ?_
      intro _ _ hpost
      rw [DbM.pure_eq, DbM.wp_pure]
      exact hpost

/-- **Every router or CLI command of the shop keeps its invariant, every charge, and paid orders.** -/
private theorem cmdHandler_preserves_all {R : Type} (cmd : Cmd R) (m : Moment)
    (db : ShopDb) (hInv : ShopInv db) :
    (cmdHandler.run cmd).wp (fun _ db' => StepPost db db') m db := by
  cases cmd with
  | place key order amount => exact placeOrder_preserves_all key order amount m db hInv
  | webhook w => exact webhookTxn_preserves_all w m db hInv

/-- A charge row written again in place keeps the shop's invariant, every charge and paid
orders. -/
private theorem reworked_stepPost {db : ShopDb} {t' : TableMap Int64 JobRow} (hInv : ShopInv db)
    (h : charges.Reworked db.charges t') : StepPost db { db with charges := t' } := by
  obtain ⟨hK, hC, hO⟩ := hInv
  obtain ⟨id, raw, r', hget, hrid, rfl, hrel⟩ := h
  have hfwd : ∀ j, charges.decodeJobRow raw = some j →
      ∃ j', charges.decodeJobRow r' = some j' ∧ j.Same j' := by
    intro j hj
    rw [hj] at hrel
    generalize charges.decodeJobRow r' = d at hrel
    cases hrel with | some hs => exact ⟨_, rfl, hs⟩
  have hbwd : ∀ j', charges.decodeJobRow r' = some j' →
      ∃ j, charges.decodeJobRow raw = some j ∧ j.Same j' := by
    intro j' hj'
    rw [hj'] at hrel
    generalize charges.decodeJobRow raw = d at hrel
    cases hrel with | some hs => exact ⟨_, rfl, hs⟩
  have hgetu : ∀ k, (db.charges.update id fun _ => r').2.get k =
      if k = id then some r' else db.charges.get k := by
    intro k
    rw [TableMap.get_update_snd]
    by_cases hk : k = id <;> simp [hk, hget]
  refine ⟨⟨fun k r hg => ?_, fun k o hg => ?_, hO⟩,
    fun run work ⟨r₀, j₀, hg, hdec, hid, hwork, hruns⟩ => ?_, fun k o hg hp => ⟨o, hg, hp, rfl⟩⟩
  · change (db.charges.update id fun _ => r').2.get k = some r at hg
    rw [hgetu] at hg
    split at hg
    · next hk =>
      subst hk
      obtain rfl := Option.some.inj hg
      refine ⟨hrid, fun j' hj' => ?_⟩
      obtain ⟨j, hj, hs⟩ := hbwd j' hj'
      obtain ⟨⟨hkey, hev⟩, hjid, hjord⟩ := (hK k raw hget).2 j hj
      exact ⟨⟨by rw [hs.2.1, hs.2.2.1, hkey], by rw [hs.2.2.2.1, hev]⟩, hs.1.trans hjid,
        by rw [hs.2.2.1, hjord]⟩
    · exact hK k r hg
  · obtain ⟨r₀, j₀, hcg, hdec, hid, hord⟩ := hC k o hg
    show ∃ r j, (db.charges.update id fun _ => r').2.get k = some r ∧ _
    by_cases hk : k = id
    · subst hk
      rw [hget, Option.some.injEq] at hcg
      subst hcg
      obtain ⟨j', hj', hs⟩ := hfwd j₀ hdec
      exact ⟨r', j', by rw [hgetu]; simp, hj', hs.1.trans hid, by rw [hs.2.2.1, hord]⟩
    · exact ⟨r₀, j₀, by rw [hgetu]; simp [hk, hcg], hdec, hid, hord⟩
  · show ∃ r j, (db.charges.update id fun _ => r').2.get run.job = some r ∧ _
    by_cases hk : run.job = id
    · rw [hk, hget, Option.some.injEq] at hg
      subst hg
      have hev : j₀.every_ms = 0 := ((hK id _ hget).2 j₀ hdec).1.2
      obtain ⟨j', hj', hs⟩ := hfwd j₀ hdec
      refine ⟨r', j', by rw [hgetu, hk]; simp, hj', hs.1.trans hid, hs.2.2.1.trans hwork, ?_⟩
      rw [hs.2.2.2.2.2.2 (by rw [hev]; decide), hruns]
    · exact ⟨r₀, j₀, by rw [hgetu]; simp [hk, hg], hdec, hid, hwork, hruns⟩

/-- **Every worker command (`Lease.Cmd Charge Stripe.Answer`) keeps the shop's invariant, every
charge, and paid orders.** -/
private theorem workerHandler_preserves_all (config : Config) {R : Type}
    (cmd : Lease.Cmd Charge Stripe.Answer R) (m : Moment)
    (db : ShopDb) (hInv : ShopInv db) :
    ((Lease.cmdHandler charges config.jobs (onChargeFinished config) onChargeAnswered).run cmd).wp
      (fun _ db' => StepPost db db') m db :=
  Lease.wp_cmdHandler_reworked charges config.jobs (onChargeFinished config) onChargeAnswered cmd
    m db (stepPost_refl hInv) (fun _ h => idWell_of_allKeyed h.1.1)
    (fun _ _ h hr => stepPost_trans h (reworked_stepPost h.1 hr))
    (fun e db₁ h => DbM.wp_mono (onChargeFinished_preserves_all config e m db₁ h.1)
      fun _ _ h' => stepPost_trans h h')
    (fun job a v db₁ h => DbM.wp_mono (onChargeAnswered_preserves_all job a v m db₁ h.1)
      fun _ _ h' => stepPost_trans h h')

/-- Every worker command preserves `ShopInv`. -/
theorem workerHandler_preserves (config : Config) :
    DbM.CmdPreserves
      (Lease.cmdHandler charges config.jobs (onChargeFinished config) onChargeAnswered).run
      ShopInv :=
  fun cmd m db hInv =>
    DbM.wp_mono (workerHandler_preserves_all config cmd m db hInv) fun _ _ h => h.1

/-- Every worker command preserves `PaidMonotonic` from `ShopInv`. -/
theorem workerHandler_stepPreserves_paid (config : Config) :
    DbM.CmdStepPreserves
      (Lease.cmdHandler charges config.jobs (onChargeFinished config) onChargeAnswered).run
      ShopInv PaidMonotonic :=
  fun cmd m db hInv =>
    DbM.wp_mono (workerHandler_preserves_all config cmd m db hInv) fun _ _ h => h.2.2

/-- Every router command preserves `ShopInv`. -/
theorem cmdHandler_preserves : DbM.CmdPreserves cmdHandler.run ShopInv :=
  fun cmd m db hInv =>
    DbM.wp_mono (cmdHandler_preserves_all cmd m db hInv) fun _ _ h => h.1

/-- Every router command preserves `PaidMonotonic` from `ShopInv`. -/
theorem cmdHandler_stepPreserves_paid :
    DbM.CmdStepPreserves cmdHandler.run ShopInv PaidMonotonic :=
  fun cmd m db hInv =>
    DbM.wp_mono (cmdHandler_preserves_all cmd m db hInv) fun _ _ h => h.2.2

theorem shopInv_empty : ShopInv ShopDb.empty :=
  ⟨fun _ _ h => by simp [ShopDb.empty, EmptyCollection.emptyCollection, TableMap.get_empty] at h,
   fun _ _ h => by simp [ShopDb.empty, EmptyCollection.emptyCollection, TableMap.get_empty] at h,
   fun _ _ h => by simp [ShopDb.empty, EmptyCollection.emptyCollection, TableMap.get_empty] at h⟩

/-! ## The jobs of the charges table are kept -/

/-- Under `AllKeyed` a charge runs once, so the table has it under a run exactly when it has it
at that run. -/
theorem has_iff {db : ShopDb} (hK : AllKeyed db) (run : Jobs.Run) (work : Charge) :
    charges.Has db run work ↔ HasCharge run work db := by
  simp only [Queue.Has, HasCharge, charges_ref, ShopDb.chargesRef_getMap]
  constructor
  · rintro ⟨raw, j, hget, hdec, hid, hwork, -, honce⟩
    have hev := ((hK _ raw hget).2 j hdec).1.2
    exact ⟨raw, j, hget, hdec, hid, hwork, honce (by rw [hev]; decide)⟩
  · rintro ⟨raw, j, hget, hdec, hid, hwork, hruns⟩
    exact ⟨raw, j, hget, hdec, hid, hwork, by rw [hruns]; exact Int64.le_refl _, fun _ => hruns⟩

/-- A router command of the shop is `Lease.Safe`: it keeps `ShopInv` and every job of the charges
table. -/
theorem cmdHandler_safe {R : Type} (cmd : Cmd R) :
    Lease.Safe ShopInv charges (cmdHandler.run cmd) := by
  intro m ids i db a db' i' hInv _ hrun
  obtain ⟨hInv', hH, _⟩ := DbM.wp_sound _ _ m db (cmdHandler_preserves_all cmd m db hInv)
    ids i a db' i' hrun
  exact ⟨hInv', idWell_of_allKeyed hInv'.1, fun run w h =>
    (has_iff hInv'.1 run w).mpr (hH run w ((has_iff hInv.1 run w).mp h))⟩

theorem onChargeFinished_charges (config : Config) (e : Ending Charge)
    (m : Moment) (db : ShopDb) :
    (onChargeFinished config e).wp (fun _ db' => db'.charges = db.charges) m db := by
  cases e <;> unfold onChargeFinished <;> db_wp
  split <;> db_wp

theorem onChargeAnswered_charges (j : Job Charge) (a : Stripe.Answer) (v : Verdict)
    (m : Moment) (db : ShopDb) :
    (onChargeAnswered j a v).wp (fun _ db' => db'.charges = db.charges) m db := by
  cases a <;> unfold onChargeAnswered <;> db_wp
  split <;> db_wp

/-- A transaction that leaves the charges as they were grows the table, by no job. -/
theorem grew_of_charges {db db' : ShopDb} (h : db'.charges = db.charges) : charges.Grew db db' :=
  .of_getMap (.refl db) h

theorem onChargeFinished_grew (config : Config) (e : Ending Charge) (m : Moment) (db : ShopDb) :
    (onChargeFinished config e).wp (fun _ db' => charges.Grew db db') m db :=
  DbM.wp_mono (onChargeFinished_charges config e m db) fun _ _ h => grew_of_charges h

theorem onChargeAnswered_grew (j : Job Charge) (a : Stripe.Answer) (v : Verdict) (m : Moment)
    (db : ShopDb) : (onChargeAnswered j a v).wp (fun _ db' => charges.Grew db db') m db :=
  DbM.wp_mono (onChargeAnswered_charges j a v m db) fun _ _ h => grew_of_charges h

/-- Recording a charge finished leaves the charges table as it was. -/
theorem onChargeFinished_keeps (config : Config) (e : Ending Charge) :
    charges.Keeps (onChargeFinished config e) :=
  .of_grew charges (onChargeFinished_grew config e)

/-- Recording Stripe's answer on the order leaves the charges table as it was. -/
theorem onChargeAnswered_keeps (j : Job Charge) (a : Stripe.Answer) (v : Verdict) :
    charges.Keeps (onChargeAnswered j a v) :=
  .of_grew charges (onChargeAnswered_grew j a v)

end Shop
