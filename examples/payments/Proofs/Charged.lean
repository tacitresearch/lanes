/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lanes.Proofs
import Shop.Jobs
import Proofs.Stripe

/-! Every command of the shop keeps each charge row under its order and each order with its charge, and keeps every job of the charges table. -/

namespace Shop

open Lanes Lanes.Db Lanes.Db.DbM Lanes.Db.Jobs

instance : charges.payload.Lawful := inferInstanceAs (Payload.json (W := Charge)).Lawful
instance : placed.payload.Lawful := inferInstanceAs Payload.bool.Lawful
instance : schedules.payload.Lawful := inferInstanceAs Payload.text.Lawful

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

private def StepPost (db db' : ShopDb) : Prop :=
  ShopInv db' ∧
    (∀ run work, HasCharge run work db → HasCharge run work db') ∧
    PaidMonotonic db db'

private theorem stepPost_refl {db : ShopDb} (hInv : ShopInv db) : StepPost db db :=
  ⟨hInv, fun _ _ h => h, paidMonotonic_refl db⟩

private theorem stepPost_trans {a b c : ShopDb}
    (hab : StepPost a b) (hbc : StepPost b c) : StepPost a c :=
  ⟨hbc.1, fun r w h => hbc.2.1 r w (hab.2.1 r w h), paidMonotonic_trans hab.2.2 hbc.2.2⟩

private theorem replace_orders_wp {db : ShopDb} {o : Order} {m : Moment}
    {P : Unit → ShopDb → Prop}
    (hP : ∀ m',
      (∀ id o', m'.get id = some o' → ∃ o₀, db.orders.get id = some o₀) →
      P () { db with orders := m' }) :
    (ShopDb.ordersRef.replace_ (E := ShopError) o).wp P m db := by
  rw [TableRef.wp_replace_, ShopDb.ordersRef_getMap, ShopDb.ordersRef_setMap]
  have hclash : ShopDb.ordersRef.clashes db.orders o = false :=
    TableRef.clashes_eq_false_of_no_unique (t := ShopDb.ordersRef) (by decide) _ _
  have hkey : ShopDb.ordersRef.codec.keyOf o = o.id := rfl
  rw [hclash, hkey]
  simp only [Bool.false_eq_true, ↓reduceIte]
  apply hP
  intro id o' hget
  rw [TableMap.get_update_snd] at hget
  by_cases hkeq : id = o.id
  · subst hkeq
    simp only [beq_self_eq_true, ↓reduceIte, Option.map_eq_some_iff] at hget
    obtain ⟨ox, hcur, _⟩ := hget
    exact ⟨ox, hcur⟩
  · simp only [beq_eq_false_iff_ne.mpr hkeq, Bool.false_eq_true, ↓reduceIte] at hget
    exact ⟨o', hget⟩

private theorem replace_orders_stepPost {db : ShopDb} {k : Int64} {o o' : Order} {m : Moment}
    (hInv : ShopInv db) (hget : db.orders.get k = some o) (hid : o'.id = k)
    (hpaid : o.status = .paid → o'.status = .paid ∧ o'.amount = o.amount) :
    (ShopDb.ordersRef.replace_ (E := ShopError) o').wp (fun _ db' => StepPost db db') m db := by
  obtain ⟨hK, hC, hO⟩ := hInv
  rw [TableRef.wp_replace_, ShopDb.ordersRef_getMap, ShopDb.ordersRef_setMap]
  have hclash : ShopDb.ordersRef.clashes db.orders o' = false :=
    TableRef.clashes_eq_false_of_no_unique (t := ShopDb.ordersRef) (by decide) _ _
  have hkey : ShopDb.ordersRef.codec.keyOf o' = o'.id := rfl
  rw [hclash, hkey]
  simp only [Bool.false_eq_true, ↓reduceIte]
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

private theorem update_charges_preserves {db : ShopDb} {id : Int64} {r' : JobRow}
    (hkey : r'.id = id)
    (hcur : ∃ r, db.charges.get id = some r)
    (hRow : ∀ j, charges.decodeJobRow r' = some j → Keyed j ∧ j.id = id ∧ j.work.order = id)
    (hCh : ∀ r₀ j₀, db.charges.get id = some r₀ → charges.decodeJobRow r₀ = some j₀ →
      ∃ j', charges.decodeJobRow r' = some j' ∧ j'.id = j₀.id ∧ j'.work = j₀.work ∧
        (j₀.every_ms = 0 → j'.runs = j₀.runs))
    (hInv : ShopInv db) :
    StepPost db (ShopDb.chargesRef.setMap db (db.charges.update id (fun _ => r')).2) := by
  obtain ⟨hK, hC, hO⟩ := hInv
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro k r hget
    simp only [ShopDb.chargesRef_setMap] at hget
    rw [TableMap.get_update_snd] at hget
    by_cases hkeq : k = id
    · subst hkeq
      obtain ⟨r₀, hr₀⟩ := hcur
      simp only [beq_self_eq_true, ↓reduceIte, hr₀, Option.map_some, Option.some.injEq] at hget
      subst hget
      exact ⟨hkey, hRow⟩
    · simp only [beq_eq_false_iff_ne.mpr hkeq, Bool.false_eq_true, ↓reduceIte] at hget
      exact hK k r hget
  · intro k o hget
    simp only [ShopDb.chargesRef_setMap] at hget
    obtain ⟨r₀, j₀, hcg, hdec, hid, hord⟩ := hC k o hget
    by_cases hkeq : k = id
    · subst hkeq
      obtain ⟨j', hdec', hid', hwork', -⟩ := hCh r₀ j₀ hcg hdec
      refine ⟨r', j', ?_, hdec', hid'.trans hid, by rw [hwork', hord]⟩
      simp only [ShopDb.chargesRef_setMap]; rw [TableMap.get_update_snd]; simp [hcg]
    · refine ⟨r₀, j₀, ?_, hdec, hid, hord⟩
      simp only [ShopDb.chargesRef_setMap]; rw [TableMap.get_update_snd]
      simp [beq_eq_false_iff_ne.mpr hkeq, hcg]
  · intro k o hget
    simp only [ShopDb.chargesRef_setMap] at hget
    exact hO k o hget
  · intro run work ⟨r₀, j₀, hcg, hdec, hid, hwork, hruns⟩
    by_cases hkeq : run.job = id
    · subst hkeq
      have hev : j₀.every_ms = 0 := ((hK run.job r₀ hcg).2 j₀ hdec).1.2
      obtain ⟨j', hdec', hid', hwork', hruns'⟩ := hCh r₀ j₀ hcg hdec
      refine ⟨r', j', ?_, hdec', hid'.trans hid, hwork'.trans hwork, (hruns' hev).trans hruns⟩
      simp only [ShopDb.chargesRef_setMap]; rw [TableMap.get_update_snd]; simp [hcg]
    · refine ⟨r₀, j₀, ?_, hdec, hid, hwork, hruns⟩
      simp only [ShopDb.chargesRef_setMap]; rw [TableMap.get_update_snd]
      simp [beq_eq_false_iff_ne.mpr hkeq, hcg]
  · intro k o hget hp
    refine ⟨o, ?_, hp, rfl⟩
    simp only [ShopDb.chargesRef_setMap]
    exact hget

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

/-- Whatever ending `onChargeFinished` is told of, it keeps what held after the write. -/
private theorem told_preserves (config : Config) (out : Option (Job Charge))
    (r : JobRow) (m : Moment) (db db₁ : ShopDb) (hpost₁ : StepPost db db₁)
    (hout : ∀ j, out = some j → HasCharge j.run j.work db₁) :
    charges.ToldWp (onChargeFinished config) r
      (fun db' => StepPost db db' ∧
        (∀ j, out = some j → HasCharge j.run j.work db')) m db₁ :=
  Queue.ToldWp.of_wp charges ⟨hpost₁, hout⟩ fun e =>
    DbM.wp_mono (onChargeFinished_preserves_all config e m db₁ hpost₁.1)
      fun _ _ hpost₂ =>
        ⟨stepPost_trans hpost₁ hpost₂, fun j h => hpost₂.2.1 _ _ (hout j h)⟩

private theorem claimM_preserves_all (config : Config) (id now_ms : Int64) (m : Moment) (db : ShopDb)
    (hInv : ShopInv db) :
    (charges.claimM (E := ShopError) config.jobs (onChargeFinished config) id now_ms).wp
      (fun out db' => StepPost db db' ∧
        (∀ j, out = some j → HasCharge j.run j.work db')) m db := by
  refine charges.wp_claimM config.jobs (onChargeFinished config) id now_ms _ m db
    ⟨stepPost_refl hInv, fun _ h => by cases h⟩ ?_ ?_
  · intro raw j hget hdec _ noteVal
    simp only [charges_ref, ShopDb.chargesRef_getMap] at hget ⊢
    intro _ _
    obtain ⟨⟨hjk, hjevery⟩, hjid, hjord⟩ := (hInv.1 id raw hget).2 j hdec
    obtain ⟨hcid, hckey, hcwork, hcev, hcruns⟩ := Queue.claimed_fields config.jobs now_ms j
    let j' := { config.jobs.claimed now_ms j with note := noteVal }
    let r' := charges.encodeJobRow j'
    have hrid : r'.id = id := by simp [r', Queue.encodeJobRow, j', hcid, hjid]
    have hhas0 : HasCharge j.run j.work db :=
      ⟨raw, j, by simp [Job.run, hjid, hget], hdec, rfl, rfl, rfl⟩
    have hrun_eq : j'.run = j.run := by simp [Job.run, j', hcid, hcruns]
    have hwork_eq : j'.work = j.work := by simp [j', hcwork]
    have hpost₁ := update_charges_preserves (db := db) (id := id) (r' := r') hrid ⟨raw, hget⟩
      (fun j₂ hj₂ => by
        rw [charges.decodeJobRow_encodeJobRow, Option.some.injEq] at hj₂; subst hj₂
        exact ⟨⟨by simp [j', hckey, hcwork, hjk], by simp [j', hcev, hjevery]⟩,
          by simp [j', hcid, hjid], by simp [j', hcwork, hjord]⟩)
      (fun r₀ j₀ hr₀ hj₀ => by
        rw [hget, Option.some.injEq] at hr₀; subst hr₀
        rw [hdec, Option.some.injEq] at hj₀; subst hj₀
        exact ⟨j', charges.decodeJobRow_encodeJobRow j',
          by simp [j', hcid], by simp [j', hcwork], fun _ => by simp [j', hcruns]⟩)
      hInv
    have hrid' : r'.id = id := hrid
    simp only [r', j'] at hrid'
    rw [hrid']
    refine told_preserves config _ _ m db _ hpost₁ ?_
    intro jOut hjOut
    split at hjOut
    · cases hjOut
      exact Eq.subst (motive := fun w => HasCharge j'.run w _) hwork_eq.symm
        (Eq.subst (motive := fun rn => HasCharge rn j.work _) hrun_eq.symm (hpost₁.2.1 j.run j.work hhas0))
    · cases hjOut
  · intro raw hget hdec hpend noteVal _
    simp only [charges_ref, ShopDb.chargesRef_getMap] at hget ⊢
    intro _ _
    have hraw_id : raw.id = id := (hInv.1 id raw hget).1
    let dl : JobRow := { raw with status := Jobs.Status.failed.code, lease := raw.lease + 1, note := noteVal }
    have hdl_none : charges.decodeJobRow dl = none :=
      charges.decodeJobRow_poison_deadLetter raw Jobs.Status.failed.code (raw.lease + 1) noteVal hpend.1 hdec
    have hpost₁ := update_charges_preserves (db := db) (id := id) (r' := dl) hraw_id ⟨raw, hget⟩
      (fun j₂ hj₂ => by rw [hdl_none] at hj₂; cases hj₂)
      (fun r₀ j₀ hr₀ hj₀ => by
        rw [hget, Option.some.injEq] at hr₀; subst hr₀
        rw [hdec] at hj₀; cases hj₀)
      hInv
    have hdl_id : dl.id = id := hraw_id
    rw [hdl_id]
    exact told_preserves config none _ m db _ hpost₁ (fun _ h => by cases h)

private theorem finishWithM_preserves_all (config : Config) (id lease now_ms : Int64) (v : Verdict)
    (m : Moment) (db : ShopDb) (hInv : ShopInv db) :
    (charges.finishWithM (E := ShopError) config.jobs (onChargeFinished config)
      id lease now_ms v).wp (fun _ db' => StepPost db db') m db := by
  have hstep : ∀ (raw : JobRow) (j : Job Charge) (noteVal : String),
      db.charges.get id = some raw → charges.decodeJobRow raw = some j →
      let j' := { config.jobs.finished now_ms j v with note := noteVal }
      let rf := charges.encodeJobRow j'
      let db₁ := ShopDb.chargesRef.setMap db (db.charges.update rf.id (fun _ => rf)).2
      StepPost db db₁ := by
    intro raw j noteVal hget hdec
    obtain ⟨⟨hjk, hjevery⟩, hjid, hjord⟩ := (hInv.1 id raw hget).2 j hdec
    obtain ⟨hfid, hfkey, hfwork, hfev, hfruns⟩ := Queue.finished_fields config.jobs now_ms j v
    let j' := { config.jobs.finished now_ms j v with note := noteVal }
    let rf := charges.encodeJobRow j'
    have hrid : rf.id = id := by simp [rf, Queue.encodeJobRow, j', hfid, hjid]
    have hpost₁ := update_charges_preserves (db := db) (id := id) (r' := rf) hrid ⟨raw, hget⟩
      (fun j₂ hj₂ => by
        rw [charges.decodeJobRow_encodeJobRow, Option.some.injEq] at hj₂; subst hj₂
        exact ⟨⟨by simp [j', hfkey, hfwork, hjk], by simp [j', hfev, hjevery]⟩,
          by simp [j', hfid, hjid], by simp [j', hfwork, hjord]⟩)
      (fun r₀ j₀ hr₀ hj₀ => by
        rw [hget, Option.some.injEq] at hr₀; subst hr₀
        rw [hdec, Option.some.injEq] at hj₀; subst hj₀
        exact ⟨j', charges.decodeJobRow_encodeJobRow j',
          by simp [j', hfid], by simp [j', hfwork], fun hev => by simp [j', hfruns hev]⟩)
      hInv
    simpa [j', rf, hrid] using hpost₁
  refine charges.wp_finishWithM config.jobs (onChargeFinished config) id lease now_ms v _ m db
    (stepPost_refl hInv) ?_
  · intro raw j hget hdec _ noteVal _ _
    simp only [charges_ref, ShopDb.chargesRef_getMap] at hget ⊢
    intro _
    have hpost₁ := hstep raw j noteVal hget hdec
    exact Queue.ToldWp.of_wp charges (post := fun db' => StepPost db db') hpost₁ fun e =>
      DbM.wp_mono (onChargeFinished_preserves_all config e m _ hpost₁.1)
        fun _ _ hpost₂ => stepPost_trans hpost₁ hpost₂

private theorem addOrder_preserves_all (now_ms order amount : Int64) (m : Moment) (db : ShopDb)
    (hInv : ShopInv db) :
    (addOrder now_ms order amount).wp (fun _ db' => StepPost db db') m db := by
  obtain ⟨hK, hC, hO⟩ := hInv
  unfold addOrder
  rw [DbM.bind_eq, DbM.wp_bind, TableRef.wp_get, ShopDb.ordersRef_getMap]
  cases hget : db.orders.get order with
  | some _ => dsimp only; db_wp; exact stepPost_refl ⟨hK, hC, hO⟩
  | none =>
    dsimp only
    rw [DbM.bind_eq, DbM.wp_bind, TableRef.wp_insert, ShopDb.ordersRef_getMap, ShopDb.ordersRef_setMap]
    have hnotcon : db.orders.contains order = false := by simp [TableMap.contains, hget]
    have hclash : ShopDb.ordersRef.clashes db.orders { id := order, amount, status := .placed, stripeChargeId := none } = false :=
      TableRef.clashes_eq_false_of_no_unique (t := ShopDb.ordersRef) (by decide) _ _
    have hkey : ShopDb.ordersRef.codec.keyOf { id := order, amount, status := .placed, stripeChargeId := none } = order := rfl
    rw [hclash, hkey]
    simp only [Bool.false_eq_true, ↓reduceIte, TableMap.insert, hnotcon]
    rw [DbM.bind_eq, DbM.wp_bind]
    refine charges.wp_enqueueWithIdM _ _ _ m _ ?_ (fun _ _ => by simp [DbM.wp_abort])
    intro jNew rNew
    simp only [charges_ref, ShopDb.chargesRef_getMap, ShopDb.chargesRef_setMap]
    intro _ hcon
    simp only [TableMap.insert, hcon, Bool.false_eq_true, ↓reduceIte, DbM.pure_eq, DbM.wp_pure]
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
        refine ⟨rNew, jNew, ?_, charges.decodeJobRow_encodeJobRow jNew, rfl, rfl⟩
        rw [TableMap.get_upsert]; simp [rNew, jNew]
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
  refine placed.wp_onceM key (placeHash order amount) _ (ShopError.keyPayloadMismatch key) _ m db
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

/-- A round's claims keep the shop's invariant, every charge, and paid-order monotonicity. -/
private theorem claimEachM_preserves_all (config : Config) (now_ms : Int64) :
    ∀ (ids : List Int64) (m : Moment) (db : ShopDb), ShopInv db →
      (Lease.claimEachM (E := ShopError) charges config.jobs (onChargeFinished config) now_ms ids).wp
        (fun _ db' => StepPost db db') m db
  | [], m, db, hInv => by
    unfold Lease.claimEachM
    rw [DbM.pure_eq, DbM.wp_pure]
    exact stepPost_refl hInv
  | id :: ids, m, db, hInv => by
    unfold Lease.claimEachM
    rw [DbM.bind_eq, DbM.wp_bind]
    refine DbM.wp_mono (claimM_preserves_all config id now_ms m db hInv) ?_
    intro _ db₁ ⟨hpost₁, _⟩
    rw [DbM.bind_eq, DbM.wp_bind]
    refine DbM.wp_mono (claimEachM_preserves_all config now_ms ids m db₁ hpost₁.1) ?_
    intro _ db₂ hpost₂
    rw [DbM.pure_eq, DbM.wp_pure]
    exact stepPost_trans hpost₁ hpost₂

theorem scheduleJob_same (key work : String) (every_ms : Int64) (m : Moment) (db : ShopDb) :
    (scheduleJob key work every_ms).wp
      (fun _ db' => db'.orders = db.orders ∧ db'.charges = db.charges) m db := by
  unfold scheduleJob
  split
  · simp [DbM.wp_abort]
  · rw [DbM.bind_eq, DbM.wp_bind, DbM.wp_freshId]
    intro id
    rw [DbM.bind_eq, DbM.wp_bind, DbM.wp_nowMs, DbM.bind_eq, DbM.wp_bind]
    refine schedules.wp_enqueueWithIdM _ _ _ m db ?_ ?_
    · intro _ _
      simp [schedules_ref, ShopDb.schedulesRef_setMap, DbM.pure_eq, DbM.wp_pure]
    · intro _ _
      simp [DbM.pure_eq, DbM.wp_pure]

private theorem same_stepPost {db db' : ShopDb}
    (ho : db'.orders = db.orders) (hc : db'.charges = db.charges)
    (hInv : ShopInv db) : StepPost db db' := by
  obtain ⟨hK, hC, hO⟩ := hInv
  refine ⟨⟨fun id r hg => hK id r (hc ▸ hg), fun id o hg => ?_, fun id o hg => hO id o (ho ▸ hg)⟩,
    fun run work ⟨r, j, hcg, hrest⟩ => ⟨r, j, hc.symm ▸ hcg, hrest⟩,
    fun id o hg hp => ⟨o, ho.symm ▸ hg, hp, rfl⟩⟩
  obtain ⟨r, j, hcg, hrest⟩ := hC id o (ho ▸ hg)
  exact ⟨r, j, hc.symm ▸ hcg, hrest⟩

/-- **Every router or CLI command of the shop keeps its invariant, every charge, and paid orders.** -/
private theorem cmdHandler_preserves_all {R : Type} (cmd : ShopCmd R) (m : Moment)
    (db : ShopDb) (hInv : ShopInv db) :
    (cmdHandler.run cmd).wp (fun _ db' => StepPost db db') m db := by
  cases cmd with
  | place key order amount => exact placeOrder_preserves_all key order amount m db hInv
  | webhook w => exact webhookTxn_preserves_all w m db hInv
  | schedule key work every_ms =>
    exact DbM.wp_mono (scheduleJob_same key work every_ms m db) fun _ _ ⟨ho, hc⟩ =>
      same_stepPost ho hc hInv

/-- **Every worker command (`Lease.Cmd Charge Stripe.Answer`) keeps the shop's invariant, every
charge, and paid orders.** -/
private theorem workerHandler_preserves_all (config : Config) {R : Type}
    (cmd : Lease.Cmd Charge Stripe.Answer R) (m : Moment)
    (db : ShopDb) (hInv : ShopInv db) :
    ((Lease.cmdHandler charges config.jobs (onChargeFinished config) onChargeAnswered).run cmd).wp
      (fun _ db' => StepPost db db') m db := by
  cases cmd with
  | claim limit =>
    show (Lease.claimDueM charges config.jobs (onChargeFinished config) limit).wp _ m db
    unfold Lease.claimDueM
    rw [DbM.bind_eq, DbM.wp_bind]
    simp only [DbM.nowMs, DbM.wp_moment, DbM.wp_pure]
    rw [DbM.bind_eq, DbM.wp_bind]
    unfold Queue.listDueM
    db_wp
    exact claimEachM_preserves_all config _ _ m db hInv
  | finish job verdict answer =>
    show (Lease.finishM charges config.jobs (onChargeFinished config) job verdict answer
      onChargeAnswered).wp _ m db
    unfold Lease.finishM
    rw [DbM.bind_eq, DbM.wp_bind]
    simp only [DbM.nowMs, DbM.wp_moment, DbM.wp_pure]
    rw [DbM.bind_eq, DbM.wp_bind]
    refine DbM.wp_mono (finishWithM_preserves_all config job.id job.lease _ verdict m db hInv)
      fun counted db₁ hpost₁ => ?_
    cases counted <;> cases answer
    · dsimp only; rw [DbM.pure_eq, DbM.wp_pure]; exact hpost₁
    · dsimp only; rw [DbM.pure_eq, DbM.wp_pure]; exact hpost₁
    · dsimp only; rw [DbM.pure_eq, DbM.wp_pure]; exact hpost₁
    · rename_i ans
      dsimp only
      rw [DbM.bind_eq, DbM.wp_bind]
      refine DbM.wp_mono (onChargeAnswered_preserves_all job ans verdict m db₁ hpost₁.1)
        fun _ _ hpost₂ => ?_
      rw [DbM.pure_eq, DbM.wp_pure]
      exact stepPost_trans hpost₁ hpost₂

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

private theorem scheduleClaimM_same (config : Config) (id now_ms : Int64) (m : Moment) (db : ShopDb) :
    (schedules.claimM (E := ShopError) config.jobs (fun _ => Pure.pure ()) id now_ms).wp
      (fun _ db' => db'.orders = db.orders ∧ db'.charges = db.charges) m db := by
  refine schedules.wp_claimM config.jobs (fun _ => Pure.pure ()) id now_ms _ m db ⟨rfl, rfl⟩ ?_ ?_
  · intro _ _ _ _ _ _ _ _ _ _
    exact Queue.ToldWp.of_wp schedules (post := fun db' => db'.orders = db.orders ∧ db'.charges = db.charges)
      ⟨rfl, rfl⟩ fun _ => by rw [DbM.pure_eq, DbM.wp_pure]; exact ⟨rfl, rfl⟩
  · intro _ _ _ _ _ _ _ _
    exact Queue.ToldWp.of_wp schedules (post := fun db' => db'.orders = db.orders ∧ db'.charges = db.charges)
      ⟨rfl, rfl⟩ fun _ => by rw [DbM.pure_eq, DbM.wp_pure]; exact ⟨rfl, rfl⟩

private theorem scheduleClaimEachM_same (config : Config) (now_ms : Int64) :
    ∀ (ids : List Int64) (m : Moment) (db : ShopDb),
      (Lease.claimEachM (E := ShopError) schedules config.jobs (fun _ => Pure.pure ()) now_ms ids).wp
        (fun _ db' => db'.orders = db.orders ∧ db'.charges = db.charges) m db
  | [], _, _ => by unfold Lease.claimEachM; rw [DbM.pure_eq, DbM.wp_pure]; exact ⟨rfl, rfl⟩
  | id :: ids, m, db => by
    unfold Lease.claimEachM
    rw [DbM.bind_eq, DbM.wp_bind]
    refine DbM.wp_mono (scheduleClaimM_same config id now_ms m db) fun _ db₁ ⟨ho₁, hc₁⟩ => ?_
    rw [DbM.bind_eq, DbM.wp_bind]
    refine DbM.wp_mono (scheduleClaimEachM_same config now_ms ids m db₁) fun _ db₂ ⟨ho₂, hc₂⟩ => ?_
    rw [DbM.pure_eq, DbM.wp_pure]
    exact ⟨ho₂.trans ho₁, hc₂.trans hc₁⟩

private theorem scheduleFinishWithM_same (config : Config) (id lease now_ms : Int64) (v : Verdict)
    (m : Moment) (db : ShopDb) :
    (schedules.finishWithM (E := ShopError) config.jobs (fun _ => Pure.pure ()) id lease now_ms v).wp
      (fun _ db' => db'.orders = db.orders ∧ db'.charges = db.charges) m db := by
  refine schedules.wp_finishWithM config.jobs (fun _ => Pure.pure ()) id lease now_ms v _ m db ⟨rfl, rfl⟩ ?_
  intro _ _ _ _ _ _ _ _ _
  refine Queue.ToldWp.of_wp schedules ⟨rfl, rfl⟩ fun _ => ?_
  rw [DbM.pure_eq, DbM.wp_pure]; exact ⟨rfl, rfl⟩

private theorem scheduleWorker_same (config : Config) {R : Type}
    (cmd : Lease.Cmd String Unit R) (m : Moment) (db : ShopDb) :
    ((Lease.cmdHandler (E := ShopError) (A := Unit) schedules config.jobs (fun _ => Pure.pure ())).run cmd).wp
      (fun _ db' => db'.orders = db.orders ∧ db'.charges = db.charges) m db := by
  cases cmd with
  | claim limit =>
    show (Lease.claimDueM schedules config.jobs (fun _ => Pure.pure ()) limit).wp _ m db
    unfold Lease.claimDueM
    rw [DbM.bind_eq, DbM.wp_bind]
    simp only [DbM.nowMs, DbM.wp_moment, DbM.wp_pure]
    rw [DbM.bind_eq, DbM.wp_bind]
    unfold Queue.listDueM
    db_wp
    exact scheduleClaimEachM_same config _ _ m db
  | finish job verdict answer =>
    show (Lease.finishM (A := Unit) schedules config.jobs (fun _ => Pure.pure ()) job verdict answer).wp _ m db
    unfold Lease.finishM
    rw [DbM.bind_eq, DbM.wp_bind]
    simp only [DbM.nowMs, DbM.wp_moment, DbM.wp_pure]
    rw [DbM.bind_eq, DbM.wp_bind]
    refine DbM.wp_mono (scheduleFinishWithM_same config job.id job.lease _ verdict m db)
      fun counted db₁ ⟨ho₁, hc₁⟩ => ?_
    cases counted <;> cases answer <;>
      simp [DbM.bind_eq, DbM.wp_bind, DbM.pure_eq, DbM.wp_pure, ho₁, hc₁]

/-- Every recurring schedule worker command preserves `ShopInv`. -/
theorem scheduleWorker_preserves (config : Config) :
    DbM.CmdPreserves
      (Lease.cmdHandler (E := ShopError) (A := Unit) schedules config.jobs (fun _ => Pure.pure ())).run
      ShopInv :=
  fun cmd m db hInv =>
    DbM.wp_mono (scheduleWorker_same config cmd m db) fun _ _ ⟨ho, hc⟩ =>
      (same_stepPost ho hc hInv).1

/-- Every recurring schedule worker command preserves `PaidMonotonic` from `ShopInv`. -/
theorem scheduleWorker_stepPreserves_paid (config : Config) :
    DbM.CmdStepPreserves
      (Lease.cmdHandler (E := ShopError) (A := Unit) schedules config.jobs (fun _ => Pure.pure ())).run
      ShopInv PaidMonotonic :=
  fun cmd m db hInv =>
    DbM.wp_mono (scheduleWorker_same config cmd m db) fun _ _ ⟨ho, hc⟩ =>
      (same_stepPost ho hc hInv).2.2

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

theorem idWell_of_allKeyed {db : ShopDb} (hK : AllKeyed db) : Queue.IdWell charges db :=
  fun id raw h => (hK id raw (by simpa [charges_ref, ShopDb.chargesRef_getMap] using h)).1

/-- Under `AllKeyed` a charge runs once, so the table has it under a run exactly when it has it
at that run. -/
theorem hasM_iff {db : ShopDb} (hK : AllKeyed db) (run : Jobs.Run) (work : Charge) :
    charges.HasM db run work ↔ HasCharge run work db := by
  simp only [Queue.HasM, HasCharge, charges_ref, ShopDb.chargesRef_getMap]
  constructor
  · rintro ⟨raw, j, hget, hdec, hid, hwork, -, honce⟩
    have hev := ((hK _ raw hget).2 j hdec).1.2
    exact ⟨raw, j, hget, hdec, hid, hwork, honce (by rw [hev]; decide)⟩
  · rintro ⟨raw, j, hget, hdec, hid, hwork, hruns⟩
    exact ⟨raw, j, hget, hdec, hid, hwork, by rw [hruns]; exact Int64.le_refl _, fun _ => hruns⟩

/-- A router command of the shop is `Lease.Safe`: it keeps `ShopInv` and every job of the charges
table. -/
theorem cmdHandler_safe {R : Type} (cmd : ShopCmd R) :
    Lease.Safe ShopInv charges (cmdHandler.run cmd) := by
  intro m ids i db a db' i' hInv _ hrun
  obtain ⟨hInv', hH, _⟩ := DbM.wp_sound _ _ m db (cmdHandler_preserves_all cmd m db hInv)
    ids i a db' i' hrun
  exact ⟨hInv', idWell_of_allKeyed hInv'.1, fun run w h =>
    (hasM_iff hInv'.1 run w).mpr (hH run w ((hasM_iff hInv.1 run w).mp h))⟩

theorem onChargeFinished_charges (config : Config) (e : Ending Charge)
    (m : Moment) (db : ShopDb) :
    (onChargeFinished config e).wp (fun _ db' => db'.charges = db.charges) m db := by
  cases e with
  | failed _ | cancelled _ | unreadable _ =>
    unfold onChargeFinished
    rw [DbM.pure_eq, DbM.wp_pure]
  | done j =>
    unfold onChargeFinished
    dsimp only
    rw [DbM.bind_eq, DbM.wp_bind, TableRef.wp_get, ShopDb.ordersRef_getMap]
    cases hget : db.orders.get j.work.order with
    | none =>
      dsimp only
      rw [DbM.pure_eq, DbM.wp_pure]
    | some o =>
      dsimp only
      split
      · exact replace_orders_wp fun _ _ => rfl
      · rw [DbM.pure_eq, DbM.wp_pure]

/-- Recording a charge finished leaves the charges table as it was. -/
theorem onChargeFinished_keeps (config : Config) (e : Ending Charge) :
    charges.KeepsM (onChargeFinished config e) := by
  intro m ids i db a db' i' hwell hrun
  have hsame : db'.charges = db.charges :=
    DbM.wp_sound _ _ m db (onChargeFinished_charges config e m db) ids i a db' i' hrun
  simp only [Queue.IdWell, Queue.HasM, charges_ref, ShopDb.chargesRef_getMap, hsame] at hwell ⊢
  exact ⟨hwell, fun _ _ h => h⟩

theorem onChargeAnswered_charges (j : Job Charge) (a : Stripe.Answer) (v : Verdict)
    (m : Moment) (db : ShopDb) :
    (onChargeAnswered j a v).wp (fun _ db' => db'.charges = db.charges) m db := by
  cases a with
  | refused _ _ | rejected _ _ | uncertain _ _ =>
    unfold onChargeAnswered
    rw [DbM.pure_eq, DbM.wp_pure]
  | made intent _ =>
    unfold onChargeAnswered
    dsimp only
    rw [DbM.bind_eq, DbM.wp_bind, TableRef.wp_get, ShopDb.ordersRef_getMap]
    cases hget : db.orders.get j.work.order with
    | none =>
      dsimp only
      rw [DbM.pure_eq, DbM.wp_pure]
    | some o =>
      dsimp only
      exact replace_orders_wp fun _ _ => rfl

/-- Recording Stripe's answer on the order leaves the charges table as it was. -/
theorem onChargeAnswered_keeps (j : Job Charge) (a : Stripe.Answer) (v : Verdict) :
    charges.KeepsM (onChargeAnswered j a v) := by
  intro m ids i db res db' i' hwell hrun
  have hsame : db'.charges = db.charges :=
    DbM.wp_sound _ _ m db (onChargeAnswered_charges j a v m db) ids i res db' i' hrun
  simp only [Queue.IdWell, Queue.HasM, charges_ref, ShopDb.chargesRef_getMap, hsame] at hwell ⊢
  exact ⟨hwell, fun _ _ h => h⟩

end Shop
