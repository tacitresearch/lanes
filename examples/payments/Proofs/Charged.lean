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

/-- Combined database invariant: every charge row is keyed by its own order id and runs once, and
every placed order has its corresponding charge row. -/
def ShopInv (db : ShopDb) : Prop := AllKeyed db ∧ Charged db

/-- A charge job for `(run, work)` is present in `db.charges` and decodes cleanly. -/
def HasCharge (run : Jobs.Run) (work : Charge) (db : ShopDb) : Prop :=
  ∃ r j, db.charges.get run.job = some r ∧ charges.decodeJobRow r = some j ∧
    j.id = run.job ∧ j.work = work ∧ j.runs = run.number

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

private theorem update_charges_preserves {db : ShopDb} {id : Int64} {r' : JobRow}
    (hkey : r'.id = id)
    (hcur : ∃ r, db.charges.get id = some r)
    (hRow : ∀ j, charges.decodeJobRow r' = some j → Keyed j ∧ j.id = id ∧ j.work.order = id)
    (hCh : ∀ r₀ j₀, db.charges.get id = some r₀ → charges.decodeJobRow r₀ = some j₀ →
      ∃ j', charges.decodeJobRow r' = some j' ∧ j'.id = j₀.id ∧ j'.work = j₀.work ∧
        (j₀.every_ms = 0 → j'.runs = j₀.runs)) :
    let db' := ShopDb.chargesRef.setMap db (db.charges.update id (fun _ => r')).2
    (AllKeyed db → AllKeyed db') ∧
    (Charged db → Charged db') ∧
    (∀ run work, AllKeyed db → HasCharge run work db → HasCharge run work db') := by
  refine ⟨?_, ?_, ?_⟩
  · intro hK k r hget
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
  · intro hC k o hget
    obtain ⟨r₀, j₀, hcg, hdec, hid, hord⟩ := hC k o hget
    by_cases hkeq : k = id
    · subst hkeq
      obtain ⟨j', hdec', hid', hwork', -⟩ := hCh r₀ j₀ hcg hdec
      refine ⟨r', j', ?_, hdec', hid'.trans hid, by rw [hwork', hord]⟩
      simp only [ShopDb.chargesRef_setMap]; rw [TableMap.get_update_snd]; simp [hcg]
    · refine ⟨r₀, j₀, ?_, hdec, hid, hord⟩
      simp only [ShopDb.chargesRef_setMap]; rw [TableMap.get_update_snd]
      simp [beq_eq_false_iff_ne.mpr hkeq, hcg]
  · intro run work hK ⟨r₀, j₀, hcg, hdec, hid, hwork, hruns⟩
    by_cases hkeq : run.job = id
    · subst hkeq
      have hev : j₀.every_ms = 0 := ((hK run.job r₀ hcg).2 j₀ hdec).1.2
      obtain ⟨j', hdec', hid', hwork', hruns'⟩ := hCh r₀ j₀ hcg hdec
      refine ⟨r', j', ?_, hdec', hid'.trans hid, hwork'.trans hwork, (hruns' hev).trans hruns⟩
      simp only [ShopDb.chargesRef_setMap]; rw [TableMap.get_update_snd]; simp [hcg]
    · refine ⟨r₀, j₀, ?_, hdec, hid, hwork, hruns⟩
      simp only [ShopDb.chargesRef_setMap]; rw [TableMap.get_update_snd]
      simp [beq_eq_false_iff_ne.mpr hkeq, hcg]

private theorem onChargeFinished_preserves_all (config : Config) (e : Ending Charge)
    (m : Moment) (db : ShopDb) (hK : AllKeyed db) (hC : Charged db) :
    (onChargeFinished config e).wp
      (fun _ db' => AllKeyed db' ∧ Charged db' ∧
        (∀ run work, HasCharge run work db → HasCharge run work db')) m db := by
  cases e with
  | failed _ | cancelled _ | unreadable _ =>
    unfold onChargeFinished
    db_wp
    exact ⟨hK, hC, fun _ _ h => h⟩
  | done j =>
    unfold onChargeFinished
    dsimp only
    rw [DbM.bind_eq, DbM.wp_bind, TableRef.wp_get, ShopDb.ordersRef_getMap]
    cases hget : db.orders.get j.work.order with
    | none =>
      dsimp only; db_wp; exact ⟨hK, hC, fun _ _ h => h⟩
    | some o =>
      dsimp only
      split
      · refine replace_orders_wp fun m' hsub => ?_
        exact ⟨hK, fun id o' hg => let ⟨o₀, ho₀⟩ := hsub id o' hg; hC id o₀ ho₀, fun _ _ h => h⟩
      · db_wp; exact ⟨hK, hC, fun _ _ h => h⟩

private theorem onChargeAnswered_preserves_all (j : Job Charge) (a : Stripe.Answer) (v : Verdict)
    (m : Moment) (db : ShopDb) (hK : AllKeyed db) (hC : Charged db) :
    (onChargeAnswered j a v).wp
      (fun _ db' => AllKeyed db' ∧ Charged db' ∧
        (∀ run work, HasCharge run work db → HasCharge run work db')) m db := by
  cases a with
  | refused _ _ | rejected _ _ | uncertain _ _ =>
    unfold onChargeAnswered
    db_wp
    exact ⟨hK, hC, fun _ _ h => h⟩
  | made intent _ =>
    unfold onChargeAnswered
    dsimp only
    rw [DbM.bind_eq, DbM.wp_bind, TableRef.wp_get, ShopDb.ordersRef_getMap]
    cases hget : db.orders.get j.work.order with
    | none =>
      dsimp only; db_wp; exact ⟨hK, hC, fun _ _ h => h⟩
    | some o =>
      dsimp only
      refine replace_orders_wp fun m' hsub => ?_
      exact ⟨hK, fun id o' hg => let ⟨o₀, ho₀⟩ := hsub id o' hg; hC id o₀ ho₀, fun _ _ h => h⟩

/-- Whatever ending `onChargeFinished` is told of, it keeps what held after the write. -/
private theorem told_preserves (config : Config) (out : Option (Job Charge))
    (r : JobRow) (m : Moment) (db db₁ : ShopDb) (hK₁ : AllKeyed db₁) (hC₁ : Charged db₁)
    (hH₁ : ∀ run work, HasCharge run work db → HasCharge run work db₁)
    (hout : ∀ j, out = some j → HasCharge j.run j.work db₁) :
    charges.ToldWp (onChargeFinished config) r
      (fun db' => AllKeyed db' ∧ Charged db' ∧
        (∀ run work, HasCharge run work db → HasCharge run work db') ∧
        (∀ j, out = some j → HasCharge j.run j.work db')) m db₁ :=
  Queue.ToldWp.of_wp charges ⟨hK₁, hC₁, hH₁, hout⟩ fun e =>
    DbM.wp_mono (onChargeFinished_preserves_all config e m db₁ hK₁ hC₁)
      fun _ _ ⟨hK₂, hC₂, hH₂⟩ =>
        ⟨hK₂, hC₂, fun r w h => hH₂ r w (hH₁ r w h), fun j h => hH₂ _ _ (hout j h)⟩

theorem claimM_preserves_all (config : Config) (id now_ms : Int64) (m : Moment) (db : ShopDb)
    (hK : AllKeyed db) (hC : Charged db) :
    (charges.claimM (E := ShopError) config.jobs (onChargeFinished config) id now_ms).wp
      (fun out db' => AllKeyed db' ∧ Charged db' ∧
        (∀ run work, HasCharge run work db → HasCharge run work db') ∧
        (∀ j, out = some j → HasCharge j.run j.work db')) m db := by
  refine charges.wp_claimM config.jobs (onChargeFinished config) id now_ms _ m db
    ⟨hK, hC, fun _ _ h => h, fun _ h => by cases h⟩ ?_ ?_
  · intro raw j hget hdec _ noteVal
    simp only [charges_ref, ShopDb.chargesRef_getMap] at hget ⊢
    intro _ _
    obtain ⟨⟨hjk, hjevery⟩, hjid, hjord⟩ := (hK id raw hget).2 j hdec
    obtain ⟨hcid, hckey, hcwork, hcev, hcruns⟩ := Queue.claimed_fields config.jobs now_ms j
    let j' := { config.jobs.claimed now_ms j with note := noteVal }
    let r' := charges.encodeJobRow j'
    have hrid : r'.id = id := by simp [r', Queue.encodeJobRow, j', hcid, hjid]
    have hhas0 : HasCharge j.run j.work db :=
      ⟨raw, j, by simp [Job.run, hjid, hget], hdec, rfl, rfl, rfl⟩
    have hrun_eq : j'.run = j.run := by simp [Job.run, j', hcid, hcruns]
    have hwork_eq : j'.work = j.work := by simp [j', hcwork]
    have ⟨hK', hC', hH'⟩ := update_charges_preserves (db := db) (id := id) (r' := r') hrid ⟨raw, hget⟩
      (fun j₂ hj₂ => by
        rw [charges.decodeJobRow_encodeJobRow, Option.some.injEq] at hj₂; subst hj₂
        exact ⟨⟨by simp [j', hckey, hcwork, hjk], by simp [j', hcev, hjevery]⟩,
          by simp [j', hcid, hjid], by simp [j', hcwork, hjord]⟩)
      (fun r₀ j₀ hr₀ hj₀ => by
        rw [hget, Option.some.injEq] at hr₀; subst hr₀
        rw [hdec, Option.some.injEq] at hj₀; subst hj₀
        exact ⟨j', charges.decodeJobRow_encodeJobRow j',
          by simp [j', hcid], by simp [j', hcwork], fun _ => by simp [j', hcruns]⟩)
    have hrid' : r'.id = id := hrid
    simp only [r', j'] at hrid'
    rw [hrid']
    refine told_preserves config _ _ m db _ (hK' hK) (hC' hC) (fun run work hh => hH' run work hK hh) ?_
    intro jOut hjOut
    split at hjOut
    · cases hjOut
      exact Eq.subst (motive := fun w => HasCharge j'.run w _) hwork_eq.symm
        (Eq.subst (motive := fun rn => HasCharge rn j.work _) hrun_eq.symm (hH' j.run j.work hK hhas0))
    · cases hjOut
  · intro raw hget hdec hpend noteVal _
    simp only [charges_ref, ShopDb.chargesRef_getMap] at hget ⊢
    intro _ _
    have hraw_id : raw.id = id := (hK id raw hget).1
    let dl : JobRow := { raw with status := Jobs.Status.failed.code, lease := raw.lease + 1, note := noteVal }
    have hdl_none : charges.decodeJobRow dl = none :=
      charges.decodeJobRow_poison_deadLetter raw Jobs.Status.failed.code (raw.lease + 1) noteVal hpend.1 hdec
    have ⟨hK', hC', hH'⟩ := update_charges_preserves (db := db) (id := id) (r' := dl) hraw_id ⟨raw, hget⟩
      (fun j₂ hj₂ => by rw [hdl_none] at hj₂; cases hj₂)
      (fun r₀ j₀ hr₀ hj₀ => by
        rw [hget, Option.some.injEq] at hr₀; subst hr₀
        rw [hdec] at hj₀; cases hj₀)
    have hdl_id : dl.id = id := hraw_id
    rw [hdl_id]
    exact told_preserves config none _ m db _ (hK' hK) (hC' hC) (fun run work hh => hH' run work hK hh)
      (fun _ h => by cases h)

private theorem finishWithM_preserves_all (config : Config) (id lease now_ms : Int64) (v : Verdict)
    (m : Moment) (db : ShopDb) (hK : AllKeyed db) (hC : Charged db) :
    (charges.finishWithM (E := ShopError) config.jobs (onChargeFinished config)
      id lease now_ms v).wp
      (fun _ db' => AllKeyed db' ∧ Charged db' ∧
        (∀ run work, HasCharge run work db → HasCharge run work db')) m db := by
  have hstep : ∀ (raw : JobRow) (j : Job Charge) (noteVal : String),
      db.charges.get id = some raw → charges.decodeJobRow raw = some j →
      let j' := { config.jobs.finished now_ms j v with note := noteVal }
      let rf := charges.encodeJobRow j'
      let db₁ := ShopDb.chargesRef.setMap db (db.charges.update rf.id (fun _ => rf)).2
      AllKeyed db₁ ∧ Charged db₁ ∧ (∀ run work, HasCharge run work db → HasCharge run work db₁) := by
    intro raw j noteVal hget hdec
    obtain ⟨⟨hjk, hjevery⟩, hjid, hjord⟩ := (hK id raw hget).2 j hdec
    obtain ⟨hfid, hfkey, hfwork, hfev, hfruns⟩ := Queue.finished_fields config.jobs now_ms j v
    let j' := { config.jobs.finished now_ms j v with note := noteVal }
    let rf := charges.encodeJobRow j'
    have hrid : rf.id = id := by simp [rf, Queue.encodeJobRow, j', hfid, hjid]
    have ⟨hK', hC', hH'⟩ := update_charges_preserves (db := db) (id := id) (r' := rf) hrid ⟨raw, hget⟩
      (fun j₂ hj₂ => by
        rw [charges.decodeJobRow_encodeJobRow, Option.some.injEq] at hj₂; subst hj₂
        exact ⟨⟨by simp [j', hfkey, hfwork, hjk], by simp [j', hfev, hjevery]⟩,
          by simp [j', hfid, hjid], by simp [j', hfwork, hjord]⟩)
      (fun r₀ j₀ hr₀ hj₀ => by
        rw [hget, Option.some.injEq] at hr₀; subst hr₀
        rw [hdec, Option.some.injEq] at hj₀; subst hj₀
        exact ⟨j', charges.decodeJobRow_encodeJobRow j',
          by simp [j', hfid], by simp [j', hfwork], fun hev => by simp [j', hfruns hev]⟩)
    simpa [j', rf, hrid] using And.intro (hK' hK) (And.intro (hC' hC) (fun run work hh => hH' run work hK hh))
  refine charges.wp_finishWithM config.jobs (onChargeFinished config) id lease now_ms v _ m db
    ⟨hK, hC, fun _ _ h => h⟩ ?_
  · intro raw j hget hdec _ noteVal _ _
    simp only [charges_ref, ShopDb.chargesRef_getMap] at hget ⊢
    intro _
    obtain ⟨hK₁, hC₁, hH₁⟩ := hstep raw j noteVal hget hdec
    exact Queue.ToldWp.of_wp charges (post := fun db' => AllKeyed db' ∧ Charged db' ∧
        (∀ run work, HasCharge run work db → HasCharge run work db')) ⟨hK₁, hC₁, hH₁⟩ fun e =>
      DbM.wp_mono (onChargeFinished_preserves_all config e m _ hK₁ hC₁)
        fun _ _ ⟨hK₂, hC₂, hH₂⟩ => ⟨hK₂, hC₂, fun run work hh => hH₂ run work (hH₁ run work hh)⟩

private theorem addOrder_preserves_all (now_ms order amount : Int64) (m : Moment) (db : ShopDb)
    (hK : AllKeyed db) (hC : Charged db) :
    (addOrder now_ms order amount).wp
      (fun _ db' => AllKeyed db' ∧ Charged db' ∧
        (∀ run work, HasCharge run work db → HasCharge run work db')) m db := by
  unfold addOrder
  rw [DbM.bind_eq, DbM.wp_bind, TableRef.wp_get, ShopDb.ordersRef_getMap]
  cases hget : db.orders.get order with
  | some _ => dsimp only; db_wp; exact ⟨hK, hC, fun _ _ h => h⟩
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
    refine ⟨?_, ?_, ?_⟩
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
    · intro run work ⟨r₀, j₀, hcg, hdec, hid, hwork, hruns⟩
      have hne : run.job ≠ order := fun h => by rw [h, hgetChNone] at hcg; cases hcg
      refine ⟨r₀, j₀, ?_, hdec, hid, hwork, hruns⟩
      rw [TableMap.get_upsert]; simp [beq_eq_false_iff_ne.mpr hne, hcg]

private theorem placeOrder_preserves_all (key : String) (order amount : Int64)
    (m : Moment) (db : ShopDb) (hK : AllKeyed db) (hC : Charged db) :
    (placeOrder key order amount).wp
      (fun _ db' => AllKeyed db' ∧ Charged db' ∧
        (∀ run work, HasCharge run work db → HasCharge run work db')) m db := by
  unfold placeOrder
  rw [DbM.bind_eq, DbM.wp_bind]
  refine placed.wp_onceM key (placeHash order amount) _ (ShopError.keyPayloadMismatch key) _ m db
    (fun _ _ _ _ _ => by simp only [DbM.pure_eq, DbM.wp_pure]; exact ⟨hK, hC, fun _ _ h => h⟩) ?_
  intro _
  rw [DbM.bind_eq, DbM.wp_bind, DbM.wp_nowMs]
  refine DbM.wp_mono (addOrder_preserves_all (Int64.ofNat m.now_ms) order amount m db hK hC) ?_
  intro _ db₁ ⟨hK₁, hC₁, hH₁⟩ _ _ _
  simp only [placed_ref, ShopDb.placedRef_setMap, DbM.pure_eq, DbM.wp_pure]
  exact ⟨hK₁, hC₁, hH₁⟩

private theorem webhookTxn_preserves_all (w : Webhook) (m : Moment) (db : ShopDb)
    (hK : AllKeyed db) (hC : Charged db) :
    (webhookTxn w).wp
      (fun _ db' => AllKeyed db' ∧ Charged db' ∧
        (∀ run work, HasCharge run work db → HasCharge run work db')) m db := by
  unfold webhookTxn
  rw [DbM.bind_eq, DbM.wp_bind, TableRef.wp_get, ShopDb.ordersRef_getMap]
  cases hget : db.orders.get w.params.order with
  | none =>
    dsimp only
    rw [DbM.pure_eq, DbM.wp_pure]
    exact ⟨hK, hC, fun _ _ h => h⟩
  | some o =>
    dsimp only
    cases hset : settle o w.params.amount w.state (some w.id) with
    | none =>
      dsimp only
      rw [DbM.pure_eq, DbM.wp_pure]
      exact ⟨hK, hC, fun _ _ h => h⟩
    | some o' =>
      dsimp only
      rw [DbM.bind_eq, DbM.wp_bind]
      refine replace_orders_wp fun m' hsub => ?_
      rw [DbM.pure_eq, DbM.wp_pure]
      exact ⟨hK, fun id ox hg => let ⟨o₀, ho₀⟩ := hsub id ox hg; hC id o₀ ho₀, fun _ _ h => h⟩

/-- A round's claims keep the shop's invariant and every charge. -/
theorem claimEachM_preserves_all (config : Config) (now_ms : Int64) :
    ∀ (ids : List Int64) (m : Moment) (db : ShopDb), AllKeyed db → Charged db →
      (Lease.claimEachM (E := ShopError) charges config.jobs (onChargeFinished config) now_ms ids).wp
        (fun _ db' => AllKeyed db' ∧ Charged db' ∧
          (∀ run work, HasCharge run work db → HasCharge run work db')) m db
  | [], m, db, hK, hC => by
    unfold Lease.claimEachM
    rw [DbM.pure_eq, DbM.wp_pure]
    exact ⟨hK, hC, fun _ _ h => h⟩
  | id :: ids, m, db, hK, hC => by
    unfold Lease.claimEachM
    rw [DbM.bind_eq, DbM.wp_bind]
    refine DbM.wp_mono (claimM_preserves_all config id now_ms m db hK hC) ?_
    intro _ db₁ ⟨hK₁, hC₁, hH₁, _⟩
    rw [DbM.bind_eq, DbM.wp_bind]
    refine DbM.wp_mono (claimEachM_preserves_all config now_ms ids m db₁ hK₁ hC₁) ?_
    intro _ db₂ ⟨hK₂, hC₂, hH₂⟩
    rw [DbM.pure_eq, DbM.wp_pure]
    exact ⟨hK₂, hC₂, fun run work hh => hH₂ run work (hH₁ run work hh)⟩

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

private theorem same_preserves_all {db db' : ShopDb}
    (ho : db'.orders = db.orders) (hc : db'.charges = db.charges)
    (hK : AllKeyed db) (hC : Charged db) :
    AllKeyed db' ∧ Charged db' ∧ (∀ run work, HasCharge run work db → HasCharge run work db') := by
  refine ⟨fun id r hg => hK id r (hc ▸ hg), fun id o hg => ?_, fun run work ⟨r, j, hcg, hrest⟩ => ?_⟩
  · obtain ⟨r, j, hcg, hrest⟩ := hC id o (ho ▸ hg)
    exact ⟨r, j, hc.symm ▸ hcg, hrest⟩
  · exact ⟨r, j, hc.symm ▸ hcg, hrest⟩

/-- **Every router or CLI command of the shop keeps its invariant and every charge.** -/
theorem cmdHandler_preserves_all {R : Type} (cmd : ShopCmd R) (m : Moment)
    (db : ShopDb) (hK : AllKeyed db) (hC : Charged db) :
    (cmdHandler.run cmd).wp
      (fun _ db' => AllKeyed db' ∧ Charged db' ∧
        (∀ run work, HasCharge run work db → HasCharge run work db')) m db := by
  cases cmd with
  | place key order amount => exact placeOrder_preserves_all key order amount m db hK hC
  | webhook w => exact webhookTxn_preserves_all w m db hK hC
  | schedule key work every_ms =>
    exact DbM.wp_mono (scheduleJob_same key work every_ms m db) fun _ _ ⟨ho, hc⟩ =>
      same_preserves_all ho hc hK hC

/-- **Every worker command (`Lease.Cmd Charge Stripe.Answer`) keeps the shop's invariant and every charge.** -/
theorem workerHandler_preserves_all (config : Config) {R : Type}
    (cmd : Lease.Cmd Charge Stripe.Answer R) (m : Moment)
    (db : ShopDb) (hK : AllKeyed db) (hC : Charged db) :
    ((Lease.cmdHandler charges config.jobs (onChargeFinished config) onChargeAnswered).run cmd).wp
      (fun _ db' => AllKeyed db' ∧ Charged db' ∧
        (∀ run work, HasCharge run work db → HasCharge run work db')) m db := by
  cases cmd with
  | claim limit =>
    show (Lease.claimDueM charges config.jobs (onChargeFinished config) limit).wp _ m db
    unfold Lease.claimDueM
    rw [DbM.bind_eq, DbM.wp_bind]
    simp only [DbM.nowMs, DbM.wp_moment, DbM.wp_pure]
    rw [DbM.bind_eq, DbM.wp_bind]
    unfold Queue.listDueM
    db_wp
    exact claimEachM_preserves_all config _ _ m db hK hC
  | finish job verdict answer =>
    show (Lease.finishM charges config.jobs (onChargeFinished config) job verdict answer
      onChargeAnswered).wp _ m db
    unfold Lease.finishM
    rw [DbM.bind_eq, DbM.wp_bind]
    simp only [DbM.nowMs, DbM.wp_moment, DbM.wp_pure]
    rw [DbM.bind_eq, DbM.wp_bind]
    refine DbM.wp_mono (finishWithM_preserves_all config job.id job.lease _ verdict m db hK hC)
      fun counted db₁ ⟨hK₁, hC₁, hH₁⟩ => ?_
    cases counted <;> cases answer
    · dsimp only; rw [DbM.pure_eq, DbM.wp_pure]; exact ⟨hK₁, hC₁, hH₁⟩
    · dsimp only; rw [DbM.pure_eq, DbM.wp_pure]; exact ⟨hK₁, hC₁, hH₁⟩
    · dsimp only; rw [DbM.pure_eq, DbM.wp_pure]; exact ⟨hK₁, hC₁, hH₁⟩
    · rename_i ans
      dsimp only
      rw [DbM.bind_eq, DbM.wp_bind]
      refine DbM.wp_mono (onChargeAnswered_preserves_all job ans verdict m db₁ hK₁ hC₁)
        fun _ db₂ ⟨hK₂, hC₂, hH₂⟩ => ?_
      rw [DbM.pure_eq, DbM.wp_pure]
      exact ⟨hK₂, hC₂, fun run work hh => hH₂ run work (hH₁ run work hh)⟩

/-- Every worker command preserves `ShopInv`. -/
theorem workerHandler_preserves (config : Config) :
    DbM.CmdPreserves
      (Lease.cmdHandler charges config.jobs (onChargeFinished config) onChargeAnswered).run
      ShopInv :=
  fun cmd m db ⟨hK, hC⟩ =>
    DbM.wp_mono (workerHandler_preserves_all config cmd m db hK hC) fun _ _ h => ⟨h.1, h.2.1⟩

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

/-- Every recurring schedule worker command preserves `ShopInv`. -/
theorem scheduleWorker_preserves (config : Config) :
    DbM.CmdPreserves
      (Lease.cmdHandler (E := ShopError) (A := Unit) schedules config.jobs (fun _ => Pure.pure ())).run
      ShopInv := by
  intro R cmd m db ⟨hK, hC⟩
  have hsame : ((Lease.cmdHandler (E := ShopError) (A := Unit) schedules config.jobs (fun _ => Pure.pure ())).run cmd).wp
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
  exact DbM.wp_mono hsame fun _ _ ⟨ho, hc⟩ =>
    let ⟨hK', hC', _⟩ := same_preserves_all ho hc hK hC
    ⟨hK', hC'⟩

/-- Every router command preserves `ShopInv`. -/
theorem cmdHandler_preserves : DbM.CmdPreserves cmdHandler.run ShopInv :=
  fun cmd m db ⟨hK, hC⟩ =>
    DbM.wp_mono (cmdHandler_preserves_all cmd m db hK hC) fun _ _ h => ⟨h.1, h.2.1⟩

theorem shopInv_empty : ShopInv ShopDb.empty :=
  ⟨fun _ _ h => by simp [ShopDb.empty, EmptyCollection.emptyCollection, TableMap.get_empty] at h,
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
  intro m ids i db a db' i' ⟨hK, hC⟩ _ hrun
  obtain ⟨hK', hC', hH⟩ := DbM.wp_sound _ _ m db (cmdHandler_preserves_all cmd m db hK hC)
    ids i a db' i' hrun
  exact ⟨⟨hK', hC'⟩, idWell_of_allKeyed hK', fun run w h =>
    (hasM_iff hK' run w).mpr (hH run w ((hasM_iff hK run w).mp h))⟩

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
