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

/-- Combined database invariant: every charge row is keyed by its own order id and runs once, and
every placed order has its corresponding charge row. -/
def ShopInv (db : ShopDb) : Prop := AllKeyed db ∧ Charged db

/-- A charge job for `(run, work)` is present in `db.charges` and decodes cleanly. -/
def HasCharge (run : Jobs.Run) (work : Charge) (db : ShopDb) : Prop :=
  ∃ r j, db.charges.get run.job = some r ∧ charges.decodeJobRow r = some j ∧
    j.id = run.job ∧ j.work = work ∧ j.runs = run.number

private theorem decode_deadLetter (raw : JobRow) (st l : Int64) (note : String)
    (hpending : raw.status = Status.pending.code)
    (hnone : charges.decodeJobRow raw = none) :
    charges.decodeJobRow { raw with status := st, lease := l, note := note } = none := by
  unfold Queue.decodeJobRow at hnone ⊢
  cases hw : charges.payload.decode raw.work with
  | none => simp
  | some w =>
    simp [hw, hpending, Status.ofCode_code] at hnone

private theorem replace_orders_wp {db : ShopDb} {o : Order} {m : Moment}
    {P : Bool → ShopDb → Prop}
    (hP : ∀ b m',
      (∀ id o', m'.get id = some o' → ∃ o₀, db.orders.get id = some o₀) →
      P b { db with orders := m' }) :
    (ShopDb.ordersRef.replace (E := ShopError) o).wp P m db := by
  rw [TableRef.wp_replace, ShopDb.ordersRef_getMap, ShopDb.ordersRef_setMap]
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

private theorem replace_charges_wp {db : ShopDb} {id : Int64} {r' : JobRow} {m : Moment}
    (hkey : r'.id = id)
    (hcur : ∃ r, db.charges.get id = some r)
    (hRow : ∀ j, charges.decodeJobRow r' = some j → Keyed j ∧ j.id = id ∧ j.work.order = id)
    (hCh : ∀ r₀ j₀, db.charges.get id = some r₀ → charges.decodeJobRow r₀ = some j₀ →
      ∃ j', charges.decodeJobRow r' = some j' ∧ j'.id = j₀.id ∧ j'.work = j₀.work ∧
        (j₀.every_ms = 0 → j'.runs = j₀.runs))
    {P : Bool → ShopDb → Prop}
    (hP : ∀ b db',
      (AllKeyed db → AllKeyed db') →
      (Charged db → Charged db') →
      (∀ run work, AllKeyed db → HasCharge run work db → HasCharge run work db') →
      P b db') :
    (ShopDb.chargesRef.replace (E := ShopError) r').wp P m db := by
  rw [TableRef.wp_replace, ShopDb.chargesRef_getMap, ShopDb.chargesRef_setMap]
  split
  · exact hP false db _root_.id _root_.id (fun _ _ _ h => h)
  · have hkeyCh : ShopDb.chargesRef.codec.keyOf r' = id := hkey
    rw [hkeyCh]
    apply hP
    · intro hK k r hget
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
        rw [TableMap.get_update_snd]
        simp [hcg]
      · refine ⟨r₀, j₀, ?_, hdec, hid, hord⟩
        rw [TableMap.get_update_snd]
        simp [beq_eq_false_iff_ne.mpr hkeq, hcg]
    · intro run work hK ⟨r₀, j₀, hcg, hdec, hid, hwork, hruns⟩
      by_cases hkeq : run.job = id
      · subst hkeq
        have hev : j₀.every_ms = 0 := ((hK run.job r₀ hcg).2 j₀ hdec).1.2
        obtain ⟨j', hdec', hid', hwork', hruns'⟩ := hCh r₀ j₀ hcg hdec
        refine ⟨r', j', ?_, hdec', hid'.trans hid, hwork'.trans hwork, (hruns' hev).trans hruns⟩
        rw [TableMap.get_update_snd]
        simp [hcg]
      · refine ⟨r₀, j₀, ?_, hdec, hid, hwork, hruns⟩
        rw [TableMap.get_update_snd]
        simp [beq_eq_false_iff_ne.mpr hkeq, hcg]

private theorem replace_charges_wp_ {db : ShopDb} {id : Int64} {r' : JobRow} {m : Moment}
    (hkey : r'.id = id) (hcur : ∃ r, db.charges.get id = some r)
    (hRow : ∀ j, charges.decodeJobRow r' = some j → Keyed j ∧ j.id = id ∧ j.work.order = id)
    (hCh : ∀ r₀ j₀, db.charges.get id = some r₀ → charges.decodeJobRow r₀ = some j₀ →
      ∃ j', charges.decodeJobRow r' = some j' ∧ j'.id = j₀.id ∧ j'.work = j₀.work ∧
        (j₀.every_ms = 0 → j'.runs = j₀.runs))
    {P : Unit → ShopDb → Prop}
    (hP : ∀ db',
      (AllKeyed db → AllKeyed db') →
      (Charged db → Charged db') →
      (∀ run work, AllKeyed db → HasCharge run work db → HasCharge run work db') →
      P () db') :
    (ShopDb.chargesRef.replace_ (E := ShopError) r').wp P m db := by
  have h := replace_charges_wp (db := db) (id := id) (r' := r') (m := m) hkey hcur hRow hCh
    (P := fun _ db' => P () db') (fun _ db' a b c => hP db' a b c)
  rw [TableRef.wp_replace] at h
  rw [TableRef.wp_replace_]
  exact h

private theorem onChargeFinished_preserves_all (config : Config) (j : Job Charge) (v : Verdict)
    (m : Moment) (db : ShopDb) (hK : AllKeyed db) (hC : Charged db) :
    (onChargeFinished config j v).wp
      (fun _ db' => AllKeyed db' ∧ Charged db' ∧
        (∀ run work, HasCharge run work db → HasCharge run work db')) m db := by
  cases v with
  | retry _ | fatal _ =>
    unfold onChargeFinished
    rw [DbM.pure_eq, DbM.wp_pure]
    exact ⟨hK, hC, fun _ _ h => h⟩
  | ok =>
    unfold onChargeFinished
    rw [DbM.bind_eq, DbM.wp_bind, TableRef.wp_get, ShopDb.ordersRef_getMap]
    cases hget : db.orders.get j.work.order with
    | none =>
      dsimp only
      rw [DbM.pure_eq, DbM.wp_pure]
      exact ⟨hK, hC, fun _ _ h => h⟩
    | some o =>
      dsimp only
      split
      · show (DbM.bind (ShopDb.ordersRef.replace _) (fun _ => DbM.pure PUnit.unit)).wp _ _ _
        rw [DbM.wp_bind]
        refine replace_orders_wp fun _ m' hsub => ?_
        rw [DbM.wp_pure]
        exact ⟨hK, fun id o' hg => let ⟨o₀, ho₀⟩ := hsub id o' hg; hC id o₀ ho₀, fun _ _ h => h⟩
      · rw [DbM.pure_eq, DbM.wp_pure]
        exact ⟨hK, hC, fun _ _ h => h⟩

private theorem claimed_fields (cfg : Jobs.Config) (now_ms : Int64) (j : Job Charge) :
    let j' := cfg.claimed now_ms j
    j'.id = j.id ∧ j'.key = j.key ∧ j'.work = j.work ∧ j'.every_ms = j.every_ms ∧ j'.runs = j.runs := by
  unfold Config.claimed
  split <;> simp

private theorem finished_fields (cfg : Jobs.Config) (now_ms : Int64) (j : Job Charge) (v : Verdict) :
    let j' := cfg.finished now_ms j v
    j'.id = j.id ∧ j'.key = j.key ∧ j'.work = j.work ∧ j'.every_ms = j.every_ms ∧
      (j.every_ms = 0 → j'.runs = j.runs) := by
  unfold Config.finished
  cases v with
  | ok =>
    dsimp only
    split
    · next h =>
      split
      · exact ⟨rfl, rfl, rfl, rfl, fun hev => by rw [hev] at h; exact absurd h (by decide)⟩
      · exact ⟨rfl, rfl, rfl, rfl, fun _ => rfl⟩
    · exact ⟨rfl, rfl, rfl, rfl, fun _ => rfl⟩
  | retry why =>
    dsimp only
    split <;> exact ⟨rfl, rfl, rfl, rfl, fun _ => rfl⟩
  | fatal why =>
    exact ⟨rfl, rfl, rfl, rfl, fun _ => rfl⟩

theorem claimM_preserves_all (config : Config) (id now_ms : Int64) (m : Moment) (db : ShopDb)
    (hK : AllKeyed db) (hC : Charged db) :
    (charges.claimM (E := ShopError) config.jobs id now_ms).wp
      (fun out db' => AllKeyed db' ∧ Charged db' ∧
        (∀ run work, HasCharge run work db → HasCharge run work db') ∧
        (∀ j, out = some j → HasCharge j.run j.work db')) m db := by
  unfold Queue.claimM
  rw [DbM.bind_eq, DbM.wp_bind, TableRef.wp_get, charges_ref, ShopDb.chargesRef_getMap]
  cases hget : db.charges.get id with
  | none =>
    dsimp only
    rw [DbM.pure_eq, DbM.wp_pure]
    exact ⟨hK, hC, fun _ _ h => h, fun _ h => by cases h⟩
  | some raw =>
    dsimp only
    have hraw_id : raw.id = id := (hK id raw hget).1
    cases hdec : charges.decodeJobRow raw with
    | some j =>
      dsimp only
      obtain ⟨⟨hjk, hjevery⟩, hjid, hjord⟩ := (hK id raw hget).2 j hdec
      obtain ⟨hcid, hckey, hcwork, hcev, hcruns⟩ := claimed_fields config.jobs now_ms j
      split
      · have hbranch (noteVal : String) :
            let j' := { config.jobs.claimed now_ms j with note := noteVal }
            let r' := charges.encodeJobRow j'
            (DbM.bind (ShopDb.chargesRef.replace_ (E := ShopError) r') fun _ =>
                Pure.pure (if j'.status = Jobs.Status.pending then some j' else none)).wp
              (fun out db' => AllKeyed db' ∧ Charged db' ∧
                (∀ run work, HasCharge run work db → HasCharge run work db') ∧
                (∀ (jOut : Job Charge), out = some jOut → HasCharge jOut.run jOut.work db')) m db := by
          intro j' r'
          rw [DbM.wp_bind]
          refine replace_charges_wp_ (id := id) (r' := r')
            (by simp [r', Queue.encodeJobRow, j', hcid, hjid]) ⟨raw, hget⟩
            (fun j₂ hj₂ => by
              rw [charges.decodeJobRow_encodeJobRow, Option.some.injEq] at hj₂
              subst hj₂
              exact ⟨⟨by simp [j', hckey, hcwork, hjk], by simp [j', hcev, hjevery]⟩,
                by simp [j', hcid, hjid], by simp [j', hcwork, hjord]⟩)
            (fun r₀ j₀ hr₀ hj₀ => by
              rw [hget, Option.some.injEq] at hr₀; subst hr₀
              rw [hdec, Option.some.injEq] at hj₀; subst hj₀
              exact ⟨j', charges.decodeJobRow_encodeJobRow j',
                by simp [j', hcid], by simp [j', hcwork], fun _ => by simp [j', hcruns]⟩)
            fun db' hK' hC' hH' => ?_
          rw [DbM.pure_eq, DbM.wp_pure]
          refine ⟨hK' hK, hC' hC, fun run work hh => hH' run work hK hh, fun jOut hjOut => ?_⟩
          split at hjOut
          · simp only [Option.some.injEq] at hjOut
            subst hjOut
            have hrun_eq : j'.run = j.run := by simp [Job.run, j', hcid, hcruns]
            have hwork_eq : j'.work = j.work := by simp [j', hcwork]
            have hhas0 : HasCharge j.run j.work db :=
              ⟨raw, j, by simp [Job.run, hjid, hget], hdec, rfl, rfl, rfl⟩
            rw [hrun_eq, hwork_eq]
            exact hH' j.run j.work hK hhas0
          · cases hjOut
        split
        · exact hbranch (config.jobs.claimed now_ms j).note
        · split
          · exact hbranch ""
          · rw [DbM.pure_eq, DbM.wp_pure]; exact ⟨hK, hC, fun _ _ h => h, fun _ h => by cases h⟩
      · rw [DbM.pure_eq, DbM.wp_pure]; exact ⟨hK, hC, fun _ _ h => h, fun _ h => by cases h⟩
    | none =>
      dsimp only
      split
      · next hcond =>
        have hdlBranch (noteVal : String) :
            let dl : JobRow := { raw with status := Jobs.Status.failed.code, lease := raw.lease + 1, note := noteVal }
            (ShopDb.chargesRef.replace_ (E := ShopError) dl).wp
              (fun _ db' => AllKeyed db' ∧ Charged db' ∧
                (∀ run work, HasCharge run work db → HasCharge run work db') ∧
                (∀ (jOut : Job Charge), (none : Option (Job Charge)) = some jOut → HasCharge jOut.run jOut.work db')) m db := by
          intro dl
          have hdl_none : charges.decodeJobRow dl = none :=
            decode_deadLetter raw Jobs.Status.failed.code (raw.lease + 1) noteVal hcond.1 hdec
          refine replace_charges_wp_ (id := id) (r' := dl) hraw_id ⟨raw, hget⟩
            (fun j₂ hj₂ => by rw [hdl_none] at hj₂; cases hj₂)
            (fun r₀ j₀ hr₀ hj₀ => by
              rw [hget, Option.some.injEq] at hr₀; subst hr₀
              rw [hdec] at hj₀; cases hj₀)
            fun db' hK' hC' hH' =>
              ⟨hK' hK, hC' hC, fun run work hh => hH' run work hK hh, fun _ h => by cases h⟩
        split
        · rw [DbM.bind_eq, DbM.wp_bind]
          exact DbM.wp_mono (hdlBranch (config.jobs.clean "unreadable job payload")) fun _ _ h => by
            rw [DbM.pure_eq, DbM.wp_pure]; exact h
        · split
          · rw [DbM.bind_eq, DbM.wp_bind]
            exact DbM.wp_mono (hdlBranch "") fun _ _ h => by rw [DbM.pure_eq, DbM.wp_pure]; exact h
          · rw [DbM.pure_eq, DbM.wp_pure]; exact ⟨hK, hC, fun _ _ h => h, fun _ h => by cases h⟩
      · rw [DbM.pure_eq, DbM.wp_pure]; exact ⟨hK, hC, fun _ _ h => h, fun _ h => by cases h⟩

private theorem finishWithM_preserves_all (config : Config) (id lease now_ms : Int64) (v : Verdict)
    (m : Moment) (db : ShopDb) (hK : AllKeyed db) (hC : Charged db) :
    (charges.finishWithM (E := ShopError) config.jobs (onChargeFinished config)
      id lease now_ms v).wp
      (fun _ db' => AllKeyed db' ∧ Charged db' ∧
        (∀ run work, HasCharge run work db → HasCharge run work db')) m db := by
  unfold Queue.finishWithM
  rw [DbM.bind_eq, DbM.wp_bind, TableRef.wp_get, charges_ref, ShopDb.chargesRef_getMap]
  cases hget : db.charges.get id with
  | none =>
    dsimp only
    rw [DbM.pure_eq, DbM.wp_pure]
    exact ⟨hK, hC, fun _ _ h => h⟩
  | some raw =>
    dsimp only
    cases hdec : charges.decodeJobRow raw with
    | none =>
      dsimp only
      rw [DbM.pure_eq, DbM.wp_pure]
      exact ⟨hK, hC, fun _ _ h => h⟩
    | some j =>
      dsimp only
      obtain ⟨⟨hjk, hjevery⟩, hjid, hjord⟩ := (hK id raw hget).2 j hdec
      obtain ⟨hfid, hfkey, hfwork, hfev, hfruns⟩ := finished_fields config.jobs now_ms j v
      split
      · have hbranch (noteVal : String) :
            let j' := { config.jobs.finished now_ms j v with note := noteVal }
            let r' := charges.encodeJobRow j'
            (DbM.bind (ShopDb.chargesRef.replace (E := ShopError) r') fun ok =>
                if ok = true then DbM.bind (onChargeFinished config j v) fun _ => DbM.pure ok
                else DbM.pure ok).wp
              (fun _ db' => AllKeyed db' ∧ Charged db' ∧
                (∀ run work, HasCharge run work db → HasCharge run work db')) m db := by
          intro j' r'
          rw [DbM.wp_bind]
          refine replace_charges_wp (id := id) (r' := r')
            (by simp [r', Queue.encodeJobRow, j', hfid, hjid]) ⟨raw, hget⟩
            (fun j₂ hj₂ => by
              rw [charges.decodeJobRow_encodeJobRow, Option.some.injEq] at hj₂
              subst hj₂
              exact ⟨⟨by simp [j', hfkey, hfwork, hjk], by simp [j', hfev, hjevery]⟩,
                by simp [j', hfid, hjid], by simp [j', hfwork, hjord]⟩)
            (fun r₀ j₀ hr₀ hj₀ => by
              rw [hget, Option.some.injEq] at hr₀; subst hr₀
              rw [hdec, Option.some.injEq] at hj₀; subst hj₀
              exact ⟨j', charges.decodeJobRow_encodeJobRow j',
                by simp [j', hfid], by simp [j', hfwork], fun hev => by simp [j', hfruns hev]⟩)
            fun ok db₁ hK₁ hC₁ hH₁ => ?_
          cases ok with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, DbM.wp_pure]
            exact ⟨hK₁ hK, hC₁ hC, fun run work hh => hH₁ run work hK hh⟩
          | true =>
            simp only [↓reduceIte, DbM.wp_bind]
            exact DbM.wp_mono (onChargeFinished_preserves_all config j v m db₁ (hK₁ hK) (hC₁ hC))
              fun _ db₂ ⟨hK₂, hC₂, hH₂⟩ => by
                rw [DbM.wp_pure]
                exact ⟨hK₂, hC₂, fun run work hh => hH₂ run work (hH₁ run work hK hh)⟩
        split
        · next rf hchosen =>
          by_cases ha1 : charges.table.admits (JobRow.toRow (charges.encodeJobRow (config.jobs.finished now_ms j v))) = true
          · simp only [ha1, ↓reduceIte, Option.some.injEq] at hchosen
            subst hchosen
            exact hbranch (config.jobs.finished now_ms j v).note
          · simp only [ha1, Bool.false_eq_true, ↓reduceIte] at hchosen
            by_cases ha2 : charges.table.admits (JobRow.toRow (charges.encodeJobRow { config.jobs.finished now_ms j v with note := "" })) = true
            · simp only [ha2, ↓reduceIte, Option.some.injEq] at hchosen
              subst hchosen
              exact hbranch ""
            · simp [ha2] at hchosen
        · rw [DbM.pure_eq, DbM.wp_pure]; exact ⟨hK, hC, fun _ _ h => h⟩
      · rw [DbM.pure_eq, DbM.wp_pure]; exact ⟨hK, hC, fun _ _ h => h⟩

private theorem addOrder_preserves_all (now_ms order amount : Int64) (m : Moment) (db : ShopDb)
    (hK : AllKeyed db) (hC : Charged db) :
    (addOrder now_ms order amount).wp
      (fun _ db' => AllKeyed db' ∧ Charged db' ∧
        (∀ run work, HasCharge run work db → HasCharge run work db')) m db := by
  unfold addOrder
  rw [DbM.bind_eq, DbM.wp_bind, TableRef.wp_get, ShopDb.ordersRef_getMap]
  cases hget : db.orders.get order with
  | some _ =>
    dsimp only
    rw [DbM.pure_eq, DbM.wp_pure]
    exact ⟨hK, hC, fun _ _ h => h⟩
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
    unfold Queue.enqueueWithIdM
    dsimp only
    split
    · rw [DbM.bind_eq, DbM.wp_bind, TableRef.wp_insert]
      simp only [charges_ref, ShopDb.chargesRef_getMap, ShopDb.chargesRef_setMap]
      let jNew : Job Charge :=
        { id := order, key := chargeKey order, work := { order, amount, placed_ms := now_ms }
          due_ms := now_ms, status := .pending, attempts := 0, lease := 0, every_ms := 0
          created_at_ms := now_ms }
      let rNew : JobRow := charges.encodeJobRow jNew
      have hkeyCh : ShopDb.chargesRef.codec.keyOf rNew = order := rfl
      by_cases hcl : ShopDb.chargesRef.clashes db.charges rNew = true
      · simp only [rNew, jNew] at hcl
        simp only [hcl, ↓reduceIte, Bool.false_eq_true]
        rw [DbM.bind_eq, DbM.wp_bind, TableRef.wp_scanWhere]
        cases (TableMap.scanInOrder _ _ _ 1) with
        | nil => dsimp only; rw [DbM.wp_abort]; trivial
        | cons _ _ => dsimp only; rw [DbM.pure_eq, DbM.wp_pure]; dsimp only; rw [DbM.wp_abort]; trivial
      · simp only [rNew, jNew] at hcl hkeyCh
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
          have hgetChNone : db.charges.get order = none := by
            cases hg : db.charges.get order with
            | none => rfl
            | some _ => simp [TableMap.contains, hg] at hcon
          refine ⟨?_, ?_, ?_⟩
          · intro id r hg
            rw [TableMap.get_upsert] at hg
            by_cases heq : id = order
            · subst heq
              simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hg
              subst hg
              refine ⟨rfl, fun j hj => ?_⟩
              rw [charges.decodeJobRow_encodeJobRow, Option.some.injEq] at hj
              subst hj
              exact ⟨⟨rfl, rfl⟩, rfl, rfl⟩
            · simp only [beq_eq_false_iff_ne.mpr heq, Bool.false_eq_true, ↓reduceIte] at hg
              exact hK id r hg
          · intro id o hg
            rw [TableMap.get_upsert] at hg
            by_cases heq : id = order
            · subst heq
              refine ⟨rNew, jNew, ?_, charges.decodeJobRow_encodeJobRow jNew, rfl, rfl⟩
              rw [TableMap.get_upsert]
              simp [rNew, jNew]
            · simp only [beq_eq_false_iff_ne.mpr heq, Bool.false_eq_true, ↓reduceIte] at hg
              obtain ⟨r₀, j₀, hcg, hdec, hid, hord⟩ := hC id o hg
              refine ⟨r₀, j₀, ?_, hdec, hid, hord⟩
              rw [TableMap.get_upsert]
              simp [beq_eq_false_iff_ne.mpr heq, hcg]
          · intro run work ⟨r₀, j₀, hcg, hdec, hid, hwork, hruns⟩
            have hne : run.job ≠ order := fun h => by rw [h, hgetChNone] at hcg; cases hcg
            refine ⟨r₀, j₀, ?_, hdec, hid, hwork, hruns⟩
            rw [TableMap.get_upsert]
            simp [beq_eq_false_iff_ne.mpr hne, hcg]
    · rw [DbM.wp_abort]; trivial

private theorem placeOrder_preserves_all (key : String) (order amount : Int64)
    (m : Moment) (db : ShopDb) (hK : AllKeyed db) (hC : Charged db) :
    (placeOrder key order amount).wp
      (fun _ db' => AllKeyed db' ∧ Charged db' ∧
        (∀ run work, HasCharge run work db → HasCharge run work db')) m db := by
  unfold placeOrder Keys.onceM Keys.checkM Keys.recordM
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
        exact ⟨hK, hC, fun _ _ h => h⟩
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
    refine DbM.wp_mono (addOrder_preserves_all (Int64.ofNat m.now_ms) order amount m db hK hC) ?_
    intro a db₁ ⟨hK₁, hC₁, hH₁⟩
    rw [DbM.bind_eq, DbM.wp_bind, TableRef.wp_insert]
    split
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [DbM.wp_abort]; trivial
    · split
      · rw [DbM.pure_eq, DbM.wp_pure, DbM.pure_eq, DbM.wp_pure, ShopDb.placedRef_setMap]
        exact ⟨hK₁, hC₁, hH₁⟩
      · rw [DbM.wp_abort]; trivial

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
      show (DbM.bind (ShopDb.ordersRef.replace o') (fun _ => DbM.pure PUnit.unit)).wp _ _ _
      rw [DbM.wp_bind]
      refine replace_orders_wp fun _ m' hsub => ?_
      rw [DbM.wp_pure, DbM.pure_eq, DbM.wp_pure]
      exact ⟨hK, fun id ox hg => let ⟨o₀, ho₀⟩ := hsub id ox hg; hC id o₀ ho₀, fun _ _ h => h⟩

/-- A round's claims keep the shop's invariant and every charge. -/
theorem claimEachM_preserves_all (config : Config) (now_ms : Int64) :
    ∀ (ids : List Int64) (m : Moment) (db : ShopDb), AllKeyed db → Charged db →
      (Lease.claimEachM (E := ShopError) charges config.jobs now_ms ids).wp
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

/-- All transactions the shop and its charge worker commit: router requests + library `Lease.Cmd`. -/
def allCmdHandler (config : Config) : CmdHandler ShopDb ShopError (CmdSum ShopCmd (Lease.Cmd Charge)) :=
  cmdHandler.sum (Lease.cmdHandler charges config.jobs (onChargeFinished config))

/-- **Every router command of the shop keeps its invariant and every charge.** -/
theorem cmdHandler_preserves_all {R : Type} (cmd : ShopCmd R) (m : Moment)
    (db : ShopDb) (hK : AllKeyed db) (hC : Charged db) :
    (cmdHandler.run cmd).wp
      (fun _ db' => AllKeyed db' ∧ Charged db' ∧
        (∀ run work, HasCharge run work db → HasCharge run work db')) m db := by
  cases cmd with
  | place key order amount => exact placeOrder_preserves_all key order amount m db hK hC
  | webhook w => exact webhookTxn_preserves_all w m db hK hC

/-- **Every worker command (`Lease.Cmd Charge`) keeps the shop's invariant and every charge.** -/
theorem workerHandler_preserves_all (config : Config) {R : Type} (cmd : Lease.Cmd Charge R) (m : Moment)
    (db : ShopDb) (hK : AllKeyed db) (hC : Charged db) :
    ((Lease.cmdHandler charges config.jobs (onChargeFinished config)).run cmd).wp
      (fun _ db' => AllKeyed db' ∧ Charged db' ∧
        (∀ run work, HasCharge run work db → HasCharge run work db')) m db := by
  cases cmd with
  | claim limit =>
    show (Lease.claimDueM charges config.jobs limit).wp _ m db
    unfold Lease.claimDueM
    rw [DbM.bind_eq, DbM.wp_bind]
    simp only [DbM.nowMs, DbM.wp_moment, DbM.wp_pure]
    rw [DbM.bind_eq, DbM.wp_bind]
    unfold Queue.listDueM
    db_wp
    exact claimEachM_preserves_all config _ _ m db hK hC
  | finish id lease verdict =>
    show (Lease.finishM charges config.jobs (onChargeFinished config) id lease
      verdict).wp _ m db
    unfold Lease.finishM
    rw [DbM.bind_eq, DbM.wp_bind]
    simp only [DbM.nowMs, DbM.wp_moment, DbM.wp_pure]
    exact finishWithM_preserves_all config id lease _ verdict m db hK hC

/-- Every command of `allCmdHandler config` (router + worker) preserves `ShopInv`. -/
theorem allCmdHandler_preserves (config : Config) :
    DbM.CmdPreserves (allCmdHandler config).run ShopInv := fun cmd m db ⟨hK, hC⟩ => by
  cases cmd with
  | left c => exact DbM.wp_mono (cmdHandler_preserves_all c m db hK hC) fun _ _ h => ⟨h.1, h.2.1⟩
  | right c => exact DbM.wp_mono (workerHandler_preserves_all config c m db hK hC) fun _ _ h => ⟨h.1, h.2.1⟩

/-- Every worker command preserves `ShopInv`. -/
theorem workerHandler_preserves (config : Config) :
    DbM.CmdPreserves (Lease.cmdHandler charges config.jobs (onChargeFinished config)).run ShopInv :=
  fun cmd m db ⟨hK, hC⟩ =>
    DbM.wp_mono (workerHandler_preserves_all config cmd m db hK hC) fun _ _ h => ⟨h.1, h.2.1⟩

/-- **Every order is charged**, in every database a command of the shop or worker leaves. -/
theorem charged_preserves (config : Config) {R : Type} (cmd : CmdSum ShopCmd (Lease.Cmd Charge) R) :
    ∀ m db, ShopInv db → ((allCmdHandler config).run cmd).wp (fun _ db' => Charged db') m db :=
  fun m db h => DbM.wp_mono (allCmdHandler_preserves config cmd m db h) fun _ _ h' => h'.2

theorem shopInv_empty : ShopInv ShopDb.empty :=
  ⟨fun _ _ h => by simp [ShopDb.empty, EmptyCollection.emptyCollection, TableMap.get_empty] at h,
   fun _ _ h => by simp [ShopDb.empty, EmptyCollection.emptyCollection, TableMap.get_empty] at h⟩

/-- `AllKeyed ∧ Charged` holds in every database the store reaches across every sequence of
router and worker commits. -/
theorem charged_store_always (config : Config) :
    (DbM.Store.spec (allCmdHandler config) ShopDb.empty).Invariant (fun w => ShopInv w.db) :=
  DbM.Store.invariant shopInv_empty (allCmdHandler_preserves config)

/-- Every raw database the store reaches, running every router and worker command as SQL, stores a
`ShopDb` satisfying `AllKeyed ∧ Charged`. -/
theorem charged_sql_always (config : Config) :
    (DbM.Store.sqlSpec (allCmdHandler config) (Db.Db.empty ShopDb.schema)).Invariant
      (fun w => ∃ db : ShopDb, Tables.Rep db w.db ∧ ShopInv db) :=
  DbM.Store.invariant_sql ShopDb.rep_empty shopInv_empty (allCmdHandler_preserves config)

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

theorem onChargeFinished_charges (config : Config) (j : Job Charge) (v : Verdict)
    (m : Moment) (db : ShopDb) :
    (onChargeFinished config j v).wp (fun _ db' => db'.charges = db.charges) m db := by
  cases v with
  | retry _ | fatal _ =>
    unfold onChargeFinished
    rw [DbM.pure_eq, DbM.wp_pure]
  | ok =>
    unfold onChargeFinished
    rw [DbM.bind_eq, DbM.wp_bind, TableRef.wp_get, ShopDb.ordersRef_getMap]
    cases hget : db.orders.get j.work.order with
    | none =>
      dsimp only
      rw [DbM.pure_eq, DbM.wp_pure]
    | some o =>
      dsimp only
      split
      · show (DbM.bind (ShopDb.ordersRef.replace _) (fun _ => DbM.pure PUnit.unit)).wp _ _ _
        rw [DbM.wp_bind]
        refine replace_orders_wp fun _ m' _ => ?_
        rw [DbM.wp_pure]
      · rw [DbM.pure_eq, DbM.wp_pure]

/-- Recording a charge finished leaves the charges table as it was. -/
theorem onChargeFinished_keeps (config : Config) (j : Job Charge) (v : Verdict) :
    charges.KeepsM (onChargeFinished config j v) := by
  intro m ids i db a db' i' hwell hrun
  have hsame : db'.charges = db.charges :=
    DbM.wp_sound _ _ m db (onChargeFinished_charges config j v m db) ids i a db' i' hrun
  simp only [Queue.IdWell, Queue.HasM, charges_ref, ShopDb.chargesRef_getMap, hsame] at hwell ⊢
  exact ⟨hwell, fun _ _ h => h⟩

end Shop
