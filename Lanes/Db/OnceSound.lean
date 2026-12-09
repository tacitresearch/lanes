/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Db.Once
public import Lanes.Db.DbMSound

/-!
A run under a key that committed makes every later run under it, of any body, a no-op that
answers the same (`Keys.onceM_replay`), rejects payload mismatches (`Keys.onceM_mismatch`), and
keeps recent keys across pruning (`Keys.pruneBeforeM_preserves_recent`).
-/

@[expose] public section

namespace Lanes.Db.Keys

variable {S A : Type} [Tables S] (k : Keys S A)

/-! ## `DbM` / `TableRef` Idempotency & Payload-Mismatch Safety Theorems -/

private theorem checkM_run {E : Type} {eff : Effect}
    (key reqHash : String) (m : Moment) (ids : Nat → Int64) (i : Nat) (db : S) :
    (k.checkM (E := E) (eff := eff) key reqHash).run m ids i db =
      match (k.ref.getMap db).get key with
      | none => .ok (.fresh, db, i)
      | some entry =>
        if entry.requestHash == reqHash then
          match k.payload.decode entry.answer with
          | some a => .ok (.replay a, db, i)
          | none => .ok (.mismatch, db, i)
        else .ok (.mismatch, db, i) := by
  unfold checkM
  rw [DbM.bind_eq, DbM.run_bind]
  change (match (k.ref.getMap db).get key with
    | none => DbM.pure CheckResult.fresh
    | some entry =>
      if entry.requestHash == reqHash then
        match k.payload.decode entry.answer with
        | some a => DbM.pure (CheckResult.replay a)
        | none => DbM.pure CheckResult.mismatch
      else DbM.pure CheckResult.mismatch).run m ids i db = _
  cases (k.ref.getMap db).get key with
  | none => rfl
  | some entry =>
    by_cases h : (entry.requestHash == reqHash) = true
    · simp only [h, ↓reduceIte]
      cases k.payload.decode entry.answer <;> rfl
    · simp only [h]; rfl

theorem wp_checkM {E : Type} {eff : Effect} (key reqHash : String)
    (post : CheckResult A → S → Prop) (m : Moment) (db : S) :
    (k.checkM (E := E) (eff := eff) key reqHash).wp post m db ↔
      match (k.ref.getMap db).get key with
      | none => post .fresh db
      | some entry =>
        if entry.requestHash == reqHash then
          match k.payload.decode entry.answer with
          | some a => post (.replay a) db
          | none => post .mismatch db
        else post .mismatch db := by
  unfold checkM
  db_wp
  cases (k.ref.getMap db).get key with
  | none => rfl
  | some entry =>
    by_cases h : (entry.requestHash == reqHash) = true
    · simp only [h, ↓reduceIte]
      cases k.payload.decode entry.answer <;> rfl
    · simp only [h]; rfl

theorem wp_recordM {E : Type} (key reqHash : String) (answer : A) (now_ms : Int64)
    (post : Bool → S → Prop) (m : Moment) (db : S) :
    (k.recordM (E := E) key reqHash answer now_ms).wp post m db ↔
      let entry : KeyEntry :=
        { key, requestHash := reqHash, answer := k.payload.encode answer, created_at_ms := now_ms }
      if k.ref.clashes (k.ref.getMap db) entry then post false db
      else post ((k.ref.getMap db).insert key entry).1
        (k.ref.setMap db ((k.ref.getMap db).insert key entry).2) := by
  unfold recordM
  rw [TableRef.wp_insert, k.layout.keyOf_eq]

/-- Composable weakest precondition for `Keys.onceM`: prove `post` on matching replay (unchanged
`db`) and on fresh execution of `body` followed by inserting the recorded `KeyEntry`. -/
theorem wp_onceM {E : Type} (key reqHash : String) (body : TxnM S E A) (onMismatch : E)
    (post : A → S → Prop) (m : Moment) (db : S)
    (hreplay : ∀ entry a, (k.ref.getMap db).get key = some entry →
      entry.requestHash = reqHash → k.payload.decode entry.answer = some a → post a db)
    (hfresh : (k.ref.getMap db).get key = none →
      body.wp (fun a db₁ =>
        let entry : KeyEntry :=
          { key, requestHash := reqHash, answer := k.payload.encode a,
            created_at_ms := Int64.ofNat m.now_ms }
        k.ref.clashes (k.ref.getMap db₁) entry = false →
        (k.ref.getMap db₁).contains key = false →
        post a (k.ref.setMap db₁ ((k.ref.getMap db₁).insert key entry).2)) m db) :
    (k.onceM key reqHash body onMismatch).wp post m db := by
  unfold onceM
  rw [DbM.bind_eq, DbM.wp_bind, wp_checkM]
  cases hget : (k.ref.getMap db).get key with
  | some entry =>
    by_cases heq : (entry.requestHash == reqHash) = true
    · simp only [heq, ↓reduceIte]
      cases hdec : k.payload.decode entry.answer with
      | none => trivial
      | some a =>
        exact hreplay entry a hget (beq_iff_eq.mp heq) hdec
    · simp only [heq]; trivial
  | none =>
    simp only [DbM.bind_eq, DbM.wp_bind, DbM.wp_nowMs]
    refine DbM.wp_mono (hfresh hget) fun a db₁ hpost => ?_
    rw [wp_recordM]
    dsimp only
    let entry : KeyEntry :=
      { key, requestHash := reqHash, answer := k.payload.encode a,
        created_at_ms := Int64.ofNat m.now_ms }
    cases hcl : k.ref.clashes (k.ref.getMap db₁) entry with
    | true => simp [DbM.wp_abort]
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      cases hc : (k.ref.getMap db₁).contains key with
      | true => simp [TableMap.insert, hc, DbM.wp_abort]
      | false =>
        simp only [TableMap.insert, hc, Bool.false_eq_true, ↓reduceIte, DbM.pure_eq, DbM.wp_pure]
        simpa [TableMap.insert, hc] using hpost hcl hc

theorem wp_pruneBeforeM {E : Type} (cutoff_ms : Int64)
    (post : Nat → S → Prop) (m : Moment) (db : S) :
    (k.pruneBeforeM (E := E) cutoff_ms).wp post m db ↔
      post ((k.ref.getMap db).deleteWhere ((KeyEntry.colCreatedAt k.layout).lt cutoff_ms).eval).1.length
        (k.ref.setMap db
          ((k.ref.getMap db).deleteWhere ((KeyEntry.colCreatedAt k.layout).lt cutoff_ms).eval).2) :=
  TableRef.wp_deleteWhereCount _ _ _ _ _

attribute [db_wp_simps] wp_checkM wp_recordM wp_pruneBeforeM

/-- **Idempotent replay (`DbM`).** Once `k.onceM key reqHash body onMismatch` commits with
`(a, db')`, any subsequent `k.onceM key reqHash body' onMismatch'` on `db'` returns `a`
immediately without running `body'` and without mutating `db'`. -/
theorem onceM_replay [k.payload.Lawful] {E : Type}
    (key reqHash : String) (body body' : TxnM S E A) (onMismatch onMismatch' : E)
    (m m' : Moment) (ids ids' : Nat → Int64) (i i' i₂ : Nat) {db db' : S} {a : A}
    (h : (k.onceM key reqHash body onMismatch).run m ids i db = .ok (a, db', i')) :
    (k.onceM key reqHash body' onMismatch').run m' ids' i₂ db' = .ok (a, db', i₂) := by
  unfold onceM at h ⊢
  rw [DbM.bind_eq, DbM.run_bind, checkM_run] at h ⊢
  cases hget : (k.ref.getMap db).get key with
  | some entry =>
    simp only [hget] at h
    by_cases heq : (entry.requestHash == reqHash) = true
    · simp only [heq, ↓reduceIte] at h
      cases hdec : k.payload.decode entry.answer with
      | none => simp [hdec, DbM.run] at h
      | some a₀ =>
        simp only [hdec, DbM.pure_eq, DbM.run, Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, -⟩ := h
        simp [hget, heq, hdec, DbM.pure_eq, DbM.run]
    · simp [heq, DbM.run] at h
  | none =>
    simp only [hget, DbM.bind_eq, DbM.run_bind, DbM.nowMs, DbM.run] at h
    cases hbody : body.run m ids i db with
    | error e => simp [hbody] at h
    | ok res =>
      rcases res with ⟨a₀, db₁, i₁⟩
      simp only [hbody, recordM, TableRef.insert, TableRef.insertOp, DbM.run] at h
      split at h
      · simp [DbM.run] at h
      · have hke : k.ref.codec.keyOf
            { key := key, requestHash := reqHash, answer := k.payload.encode a₀,
              created_at_ms := Int64.ofNat m.now_ms } = key := k.layout.keyOf_eq _
        rw [hke] at h
        cases hc : (k.ref.getMap db₁).contains key with
        | true => simp [TableMap.insert, hc, DbM.run] at h
        | false =>
          simp only [TableMap.insert, hc, Bool.false_eq_true, ↓reduceIte, DbM.pure_eq, DbM.run,
            Except.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, -⟩ := h
          simp [TableRef.get_set, TableMap.get_upsert, Jobs.Payload.decode_encode, DbM.pure_eq, DbM.run]

/-- **Payload-mismatch rejection (`DbM`).** Once `k.onceM key reqHash body onMismatch` commits
with `(a, db')`, replaying the same `key` with a different `reqHash' ≠ reqHash` aborts with
`onMismatch'` without running `body'`. -/
theorem onceM_mismatch {E : Type}
    (key reqHash reqHash' : String) (hne : reqHash' ≠ reqHash)
    (body body' : TxnM S E A) (onMismatch onMismatch' : E)
    (m m' : Moment) (ids ids' : Nat → Int64) (i i' i₂ : Nat) {db db' : S} {a : A}
    (h : (k.onceM key reqHash body onMismatch).run m ids i db = .ok (a, db', i')) :
    (k.onceM key reqHash' body' onMismatch').run m' ids' i₂ db' = .error onMismatch' := by
  unfold onceM at h ⊢
  rw [DbM.bind_eq, DbM.run_bind, checkM_run] at h ⊢
  cases hget : (k.ref.getMap db).get key with
  | some entry =>
    simp only [hget] at h
    by_cases heq : (entry.requestHash == reqHash) = true
    · simp only [heq, ↓reduceIte] at h
      have hrh : entry.requestHash = reqHash := by simpa using heq
      cases hdec : k.payload.decode entry.answer with
      | none => simp [hdec, DbM.run] at h
      | some a₀ =>
        simp only [hdec, DbM.pure_eq, DbM.run, Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, -⟩ := h
        have hne_b : (entry.requestHash == reqHash') = false := by
          rw [hrh]; exact beq_eq_false_iff_ne.mpr (Ne.symm hne)
        simp [hget, hne_b, DbM.run]
    · simp [heq, DbM.run] at h
  | none =>
    simp only [hget, DbM.bind_eq, DbM.run_bind, DbM.nowMs, DbM.run] at h
    cases hbody : body.run m ids i db with
    | error e => simp [hbody] at h
    | ok res =>
      rcases res with ⟨a₀, db₁, i₁⟩
      simp only [hbody, recordM, TableRef.insert, TableRef.insertOp, DbM.run] at h
      split at h
      · simp [DbM.run] at h
      · have hke : k.ref.codec.keyOf
            { key := key, requestHash := reqHash, answer := k.payload.encode a₀,
              created_at_ms := Int64.ofNat m.now_ms } = key := k.layout.keyOf_eq _
        rw [hke] at h
        cases hc : (k.ref.getMap db₁).contains key with
        | true => simp [TableMap.insert, hc, DbM.run] at h
        | false =>
          simp only [TableMap.insert, hc, Bool.false_eq_true, ↓reduceIte, DbM.pure_eq, DbM.run,
            Except.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, -⟩ := h
          have hne_b : (reqHash == reqHash') = false := beq_eq_false_iff_ne.mpr (Ne.symm hne)
          simp [TableRef.get_set, TableMap.get_upsert, hne_b, DbM.run]

/-- **Recent idempotency keys survive pruning (`DbM`).** `k.pruneBeforeM cutoff_ms` preserves
every key whose `created_at_ms ≥ cutoff_ms`. -/
theorem pruneBeforeM_preserves_recent {E : Type}
    (cutoff_ms : Int64)
    (m : Moment) (ids : Nat → Int64) (i : Nat) {db db' : S} {n : Nat} {i' : Nat}
    {key : String} {entry : KeyEntry}
    (hrow : (k.ref.getMap db).get key = some entry)
    (hrecent : cutoff_ms ≤ entry.created_at_ms)
    (hrun : (k.pruneBeforeM (E := E) cutoff_ms).run m ids i db =
      .ok (n, db', i')) :
    (k.ref.getMap db').get key = some entry := by
  simp only [pruneBeforeM, TableRef.deleteWhereCount, TableRef.deleteWhereCountOp,
    DbM.run, Except.ok.injEq, Prod.mk.injEq] at hrun
  obtain ⟨-, rfl, -⟩ := hrun
  rw [TableRef.get_set, TableMap.get_deleteWhere_snd, hrow]
  have hnotlt : ¬ (entry.created_at_ms < cutoff_ms) := Int64.not_lt.mpr hrecent
  simp [ColOf.lt, KeyEntry.colCreatedAt, ColOf.of, hnotlt]

end Lanes.Db.Keys
