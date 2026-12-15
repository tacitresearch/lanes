/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Db.Idempotency
public import Lanes.Db.DbMSound
public import Lanes.Lib.Encoding.Json.PlainSound

/-!
A run under a key that committed records its answer (`wp_once_recorded`), which makes every later
run under it, of any body, a no-op that answers the same (`wpTotal_once_recorded`,
`once_replay`) and a run of another request under it an abort (`wpResult_once_mismatch`,
`once_mismatch`); pruning keeps recent keys (`pruneBefore_preserves_recent`).
-/

@[expose] public section

namespace Lanes.Db.IdempotencyKeys

/-- A JSON-encoded idempotency-keys table's payload is lawful whenever `A` has `LawfulJson` and
`PlainJson`. -/
instance json_lawful {Db A : Type} [DbState Db] [ToJson A] [FromJson A]
    [LawfulJson A] [PlainJson A]
    (ref : TableRef Db String Entry) (layout : Entry.Layout ref.codec) :
    (IdempotencyKeys.json (A := A) ref layout).payload.Lawful :=
  ⟨Json.ofText?_text⟩

variable {S A : Type} [DbState S] (k : IdempotencyKeys S A)

/-! ## `DbM` / `TableRef` Idempotency & Payload-Mismatch Safety Theorems -/

private theorem check_run {E : Type} {eff : Effect}
    (key reqHash : String) (m : Moment) (ids : Nat → Int64) (i : Nat) (db : S) :
    (k.check (E := E) (eff := eff) key reqHash).run m ids i db =
      match (k.ref.getMap db).get key with
      | none => .ok (.fresh, db, i)
      | some entry =>
        if entry.requestHash == reqHash then
          match k.payload.decode entry.answer with
          | some a => .ok (.replay a, db, i)
          | none => .ok (.mismatch, db, i)
        else .ok (.mismatch, db, i) := by
  unfold check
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

theorem wp_check {E : Type} {eff : Effect} (key reqHash : String)
    (post : CheckResult A → S → Prop) (m : Moment) (db : S) :
    (k.check (E := E) (eff := eff) key reqHash).wp post m db ↔
      match (k.ref.getMap db).get key with
      | none => post .fresh db
      | some entry =>
        if entry.requestHash == reqHash then
          match k.payload.decode entry.answer with
          | some a => post (.replay a) db
          | none => post .mismatch db
        else post .mismatch db := by
  unfold check
  db_wp
  cases (k.ref.getMap db).get key with
  | none => rfl
  | some entry =>
    by_cases h : (entry.requestHash == reqHash) = true
    · simp only [h, ↓reduceIte]
      cases k.payload.decode entry.answer <;> rfl
    · simp only [h]; rfl

theorem wp_record {E : Type} (key reqHash : String) (answer : A) (now_ms : Int64)
    (post : Bool → S → Prop) (m : Moment) (db : S) :
    (k.record (E := E) key reqHash answer now_ms).wp post m db ↔
      let entry : Entry :=
        { key, requestHash := reqHash, answer := k.payload.encode answer, created_at_ms := now_ms }
      if k.ref.clashes (k.ref.getMap db) entry then post false db
      else post ((k.ref.getMap db).insert key entry).1
        (k.ref.setMap db ((k.ref.getMap db).insert key entry).2) := by
  unfold record
  rw [TableRef.wp_insert, k.layout.keyOf_eq]

/-- Composable weakest precondition for `IdempotencyKeys.once`: prove `post` on matching replay (unchanged
`db`) and on fresh execution of `body` followed by inserting the recorded `Entry`. -/
theorem wp_once {E : Type} (key reqHash : String) (body : TxnM S E A) (onMismatch : E)
    (post : A → S → Prop) (m : Moment) (db : S)
    (hreplay : ∀ entry a, (k.ref.getMap db).get key = some entry →
      entry.requestHash = reqHash → k.payload.decode entry.answer = some a → post a db)
    (hfresh : (k.ref.getMap db).get key = none →
      body.wp (fun a db₁ =>
        let entry : Entry :=
          { key, requestHash := reqHash, answer := k.payload.encode a,
            created_at_ms := Int64.ofNat m.now_ms }
        k.ref.clashes (k.ref.getMap db₁) entry = false →
        (k.ref.getMap db₁).contains key = false →
        post a (k.ref.setMap db₁ ((k.ref.getMap db₁).insert key entry).2)) m db) :
    (k.once key reqHash body onMismatch).wp post m db := by
  unfold once
  rw [DbM.bind_eq, DbM.wp_bind, wp_check]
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
    rw [wp_record]
    dsimp only
    let entry : Entry :=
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

theorem wp_pruneBefore {E : Type} (cutoff_ms : Int64)
    (post : Nat → S → Prop) (m : Moment) (db : S) :
    (k.pruneBefore (E := E) cutoff_ms).wp post m db ↔
      post ((k.ref.getMap db).deleteWhere ((Entry.colCreatedAt k.layout).lt cutoff_ms).eval).1.length
        (k.ref.setMap db
          ((k.ref.getMap db).deleteWhere ((Entry.colCreatedAt k.layout).lt cutoff_ms).eval).2) :=
  TableRef.wp_deleteWhereCount _ _ _ _ _

/-! ### `wpTotal` twins: that a check, a record and a run under a key commit -/

theorem wpTotal_check {E : Type} {eff : Effect} (key reqHash : String)
    (post : CheckResult A → S → Prop) (m : Moment) (db : S) :
    (k.check (E := E) (eff := eff) key reqHash).wpTotal post m db ↔
      match (k.ref.getMap db).get key with
      | none => post .fresh db
      | some entry =>
        if entry.requestHash == reqHash then
          match k.payload.decode entry.answer with
          | some a => post (.replay a) db
          | none => post .mismatch db
        else post .mismatch db := by
  unfold check
  db_wp
  cases (k.ref.getMap db).get key with
  | none => rfl
  | some entry =>
    by_cases h : (entry.requestHash == reqHash) = true
    · simp only [h, ↓reduceIte]
      cases k.payload.decode entry.answer <;> rfl
    · simp only [h]; rfl

theorem wpTotal_record {E : Type} (key reqHash : String) (answer : A) (now_ms : Int64)
    (post : Bool → S → Prop) (m : Moment) (db : S) :
    (k.record (E := E) key reqHash answer now_ms).wpTotal post m db ↔
      let entry : Entry :=
        { key, requestHash := reqHash, answer := k.payload.encode answer, created_at_ms := now_ms }
      if k.ref.clashes (k.ref.getMap db) entry then post false db
      else post ((k.ref.getMap db).insert key entry).1
        (k.ref.setMap db ((k.ref.getMap db).insert key entry).2) := by
  unfold record
  rw [TableRef.wpTotal_insert, k.layout.keyOf_eq]

/-- **A first run under a key commits when its body does.** With no entry under `key`, `once`
commits `post` when `body` commits, for the ids `fresh` admits, to an answer whose entry clashes
with no stored one, leaves `key` free, and gives `post` with the entry stored. -/
theorem wpTotalFresh_once {E : Type} (fresh : Int64 → S → Prop) (key reqHash : String)
    (body : TxnM S E A) (onMismatch : E) (post : A → S → Prop) (m : Moment) (db : S)
    (hfree : (k.ref.getMap db).get key = none)
    (hbody : body.wpTotalFresh fresh (fun a db₁ =>
      let entry : Entry :=
        { key, requestHash := reqHash, answer := k.payload.encode a,
          created_at_ms := Int64.ofNat m.now_ms }
      k.ref.clashes (k.ref.getMap db₁) entry = false ∧ (k.ref.getMap db₁).get key = none ∧
        post a (k.ref.setMap db₁ ((k.ref.getMap db₁).upsert key entry))) m db) :
    (k.once key reqHash body onMismatch).wpTotalFresh fresh post m db := by
  unfold once
  rw [DbM.bind_eq, DbM.wpTotalFresh_bind]
  refine DbM.wpTotalFresh_of_wpTotal ((wpTotal_check k key reqHash _ m db).mpr ?_)
  simp only [hfree, DbM.bind_eq, DbM.wpTotalFresh_bind, DbM.wpTotalFresh_nowMs]
  refine DbM.wpTotalFresh_mono hbody (fun _ _ h => h) fun a db₁ ⟨hclash, hnone, hpost⟩ => ?_
  refine DbM.wpTotalFresh_of_wpTotal ((wpTotal_record k key reqHash a _ _ m db₁).mpr ?_)
  simp only [hclash, Bool.false_eq_true, ↓reduceIte, TableMap.insert_of_get_none hnone,
    DbM.pure_eq, DbM.wpTotalFresh_pure]
  exact hpost

/-- `wpTotalFresh_once` for a body that commits for every drawn id. -/
theorem wpTotal_once {E : Type} (key reqHash : String)
    (body : TxnM S E A) (onMismatch : E) (post : A → S → Prop) (m : Moment) (db : S)
    (hfree : (k.ref.getMap db).get key = none)
    (hbody : body.wpTotal (fun a db₁ =>
      let entry : Entry :=
        { key, requestHash := reqHash, answer := k.payload.encode a,
          created_at_ms := Int64.ofNat m.now_ms }
      k.ref.clashes (k.ref.getMap db₁) entry = false ∧ (k.ref.getMap db₁).get key = none ∧
        post a (k.ref.setMap db₁ ((k.ref.getMap db₁).upsert key entry))) m db) :
    (k.once key reqHash body onMismatch).wpTotal post m db :=
  (DbM.wpTotalFresh_true _ post m db).mp
    (wpTotalFresh_once k _ key reqHash body onMismatch post m db hfree
      (DbM.wpTotalFresh_of_wpTotal hbody))

/-- **A repeat under a recorded key commits the recorded answer** and leaves the database as it
was, whatever its body. -/
theorem wpTotal_once_replay {E : Type} (key reqHash : String) (body : TxnM S E A) (onMismatch : E)
    (post : A → S → Prop) (m : Moment) (db : S) {entry : Entry} {a : A}
    (hget : (k.ref.getMap db).get key = some entry) (hhash : entry.requestHash = reqHash)
    (hdecode : k.payload.decode entry.answer = some a) (hpost : post a db) :
    (k.once key reqHash body onMismatch).wpTotal post m db := by
  unfold once
  rw [DbM.bind_eq, DbM.wpTotal_bind, wpTotal_check]
  simpa [hget, hhash, hdecode, DbM.pure_eq, DbM.wpTotal_pure] using hpost

attribute [db_wp_simps] wp_check wp_record wp_pruneBefore wpTotal_check wpTotal_record

/-- What a run under `key` that committed leaves: the entry under `key` holds the run's request
fingerprint `reqHash` and records its answer `a`. -/
def Recorded (key reqHash : String) (a : A) (db : S) : Prop :=
  ∃ entry, (k.ref.getMap db).get key = some entry ∧ entry.requestHash = reqHash ∧
    k.payload.decode entry.answer = some a

/-- **A run under a key that commits records its answer** (`Recorded`): a replay found it there,
or the fresh run stored it. -/
theorem wp_once_recorded [k.payload.Lawful] {E : Type} (key reqHash : String) (body : TxnM S E A)
    (onMismatch : E) (m : Moment) (db : S) :
    (k.once key reqHash body onMismatch).wp (fun a db' => k.Recorded key reqHash a db') m db := by
  refine k.wp_once key reqHash body onMismatch _ m db
    (fun entry a hget hhash hdec => ⟨entry, hget, hhash, hdec⟩) fun _ => ?_
  refine DbM.wp_mono (DbM.wp_true body m db) fun a db₁ _ _ hc => ?_
  let entry : Entry :=
    { key, requestHash := reqHash, answer := k.payload.encode a, created_at_ms := Int64.ofNat m.now_ms }
  exact ⟨entry,
    by simp [entry, TableRef.get_set, TableMap.insert, hc, TableMap.get_upsert], rfl,
    Jobs.Payload.decode_encode a⟩

/-- **A repeat under a recorded key commits the recorded answer** and leaves the database as it
was, whatever its body (`wpTotal_once_replay`). -/
theorem wpTotal_once_recorded {E : Type} {key reqHash : String} {a : A} {db : S}
    (hrec : k.Recorded key reqHash a db) (body : TxnM S E A) (onMismatch : E) (m : Moment) :
    (k.once key reqHash body onMismatch).wpTotal (fun a' db' => a' = a ∧ db' = db) m db :=
  let ⟨_, hget, hhash, hdec⟩ := hrec
  k.wpTotal_once_replay key reqHash body onMismatch _ m db hget hhash hdec ⟨rfl, rfl⟩

/-- **A key recorded for one request refuses another**: a run under it with a fingerprint other
than the recorded one aborts with its `onMismatch`, whatever its body, and commits nothing. -/
theorem wpResult_once_mismatch {E : Type} {key reqHash reqHash' : String} {a : A} {db : S}
    (hrec : k.Recorded key reqHash a db) (hne : reqHash' ≠ reqHash) (body : TxnM S E A)
    (onMismatch : E) (m : Moment) :
    (k.once key reqHash' body onMismatch).wpResult (fun _ _ => False) (· = onMismatch) m db := by
  obtain ⟨entry, hget, hhash, -⟩ := hrec
  have hb : entry.requestHash ≠ reqHash' := hhash ▸ Ne.symm hne
  unfold once check
  simp [DbM.bind_eq, DbM.pure_eq, DbM.wpResult_bind, TableRef.wpResult_get, hget, hb]

/-- **Idempotent replay (`DbM`).** Once `k.once key reqHash body onMismatch` commits with
`(a, db')`, any subsequent `k.once key reqHash body' onMismatch'` on `db'` returns `a`
immediately without running `body'` and without mutating `db'`. -/
theorem once_replay [k.payload.Lawful] {E : Type}
    (key reqHash : String) (body body' : TxnM S E A) (onMismatch onMismatch' : E)
    (m m' : Moment) (ids ids' : Nat → Int64) (i i' i₂ : Nat) {db db' : S} {a : A}
    (h : (k.once key reqHash body onMismatch).run m ids i db = .ok (a, db', i')) :
    (k.once key reqHash body' onMismatch').run m' ids' i₂ db' = .ok (a, db', i₂) := by
  unfold once at h ⊢
  rw [DbM.bind_eq, DbM.run_bind, check_run] at h ⊢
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
      simp only [hbody, record, TableRef.insert, TableRef.insertOp, DbM.run] at h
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

/-- **Payload-mismatch rejection (`DbM`).** Once `k.once key reqHash body onMismatch` commits
with `(a, db')`, replaying the same `key` with a different `reqHash' ≠ reqHash` aborts with
`onMismatch'` without running `body'`. -/
theorem once_mismatch {E : Type}
    (key reqHash reqHash' : String) (hne : reqHash' ≠ reqHash)
    (body body' : TxnM S E A) (onMismatch onMismatch' : E)
    (m m' : Moment) (ids ids' : Nat → Int64) (i i' i₂ : Nat) {db db' : S} {a : A}
    (h : (k.once key reqHash body onMismatch).run m ids i db = .ok (a, db', i')) :
    (k.once key reqHash' body' onMismatch').run m' ids' i₂ db' = .error onMismatch' := by
  unfold once at h ⊢
  rw [DbM.bind_eq, DbM.run_bind, check_run] at h ⊢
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
      simp only [hbody, record, TableRef.insert, TableRef.insertOp, DbM.run] at h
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

/-- **Recent idempotency keys survive pruning (`DbM`).** `k.pruneBefore cutoff_ms` preserves
every key whose `created_at_ms ≥ cutoff_ms`. -/
theorem pruneBefore_preserves_recent {E : Type}
    (cutoff_ms : Int64)
    (m : Moment) (ids : Nat → Int64) (i : Nat) {db db' : S} {n : Nat} {i' : Nat}
    {key : String} {entry : Entry}
    (hrow : (k.ref.getMap db).get key = some entry)
    (hrecent : cutoff_ms ≤ entry.created_at_ms)
    (hrun : (k.pruneBefore (E := E) cutoff_ms).run m ids i db =
      .ok (n, db', i')) :
    (k.ref.getMap db').get key = some entry := by
  simp only [pruneBefore, TableRef.deleteWhereCount, TableRef.deleteWhereCountOp,
    DbM.run, Except.ok.injEq, Prod.mk.injEq] at hrun
  obtain ⟨-, rfl, -⟩ := hrun
  rw [TableRef.get_set, TableMap.get_deleteWhere_snd, hrow]
  have hnotlt : ¬ (entry.created_at_ms < cutoff_ms) := Int64.not_lt.mpr hrecent
  simp [Column.lt, Entry.colCreatedAt, Column.of, hnotlt]

end Lanes.Db.IdempotencyKeys
