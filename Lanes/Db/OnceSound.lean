/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Db.Once
public import Lanes.Db.DbMSound
import all Lanes.Db.DbMCore

/-!
A run under a key that committed makes every later run under it, of any body, a no-op that
answers the same (`Keys.onceM_replay`), rejects payload mismatches (`Keys.onceM_mismatch`), and
keeps recent keys across pruning (`Keys.pruneBeforeM_preserves_recent`).
-/

@[expose] public section

namespace Lanes.Db.Keys

variable {A : Type} (k : Keys A)

/-! ## `DbM` / `TableRef` Idempotency & Payload-Mismatch Safety Theorems -/

private theorem dbm_run_bind {eff : Effect} {S E α β : Type} [Tables S] :
    (t : DbM eff S E α) → (f : α → DbM eff S E β) → (m : Moment) → (ids : Nat → Int64) →
    (i : Nat) → (db : S) →
    (t.bind f).run m ids i db =
      match t.run m ids i db with
      | .error e => .error e
      | .ok (a, db', i') => (f a).run m ids i' db'
  | .pure _, _, _, _, _, _ => rfl
  | .abort _, _, _, _, _, _ => rfl
  | .moment k, f, m, ids, i, db => dbm_run_bind (k m) f m ids i db
  | .freshIdK _ k, f, m, ids, i, db => dbm_run_bind (k (ids i)) f m ids (i + 1) db
  | .read op k, f, m, ids, i, db => dbm_run_bind (k (op.eval db)) f m ids i db
  | .write _ op k, f, m, ids, i, db => dbm_run_bind (k (op.eval db).1) f m ids i (op.eval db).2
  | .bothK _ l r k, f, m, ids, i, db => by
    simp only [DbM.bind, DbM.run]
    cases hl : l.run m ids i db with
    | error e => rfl
    | ok resl =>
      rcases resl with ⟨a, db₁, i₁⟩
      simp only []
      cases hr' : r.run m ids i₁ db₁ with
      | error e => simp only []
      | ok resr =>
        rcases resr with ⟨b, db₂, i₂⟩
        exact dbm_run_bind (k (a, b)) f m ids i₂ db₂

private theorem checkM_run {S E : Type} [Tables S] {eff : Effect} (ref : TableRef S String KeyEntry)
    (key reqHash : String) (m : Moment) (ids : Nat → Int64) (i : Nat) (db : S) :
    (k.checkM (E := E) (eff := eff) ref key reqHash).run m ids i db =
      match (ref.getMap db).get key with
      | none => .ok (.fresh, db, i)
      | some entry =>
        if entry.requestHash == reqHash then
          match k.payload.decode entry.answer with
          | some a => .ok (.replay a, db, i)
          | none => .ok (.mismatch, db, i)
        else .ok (.mismatch, db, i) := by
  unfold checkM
  rw [DbM.bind_eq, dbm_run_bind]
  change (match (ref.getMap db).get key with
    | none => DbM.pure CheckResult.fresh
    | some entry =>
      if entry.requestHash == reqHash then
        match k.payload.decode entry.answer with
        | some a => DbM.pure (CheckResult.replay a)
        | none => DbM.pure CheckResult.mismatch
      else DbM.pure CheckResult.mismatch).run m ids i db = _
  cases (ref.getMap db).get key with
  | none => rfl
  | some entry =>
    by_cases h : (entry.requestHash == reqHash) = true
    · simp only [h, ↓reduceIte]
      cases k.payload.decode entry.answer <;> rfl
    · simp only [h]; rfl

/-- **Idempotent replay (`DbM`).** Once `onceM ref key reqHash body onMismatch` commits with
`(a, db')`, any subsequent `onceM ref key reqHash body' onMismatch'` on `db'` returns `a`
immediately without running `body'` and without mutating `db'`. -/
theorem onceM_replay [k.payload.Lawful] {S E : Type} [Tables S] (ref : TableRef S String KeyEntry)
    (hkey : ∀ e : KeyEntry, ref.codec.key.keyOf e = e.key)
    (key reqHash : String) (body body' : TxnME S E A) (onMismatch onMismatch' : E)
    (m m' : Moment) (ids ids' : Nat → Int64) (i i' i₂ : Nat) {db db' : S} {a : A}
    (h : (k.onceM ref key reqHash body onMismatch).run m ids i db = .ok (a, db', i')) :
    (k.onceM ref key reqHash body' onMismatch').run m' ids' i₂ db' = .ok (a, db', i₂) := by
  unfold onceM at h ⊢
  rw [DbM.bind_eq, dbm_run_bind, checkM_run] at h ⊢
  cases hget : (ref.getMap db).get key with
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
    simp only [hget, DbM.bind_eq, dbm_run_bind, DbM.nowMs, DbM.run] at h
    cases hbody : body.run m ids i db with
    | error e => simp [hbody] at h
    | ok res =>
      rcases res with ⟨a₀, db₁, i₁⟩
      simp only [hbody, recordM, TableRef.insert, TableRef.insertOp, DbM.run] at h
      split at h
      · simp [DbM.run] at h
      · have hke : ref.codec.key.keyOf
            { key := key, requestHash := reqHash, answer := k.payload.encode a₀,
              created_at_ms := Int64.ofNat m.now_ms } = key := hkey _
        rw [hke] at h
        cases hc : (ref.getMap db₁).contains key with
        | true => simp [TableMap.insert, hc, DbM.run] at h
        | false =>
          simp only [TableMap.insert, hc, Bool.false_eq_true, ↓reduceIte, DbM.pure_eq, DbM.run,
            Except.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, -⟩ := h
          simp [TableRef.get_set, TableMap.get_upsert, Jobs.Payload.decode_encode, DbM.pure_eq, DbM.run]

/-- **Payload-mismatch rejection (`DbM`).** Once `onceM ref key reqHash body onMismatch` commits
with `(a, db')`, replaying the same `key` with a different `reqHash' ≠ reqHash` aborts with
`onMismatch'` without running `body'`. -/
theorem onceM_mismatch {S E : Type} [Tables S] (ref : TableRef S String KeyEntry)
    (hkey : ∀ e : KeyEntry, ref.codec.key.keyOf e = e.key)
    (key reqHash reqHash' : String) (hne : reqHash' ≠ reqHash)
    (body body' : TxnME S E A) (onMismatch onMismatch' : E)
    (m m' : Moment) (ids ids' : Nat → Int64) (i i' i₂ : Nat) {db db' : S} {a : A}
    (h : (k.onceM ref key reqHash body onMismatch).run m ids i db = .ok (a, db', i')) :
    (k.onceM ref key reqHash' body' onMismatch').run m' ids' i₂ db' = .error onMismatch' := by
  unfold onceM at h ⊢
  rw [DbM.bind_eq, dbm_run_bind, checkM_run] at h ⊢
  cases hget : (ref.getMap db).get key with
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
    simp only [hget, DbM.bind_eq, dbm_run_bind, DbM.nowMs, DbM.run] at h
    cases hbody : body.run m ids i db with
    | error e => simp [hbody] at h
    | ok res =>
      rcases res with ⟨a₀, db₁, i₁⟩
      simp only [hbody, recordM, TableRef.insert, TableRef.insertOp, DbM.run] at h
      split at h
      · simp [DbM.run] at h
      · have hke : ref.codec.key.keyOf
            { key := key, requestHash := reqHash, answer := k.payload.encode a₀,
              created_at_ms := Int64.ofNat m.now_ms } = key := hkey _
        rw [hke] at h
        cases hc : (ref.getMap db₁).contains key with
        | true => simp [TableMap.insert, hc, DbM.run] at h
        | false =>
          simp only [TableMap.insert, hc, Bool.false_eq_true, ↓reduceIte, DbM.pure_eq, DbM.run,
            Except.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, -⟩ := h
          have hne_b : (reqHash == reqHash') = false := beq_eq_false_iff_ne.mpr (Ne.symm hne)
          simp [TableRef.get_set, TableMap.get_upsert, hne_b, DbM.run]

/-- **Recent idempotency keys survive pruning (`DbM`).** `pruneBeforeM ref cutoff_ms` preserves
every key whose `created_at_ms ≥ cutoff_ms`. -/
theorem pruneBeforeM_preserves_recent {S E : Type} [Tables S] (ref : TableRef S String KeyEntry)
    (cutoff_ms : Int64)
    (hget : ∀ e, (ref.codec.of.toRow e).getD 3 .null = .int e.created_at_ms)
    (hset : ∀ e ts, (ref.codec.of.toRow e).set 3 (.int ts) =
      ref.codec.of.toRow { e with created_at_ms := ts })
    (hvalid : 3 < ref.table.columns.length)
    (m : Moment) (ids : Nat → Int64) (i : Nat) {db db' : S} {n : Nat} {i' : Nat}
    {key : String} {entry : KeyEntry}
    (hrow : (ref.getMap db).get key = some entry)
    (hrecent : cutoff_ms ≤ entry.created_at_ms)
    (hrun : (pruneBeforeM (E := E) ref cutoff_ms hget hset hvalid).run m ids i db =
      .ok (n, db', i')) :
    (ref.getMap db').get key = some entry := by
  simp only [pruneBeforeM, TableRef.deleteWhereCount, TableRef.deleteWhereCountOp,
    DbM.run, Except.ok.injEq, Prod.mk.injEq] at hrun
  obtain ⟨-, rfl, -⟩ := hrun
  rw [TableRef.get_set, TableMap.get_deleteWhere_snd, hrow]
  have hnotlt : ¬ (entry.created_at_ms < cutoff_ms) := Int64.not_lt.mpr hrecent
  simp [ColOf.lt, KeyEntry.colCreatedAt, ColOf.of, hnotlt]

end Lanes.Db.Keys
