/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import HotCount
import Lanes.Proofs

/-! The bench's merged counters are their calls in turn: its obligation to hot rows. -/

open Lanes Lanes.Db

namespace Merged

abbrev name : String := benchCounts.table.name

def put (db : Db) (c : Count) : Db :=
  db.setRows name (benchCounts.table.insertSorted (benchCounts.toRow c)
    (benchCounts.table.without [.int c.id] (db.rows name)))

def addN (key : Nat) : Nat → Txn (List Int64)
  | 0 => pure []
  | n + 1 => do
    let a ← add key 1
    let as ← addN key n
    return a :: as

theorem upsert_run (db : Db) (c : Count) (hh : db.holds name = true) :
    (benchCounts.upsert c).run db = .ok (true, put db c) := by
  show (Txn.op (Op.upsert benchCounts.table (benchCounts.toRow c)) Txn.pure).run db = _
  rw [Txn.run_op_ok _ (Op.apply_upsert_free rfl rfl hh)]
  rfl

theorem holds_put (db : Db) (c : Count) : (put db c).holds name = db.holds name :=
  Db.holds_setRows _ _ _ _

theorem current_ok {key : Nat} {db : Db} {c : Count} {db' : Db}
    (h : (current key).run db = .ok (c, db')) : db' = db ∧ db.holds name = true := by
  simp only [current, TableOf.get, Txn.get, Txn.bind_eq, Txn.pure_eq] at h
  obtain ⟨r, db₁, h₁, h₂⟩ := Txn.run_bind_ok_inv h
  obtain ⟨o, db₂, h₃, h₄⟩ := Txn.run_bind_ok_inv h₁
  obtain ⟨x, db₃, ha, h₅⟩ := Txn.run_op_ok_inv h₃
  have hh : db.holds name = true := by
    unfold Op.apply at ha
    split at ha
    · next hc => simp only [Bool.and_eq_true] at hc; exact hc.2
    · cases ha
  have hdb₃ : db₃ = db := by
    unfold Op.apply at ha
    split at ha
    · simp only [Op.writes, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at ha
      exact ha.2.symm
    · cases ha
  simp only [Txn.run_pure, Except.ok.injEq, Prod.mk.injEq] at h₅ h₂
  subst hdb₃
  obtain ⟨-, rfl⟩ := h₅
  refine ⟨?_, hh⟩
  rw [← h₂.2]
  cases o with
  | some row =>
    simp only at h₄
    unfold TableOf.decode at h₄
    split at h₄
    · simp [Functor.map, Txn.bind] at h₄; exact h₄.2.symm
    · simp [Functor.map, Txn.bind] at h₄
  | none => simp at h₄; exact h₄.2.symm

theorem current_put (db : Db) (key : Nat) (v : Int64) (hh : db.holds name = true) :
    (current key).run (put db ⟨rowOf key, v⟩) = .ok (⟨rowOf key, v⟩, put db ⟨rowOf key, v⟩) := by
  have hh' : (put db ⟨rowOf key, v⟩).holds name = true := by rw [holds_put]; exact hh
  have hfind := benchCounts.table.find_insertSorted_without (k := [.int (rowOf key)])
    (r := benchCounts.toRow ⟨rowOf key, v⟩) rfl (db.rows name)
  simp only [current, TableOf.get, Txn.get, Txn.bind_eq, Txn.pure_eq]
  rw [Txn.run_bind, Txn.run_bind]
  erw [Txn.run_op_ok Txn.pure (Op.apply_get_held (t := benchCounts.table) (k := [.int (rowOf key)]) rfl hh')]
  simp only [Txn.run_pure]
  simp only [put, Db.rows_setRows hh, ↓reduceIte, hfind, TableOf.decode]
  rfl

theorem put_put (db : Db) (key : Nat) (v w : Int64) (hh : db.holds name = true) :
    put (put db ⟨rowOf key, v⟩) ⟨rowOf key, w⟩ = put db ⟨rowOf key, w⟩ := by
  unfold put
  rw [Db.rows_setRows hh]
  simp only [↓reduceIte, Db.setRows_setRows]
  rw [benchCounts.table.without_insertSorted (k := [Value.int (rowOf key)])
    (r := benchCounts.toRow ⟨rowOf key, v⟩) rfl]
  simp only [Table.without, List.filter_filter, Bool.and_self]

theorem add_run (key : Nat) (db : Db) (c : Count) (hc : (current key).run db = .ok (c, db))
    (hh : db.holds name = true) :
    (add key 1).run db = .ok (c.value + 1, put db ⟨rowOf key, c.value + 1⟩) := by
  simp only [add, Txn.bind_eq, Txn.pure_eq]
  rw [Txn.run_bind, hc]
  simp only
  rw [Txn.run_bind, upsert_run db _ hh]
  rfl

theorem addN_run (key : Nat) : ∀ (n : Nat) (db : Db) (c : Count),
    (current key).run db = .ok (c, db) → db.holds name = true →
    (addN key (n + 1)).run db = .ok (bumps c.value (n + 1), put db ⟨rowOf key, bumped c.value (n + 1)⟩)
  | 0, db, c, hc, hh => by
    simp only [addN, Txn.bind_eq, Txn.pure_eq]
    rw [Txn.run_bind, add_run key db c hc hh]
    rfl
  | n + 1, db, c, hc, hh => by
    have hh' : (put db ⟨rowOf key, c.value + 1⟩).holds name = true := by rw [holds_put]; exact hh
    have ih := addN_run key n _ ⟨rowOf key, c.value + 1⟩ (current_put db key _ hh) hh'
    simp only [addN, Txn.bind_eq, Txn.pure_eq] at ih ⊢
    rw [Txn.run_bind, add_run key db c hc hh]
    simp only
    rw [Txn.run_bind, ih]
    simp only [Txn.run_pure, put_put db key _ _ hh]
    rfl

theorem mergedAdds_run (key n : Nat) (db : Db) (c : Count) (hc : (current key).run db = .ok (c, db))
    (hh : db.holds name = true) :
    (mergedAdds key n).run db = .ok (bumps c.value n, put db ⟨rowOf key, bumped c.value n⟩) := by
  simp only [mergedAdds, Txn.bind_eq, Txn.pure_eq]
  rw [Txn.run_bind, hc]
  simp only
  rw [Txn.run_bind, upsert_run db _ hh]
  rfl

theorem fuse (key n : Nat) (db : Db) : (addN key (n + 1)).run db = (mergedAdds key (n + 1)).run db := by
  cases hc : (current key).run db with
  | error e =>
    simp only [addN, add, mergedAdds, Txn.bind_eq, Txn.pure_eq, Txn.bind_assoc]
    rw [Txn.run_bind, hc, Txn.run_bind, hc]
  | ok p =>
    obtain ⟨c, db'⟩ := p
    obtain ⟨hdb, hh⟩ := current_ok hc
    rw [hdb] at hc
    rw [addN_run key n db c hc hh, mergedAdds_run key _ db c hc hh]

theorem mapM_same (k : Nat) : ∀ l : List (Handler.Ctx handler.ids × Request), (∀ x ∈ l, x.2.key = k) →
    (l.mapM fun (c, q) => handler.txnAt c q) = addN k l.length
  | [], _ => rfl
  | (c, q) :: rest, h => by
    have hq : q.key = k := h (c, q) (by simp)
    have ih := mapM_same k rest fun x hx => h x (by simp [hx])
    simp only [List.mapM_cons, List.length_cons, addN, ih]
    show (add q.key 1 >>= _) = _
    rw [hq]

end Merged

theorem merged_sound : merge.Sound := by
  intro cqs db
  show (merged cqs).run db = _
  match cqs with
  | [] => rfl
  | (c, q) :: rest =>
    simp only [merged]
    split
    · next hall =>
      have hsame : ∀ x ∈ (c, q) :: rest, x.2.key = q.key := by
        intro x hx
        simp only [List.mem_cons] at hx
        rcases hx with rfl | hx
        · rfl
        · have := List.all_eq_true.mp hall x hx
          simpa using this
      rw [Merged.mapM_same q.key _ hsame, List.length_cons, Merged.fuse]
    · rfl

/-- info: 'merged_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms merged_sound
