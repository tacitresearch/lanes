/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Db.Version

/-! # A version at least another saw what the other saw, commit counts compare as numbers, and a query with its spans answers as the query does -/

@[expose] public section

namespace Lanes.Db

namespace Version

theorem sees_ofCount (n k : Nat) : (ofCount n).sees k = decide (k ≤ n) := by
  simp [sees, ofCount, Nat.lt_succ_iff]

theorem atLeast_ofCount (n m : Nat) : (ofCount n).atLeast (ofCount m) = decide (m ≤ n) := by
  simp only [atLeast, ofCount, List.length_nil, List.contains_nil, List.all_nil, Bool.and_true]
  by_cases h : m ≤ n
  · simp [h]
  · simp [h]

/-- What a version at least another saw includes what the other saw. -/
theorem atLeast_sees {v w : Version} (h : v.atLeast w = true) {k : Nat} (hk : w.sees k = true) :
    v.sees k = true := by
  simp only [atLeast, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range, Bool.not_eq_true'] at h
  obtain ⟨hmax, hxip⟩ := h
  have hnot : v.xip.contains k = false := by
    cases hc : v.xip.contains k
    · rfl
    · have := hxip k (by simpa using hc)
      rw [hk] at this
      cases this
  simp only [sees, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, Bool.not_eq_true'] at hk ⊢
  refine ⟨?_, Or.inr hnot⟩
  rcases hmax with hle | ⟨⟨hmin, -⟩, hall⟩
  · omega
  · rcases Nat.lt_or_ge k v.xmax with hlt | hge
    · exact hlt
    · have hk' := hall (k - v.xmax) (by omega)
      rw [show v.xmax + (k - v.xmax) = k by omega] at hk'
      rcases hk.2 with hlt | hc
      · omega
      · rw [hk'] at hc; cases hc

end Version

theorem Query.run_map {α β : Type} (f : α → β) (db : Db) :
    ∀ q : Query α, (f <$> q).run db = (q.run db).map f
  | .pure _ => rfl
  | .abort _ => rfl
  | .read r k => by
    show (Query.read r fun x => f <$> k x).run db = _
    simp only [Query.run]
    cases r.op.apply db with
    | error e => rfl
    | ok p => exact Query.run_map f db (k p.1)

/-- A query with its spans answers what the query answers, with the spans it reads. -/
theorem Query.run_withReads {α : Type} (db : Db) :
    ∀ q : Query α, q.withReads.run db = (q.run db).map fun a => (a, q.reads db)
  | .pure _ => rfl
  | .abort _ => rfl
  | .read r k => by
    simp only [Query.withReads, Query.run, Query.reads]
    cases h : r.op.apply db with
    | error e => rfl
    | ok p =>
      simp only
      rw [Query.run_map, Query.run_withReads db (k p.1)]
      cases (k p.1).run db <;> rfl

end Lanes.Db
