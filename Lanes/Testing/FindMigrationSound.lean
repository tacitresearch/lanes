/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Testing.FindMigration


/-! A counterexample to a migration refutes its obligation, and a search that ended without one leaves none within its bounds. -/

@[expose] public section

namespace Lanes.Find.Migration

open Db

/-- **A counterexample is a real one**: the migration does not keep the invariants. -/
theorem Counterexample.refutes {m : Db.Migration} {before after : List (Clause Db)}
    (e : Counterexample m before after) : ¬ m.Keeps (All before) (All after) :=
  fun hk => e.breaks (hk e.db e.holds)

theorem mem_choose {xs ys : List Row} (h : List.Sublist xs ys) {k : Nat} (hk : xs.length ≤ k) :
    xs ∈ choose ys k := by
  induction h generalizing k with
  | slnil => simp [choose]
  | cons r _ ih => exact List.mem_append_left _ (ih hk)
  | cons_cons r _ ih =>
    cases k with
    | zero => simp at hk
    | succ k =>
      exact List.mem_append_right _ (List.mem_map.mpr ⟨_, ih (by simpa using hk), rfl⟩)

theorem mem_selections {sel cands : List (List Row)} (hlen : sel.length = cands.length)
    (hsub : ∀ x ∈ sel.zip cands, List.Sublist x.1 x.2) {k : Nat}
    (hk : (sel.map (·.length)).sum ≤ k) : sel ∈ selections cands k := by
  induction cands generalizing sel k with
  | nil => cases sel with
    | nil => simp [selections]
    | cons _ _ => simp at hlen
  | cons rows rest ih =>
    cases sel with
    | nil => simp at hlen
    | cons chosen others =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      simp only [List.zip_cons_cons, List.mem_cons, forall_eq_or_imp] at hsub
      simp only [List.map_cons, List.sum_cons] at hk
      simp only [selections, List.mem_flatMap, List.mem_map]
      exact ⟨chosen, mem_choose hsub.1 (by omega), others, ih hlen hsub.2 (by omega), rfl⟩

namespace Problem

variable (p : Problem)

theorem leaf_over {t : p.Found} {sel : List (List Row)} (h : (p.leaf t sel).over = false) :
    t.over = false := by
  cases ht : t.over with
  | false => rfl
  | true => simp [leaf, ht] at h

theorem leaf_keeps {t : p.Found} {sel : List (List Row)} (h : (p.leaf t sel).over = false)
    (hk : p.keyedSel sel = true) (hb : All p.before (p.dbOf sel)) :
    All p.after (p.migration.apply (p.dbOf sel)) := by
  have ht := p.leaf_over h
  have ⟨hf, hst⟩ : t.found = none ∧ t.stopped = false := by simpa [Tally.over] using ht
  have hw : t.work < p.work_max := by
    apply Classical.byContradiction
    intro hw
    simp [leaf, hk, Tally.spend, hw, Tally.over, hf, hst] at h
  have hs : (t.spend p.work_max).over = false := by
    simpa [Tally.spend, hw, Tally.over] using ht
  simp only [leaf, ht, hk, Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte, hs, hb,
    ↓reduceDIte] at h
  split at h
  · assumption
  · simp [Tally.over] at h

/-- **None within these bounds means none exists within them.** A search for a migration that
found no counterexample and did not stop: every database made of a sublist of each table's
candidate rows, at most `rows_max` rows in all, whose keys are keys when `keyed`, that the old
clauses hold of, the migration makes one the new clauses hold of. -/
theorem search_none (hfound : p.search.found = none) (hstop : p.search.stopped = false)
    {sel : List (List Row)} (hlen : sel.length = p.candidates.length)
    (hsub : ∀ x ∈ sel.zip p.candidates, List.Sublist x.1 x.2) (hsize : (sel.map (·.length)).sum ≤ p.rows_max) (hk : p.keyedSel sel = true)
    (hb : All p.before (p.dbOf sel)) : All p.after (p.migration.apply (p.dbOf sel)) := by
  have h : p.search.over = false := by simp [Tally.over, hfound, hstop]
  unfold search at h
  split at h
  · simp [Tally.over] at h
  obtain ⟨-, hall⟩ := foldl_over (fun _ _ h => p.leaf_over h) h
  obtain ⟨t, ht⟩ := hall sel (mem_selections hlen hsub hsize)
  exact p.leaf_keeps ht hk hb

end Problem

end Lanes.Find.Migration
