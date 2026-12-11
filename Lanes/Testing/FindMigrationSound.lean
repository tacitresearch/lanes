/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Testing.FindMigration


/-! A counterexample to a migration refutes its obligation, and a search that ended without one leaves none within its bounds. -/

@[expose] public section

namespace Lanes.Find.Migration

open Lanes.Db
open Lanes.Db.Sql

/-- **A counterexample is a real one**: the migration does not keep the invariants. -/
theorem Counterexample.refutes {m : Lanes.Db.Migration} {before after : List (Lanes.Db.Invariant Lanes.Db.Sql.State)}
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

theorem keyedRows_append (t : Table) : ∀ (as bs : List Row),
    keyedRows t (as ++ bs) = true →
    keyedRows t as = true ∧ keyedRows t bs = true ∧ ∀ a ∈ as, ∀ b ∈ bs, (!Group.clash t a b) = true
  | [], bs, h => ⟨rfl, h, fun _ ha => nomatch ha⟩
  | a :: as, bs, h => by
    simp only [List.cons_append, keyedRows, Bool.and_eq_true, List.all_append, List.all_eq_true] at h
    obtain ⟨⟨has, hbs⟩, hrest⟩ := h
    obtain ⟨hka, hkb, hcross⟩ := keyedRows_append t as bs hrest
    refine ⟨by simp only [keyedRows, hka, Bool.and_true, List.all_eq_true]; exact has, hkb, fun x hx y hy => ?_⟩
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hbs y hy
    · exact hcross x hx y hy

theorem exploreTable_over (g : Group) (cont : List Row → Nat → p.Found → p.Found)
    (cs : List Cell) (chosen : List Row) (rem : Nat) {t : p.Found} (h : t.over = true) :
    (p.exploreTable g cont cs chosen rem t).over = true := by
  cases rem with
  | zero => simp [exploreTable, h]
  | succ rem' => cases cs <;> simp [exploreTable, h]

theorem over_of_exploreTable (g : Group) (cont : List Row → Nat → p.Found → p.Found)
    (cs : List Cell) (chosen : List Row) (rem : Nat) {t : p.Found}
    (h : (p.exploreTable g cont cs chosen rem t).over = false) : t.over = false := by
  cases ht : t.over with
  | false => rfl
  | true => rw [p.exploreTable_over g cont cs chosen rem ht] at h; cases h

theorem exploreTable_all (g : Group) (cont : List Row → Nat → p.Found → p.Found)
    (cs : List Cell) (chosen : List Row) (rem : Nat) (t : p.Found)
    (h : (p.exploreTable g cont cs chosen rem t).over = false)
    {xs : List Row} (hsub : List.Sublist xs (cs.map (·.row))) (hlen : xs.length ≤ rem)
    (hkey : p.keyed = true → keyedRows g.table (chosen.reverse ++ xs) = true) :
    ∃ t', (cont (chosen.reverse ++ xs) (rem - xs.length) t').over = false := by
  induction cs generalizing chosen rem t xs with
  | nil =>
    cases hsub
    have ht := p.over_of_exploreTable g cont [] chosen rem h
    cases rem with
    | zero =>
      simp only [exploreTable, ht, Bool.false_eq_true, ↓reduceIte] at h
      exact ⟨t, by simpa using h⟩
    | succ rem' =>
      simp only [exploreTable, ht, Bool.false_eq_true, ↓reduceIte] at h
      exact ⟨t, by simpa using h⟩
  | cons c cs ih =>
    have ht := p.over_of_exploreTable g cont (c :: cs) chosen rem h
    cases rem with
    | zero =>
      cases xs with
      | nil =>
        simp only [exploreTable, ht, Bool.false_eq_true, ↓reduceIte] at h
        exact ⟨t, by simpa using h⟩
      | cons _ _ => simp at hlen
    | succ rem' =>
      simp only [exploreTable, ht, Bool.false_eq_true, ↓reduceIte] at h
      cases h1 : (p.exploreTable g cont cs chosen (rem' + 1) t).over with
      | true => simp [h1] at h
      | false =>
        simp only [h1, Bool.false_eq_true, ↓reduceIte] at h
        cases hsub with
        | cons _ hsub' =>
          exact ih chosen (rem' + 1) t h1 hsub' hlen hkey
        | cons_cons _ hsub' =>
          rename_i xs'
          have hfit : (!p.keyed || chosen.all (!Group.clash g.table · c.row)) = true := by
            cases hp : p.keyed with
            | false => rfl
            | true =>
              simp only [Bool.not_true, Bool.false_or, List.all_eq_true]
              have hkr := (keyedRows_append g.table chosen.reverse (c.row :: xs') (hkey hp)).2.2
              intro r hr
              exact hkr r (List.mem_reverse.mpr hr) c.row List.mem_cons_self
          simp only [hfit, ↓reduceIte] at h
          have heq : (c.row :: chosen).reverse ++ xs' = chosen.reverse ++ (c.row :: xs') := by
            simp [List.reverse_cons, List.append_assoc]
          have hlen' : xs'.length ≤ rem' := by simpa using hlen
          have hres := ih (c.row :: chosen) rem' (p.exploreTable g cont cs chosen (rem' + 1) t) h hsub' hlen'
            (fun hp => heq ▸ hkey hp)
          rw [heq] at hres
          simpa [Nat.succ_sub_succ_eq_sub] using hres

theorem exploreTables_over (gs : List Group) (acc : List (List Row)) (rem : Nat) {t : p.Found}
    (h : t.over = true) : (p.exploreTables gs acc rem t).over = true := by
  cases gs with
  | nil => simp [exploreTables, leaf, h]
  | cons g gs => simp [exploreTables, h]

theorem over_of_exploreTables (gs : List Group) (acc : List (List Row)) (rem : Nat) {t : p.Found}
    (h : (p.exploreTables gs acc rem t).over = false) : t.over = false := by
  cases ht : t.over with
  | false => rfl
  | true => rw [p.exploreTables_over gs acc rem ht] at h; cases h

theorem exploreTables_all (gs : List Group) (acc : List (List Row)) (rem : Nat) (t : p.Found)
    (h : (p.exploreTables gs acc rem t).over = false)
    {sel : List (List Row)} (hlen : sel.length = gs.length)
    (hsub : ∀ x ∈ sel.zip (gs.map fun g => g.cells.map (·.row)), List.Sublist x.1 x.2)
    (hsize : (sel.map (·.length)).sum ≤ rem)
    (hkey : p.keyed = true → ∀ x ∈ gs.zip sel, keyedRows x.1.table x.2 = true) :
    ∃ t', (p.leaf t' (acc.reverse ++ sel)).over = false := by
  induction gs generalizing acc rem t sel with
  | nil =>
    cases sel with
    | nil => exact ⟨t, by simpa [exploreTables] using h⟩
    | cons _ _ => simp at hlen
  | cons g gs ih =>
    cases sel with
    | nil => simp at hlen
    | cons chosen rest =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      simp only [List.map_cons, List.zip_cons_cons, List.mem_cons, forall_eq_or_imp] at hsub
      simp only [List.map_cons, List.sum_cons] at hsize
      have ht := p.over_of_exploreTables (g :: gs) acc rem h
      simp only [exploreTables, ht, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨t₁, ht₁⟩ := p.exploreTable_all g _ g.cells [] rem t h hsub.1 (by omega)
        (fun hp => by simpa using hkey hp (g, chosen) (by simp))
      simp only [List.reverse_nil, List.nil_append] at ht₁
      obtain ⟨t₂, ht₂⟩ := ih (chosen :: acc) (rem - chosen.length) t₁ ht₁ hlen hsub.2 (by omega)
        (fun hp x hx => hkey hp x (List.mem_cons_of_mem _ hx))
      have heq : (chosen :: acc).reverse ++ rest = acc.reverse ++ (chosen :: rest) := by
        simp [List.reverse_cons, List.append_assoc]
      exact ⟨t₂, heq ▸ ht₂⟩

/-- **None within these bounds means none exists within them.** A search for a migration that
found no counterexample and did not stop: every database made of a sublist of each table's
candidate rows, at most `rows_max` rows in all, whose keys are keys when `keyed`, that the old
invariants hold of, the migration makes one the new invariants hold of. -/
theorem search_none (hfound : p.search.found = none) (hstop : p.search.stopped = false)
    {sel : List (List Row)} (hlen : sel.length = p.candidates.length)
    (hsub : ∀ x ∈ sel.zip p.candidates, List.Sublist x.1 x.2) (hsize : (sel.map (·.length)).sum ≤ p.rows_max) (hk : p.keyedSel sel = true)
    (hb : All p.before (p.dbOf sel)) : All p.after (p.migration.apply (p.dbOf sel)) := by
  have h : p.search.over = false := by simp [Tally.over, hfound, hstop]
  have hlen' : sel.length = p.tables.length := by simpa [candidates] using hlen
  have hkey : p.keyed = true → ∀ x ∈ p.tables.zip sel, keyedRows x.1.table x.2 = true := by
    intro hp x hx
    simp only [keyedSel, hp, Bool.not_true, Bool.false_or, List.all_eq_true] at hk
    exact hk x hx
  obtain ⟨t, ht⟩ := p.exploreTables_all p.tables [] p.rows_max p.start h hlen' hsub hsize hkey
  simp only [List.reverse_nil, List.nil_append] at ht
  exact p.leaf_keeps ht hk hb

end Problem

end Lanes.Find.Migration
