/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Model.Outside

/-!
# What the outside may do

Signature-free outside environment models re-exported from `Lanes.Model.Outside`, plus same-interface
composition (`combine`) and process run induction (`run_induction`) over `List (Out ⊕ In)` traces.
-/

@[expose] public section

namespace Lanes.Model.Outside

variable {In Out D E : Type}

/-- Two outsides on the same `In`/`Out` interface, partitioned by `first : In → Bool` on inputs
while both observe every output. -/
def combine (a : Outside In Out D) (b : Outside In Out E) (first : In → Bool) :
    Outside In Out (D × E) where
  init := (a.init, b.init)
  allow d x := if first x then (a.allow d.1 x).map (·, d.2) else (b.allow d.2 x).map (d.1, ·)
  observe d out := (a.observe d.1 out, b.observe d.2 out)

/-- Trace items visible to the left (`left = true`) or right (`left = false`) component of
`combine`. -/
def mine (first : In → Bool) (left : Bool) : Out ⊕ In → Bool
  | .inr x => first x == left
  | .inl _ => true

/-- Each component of `combine` remembers what it would alone after the trace items it sees. -/
theorem after_combine (a : Outside In Out D) (b : Outside In Out E) (first : In → Bool)
    {tr : List (Out ⊕ In)} {d : D × E} (h : (a.combine b first).after tr = some d) :
    a.after (tr.filter (mine first true)) = some d.1 ∧
      b.after (tr.filter (mine first false)) = some d.2 := by
  refine (a.combine b first).after_induction (P := fun tr d =>
      a.after (tr.filter (mine first true)) = some d.1 ∧
        b.after (tr.filter (mine first false)) = some d.2) ⟨rfl, rfl⟩ ?_ h
  intro tr d item d' ⟨ha, hb⟩ hsee
  cases item with
  | inr x =>
    simp only [see, combine] at hsee
    by_cases hx : first x = true
    · simp only [hx, ↓reduceIte, Option.map_eq_some_iff] at hsee
      obtain ⟨d₁, hd₁, rfl⟩ := hsee
      simp [List.filter_append, List.filter_nil, mine, hx, after_snoc, ha, hb, see, hd₁]
    · simp only [hx, Bool.false_eq_true, ↓reduceIte, Option.map_eq_some_iff] at hsee
      obtain ⟨d₂, hd₂, rfl⟩ := hsee
      simp [List.filter_append, List.filter_nil, mine, hx, after_snoc, ha, hb, see, hd₂]
  | inl out =>
    simp only [see, combine, Option.some.injEq] at hsee
    subst hsee
    simp [List.filter_append, List.filter_cons, List.filter_nil, mine, after_snoc, ha, hb, see]

end Lanes.Model.Outside

namespace Lanes

export Lanes.Model (Outside)

namespace Outside

export Lanes.Model.Outside (any heard see after allows accepts both combine mine
  after_nil after_snoc after_induction after_invariant after_combine)

theorem after_both {In Out D E : Type} (a : Outside In Out D) (b : Outside In Out E)
    (first : In → Bool) {tr : List (Out ⊕ In)} {d : D × E}
    (h : (a.combine b first).after tr = some d) :
    a.after (tr.filter (mine first true)) = some d.1 ∧
      b.after (tr.filter (mine first false)) = some d.2 :=
  Model.Outside.after_combine a b first h

end Outside

end Lanes
