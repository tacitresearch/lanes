/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Check.Live
public import Lanes.Semantics.FairRuns

/-! The obligations the lasso search checks (`Check.obligations`) are those of `System.Run.Fair`. -/

@[expose] public section

namespace Lanes.Check

variable {σ : Signature} {sys : System σ} {D : Type}

theorem obligations_due [σ.Inspect] {env : EnvModel σ} {inputs : Node sys env D → List (Event σ)}
    {n : Node sys env D} {o : Event σ} :
    o ∈ (obligations env inputs).due n
      ↔ (∃ ob : Obligation σ, ob.event = o ∧ ob.Due env n.world.state) ∨ o ∈ inputs n := by
  simp only [obligations, List.mem_append, List.mem_filter]
  constructor
  · rintro (⟨-, howed⟩ | hin)
    · left
      cases o with
      | deliver e => exact ⟨.deliver e, rfl, Obligation.due_iff_owed.mpr howed⟩
      | timeout i msg => exact ⟨.timeout i msg, rfl, Obligation.due_iff_owed.mpr howed⟩
      | start i => exact ⟨.start i, rfl, Obligation.due_iff_owed.mpr howed⟩
      | output out => exact ⟨.output out, rfl, Obligation.due_iff_owed.mpr howed⟩
      | input _ | duplicate _ | drop _ | crash _ | restart | tick _ => simp [SysState.owed] at howed
    · exact Or.inr hin
  · rintro (⟨ob, rfl, hdue⟩ | hin)
    · left
      have howed := Obligation.due_iff_owed.mp hdue
      exact ⟨SysState.mem_maybeOwed howed fun i _ _ => Enum.complete i, howed⟩
    · exact Or.inr hin

theorem obligations_restarts [σ.Inspect] {env : EnvModel σ}
    {inputs : Node sys env D → List (Event σ)} {n : Node sys env D} {l o : Event σ} :
    (obligations env inputs).restarts n l o = true
      ↔ ∃ ob : Obligation σ, ob.event = o ∧ ob.Restarted n.world.state l := by
  simp only [obligations, List.contains_iff_mem]
  constructor
  · intro h
    obtain ⟨i, msg, rfl, -⟩ := SysState.actor?_of_mem_arms h
    exact ⟨.timeout i msg, rfl, Obligation.restarted_iff_mem_arms.mpr h⟩
  · rintro ⟨ob, rfl, h⟩
    exact Obligation.restarted_iff_mem_arms.mp h

theorem obligations_takes [σ.Inspect] {env : EnvModel σ}
    {inputs : Node sys env D → List (Event σ)} {l o : Event σ} :
    (obligations env inputs).takes l o = true ↔ l = o := by
  simp [obligations]

end Lanes.Check
