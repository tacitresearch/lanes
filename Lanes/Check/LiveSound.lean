/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Check.Live
public import Lanes.Check.LassoSound

/-! What `Check.systemLive` reports: a lasso over its nodes that `Lasso.check` accepted. -/

@[expose] public section

namespace Lanes.Check

variable {σ : Signature} {sys : System σ} {D : Type}

theorem systemLive_starved [σ.Inspect] [sys.Inspect] [BEq D] [Hashable D] {sc : Scenario σ D}
    {props : List (LeadsTo (World sys D))} {opts : Options (World sys D)} {owed : σ.In → Bool}
    {name : String} {x : Lasso (World sys D) (Event σ)}
    (h : (systemLive sys sc props opts (owed := owed)).failure = some (.starved name x)) :
    ∃ prop ∈ props, prop.name = name ∧ ∃ x' : Lasso (Node sys sc.env D) (Event σ),
      x = x'.map (·.world) ∧ x'.check (model sys sc) (obligations sc.env (owedInputs sc owed)) prop.toNode = true := by
  simp only [systemLive, ite_true, LiveReport.map, Option.map_eq_some_iff] at h
  obtain ⟨failure, hfailure, hmap⟩ := h
  cases failure with
  | unchecked _ => simp at hmap
  | unreached _ => simp at hmap
  | starved name' x' =>
    simp only [LiveFailure.starved.injEq] at hmap
    obtain ⟨rfl, rfl⟩ := hmap
    obtain ⟨prop', hprop', hname, hcheck⟩ := live_starved hfailure
    obtain ⟨prop, hprop, rfl⟩ := List.mem_map.mp hprop'
    exact ⟨prop, hprop, hname, x', rfl, hcheck⟩

/-- An input is owed where the driver offers it, `owed` selects it, and the system takes it. -/
theorem mem_owedInputs [Enum σ.Id] {sc : Scenario σ D} {owed : σ.In → Bool} {n : Node sys sc.env D}
    {o : Event σ} :
    o ∈ owedInputs sc owed n ↔ ∃ x d, o = .input x ∧ (x, d) ∈ sc.driver.inputs n.world.driver
      ∧ owed x = true ∧ (n.world.state.step sc.env (.input x)).isSome = true := by
  simp only [owedInputs, List.mem_filterMap, Prod.exists]
  constructor
  · rintro ⟨x, d, hmem, h⟩
    split at h
    · next hc =>
      simp only [Bool.and_eq_true] at hc
      exact ⟨x, d, (Option.some.inj h).symm, hmem, hc.1, hc.2⟩
    · cases h
  · rintro ⟨x, d, rfl, hmem, howed, hstep⟩
    exact ⟨x, d, hmem, by simp [howed, hstep]⟩

end Lanes.Check
