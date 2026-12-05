/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Check.Bridge
public import Lanes.Check.SearchSound
public import Lanes.Check.FingerprintSound
public import Lanes.Check.LassoSound
public import Lanes.Check.DstSound

/-! Soundness bridge from `Process` executable `Check.Model`s to `Lanes.Model.Spec`. -/

@[expose] public section

namespace Lanes.Model.Process

variable {S In Out D : Type}

theorem model_tr_of_next [DecidableEq In] [DecidableEq Out]
    {p : Process S In Out} {cfg : FaultConfig} {inputs : World S In Out → List In}
    {w w' : World S In Out} {ev : Event In Out}
    (h : (ev, w') ∈ (p.model cfg inputs).next w) : (p.spec cfg).Tr w ev w' := by
  simp only [model, List.mem_filterMap, Option.map_eq_some_iff, Prod.mk.injEq] at h
  obtain ⟨ev', _, w'', hstep, rfl, rfl⟩ := h
  exact hstep

theorem withOutsideModel_tr_of_next [DecidableEq In] [DecidableEq Out]
    {p : Process S In Out} {o : Outside In Out D} {cfg : FaultConfig} {samples : D → List In}
    {wd wd' : World S In Out × D} {ev : Event In Out}
    (h : (ev, wd') ∈ (p.withOutsideModel o cfg samples).next wd) :
    (p.withOutside o cfg).Tr wd ev wd' := by
  rcases wd with ⟨w, d⟩
  simp only [withOutsideModel, List.mem_filterMap] at h
  obtain ⟨ev', _, hstep⟩ := h
  cases h₁ : p.stepWorld cfg w ev' <;> cases h₂ : o.seeEvent d ev' <;> simp [h₁, h₂] at hstep
  obtain ⟨rfl, rfl⟩ := hstep
  exact ⟨h₁, h₂⟩

/-- The executable `Check.Model` of a process refines `Process.spec`. -/
theorem model_refines_spec [DecidableEq In] [DecidableEq Out]
    (p : Process S In Out) (cfg : FaultConfig) (inputs : World S In Out → List In) :
    Refines (p.model cfg inputs).toSpec (p.spec cfg) Eq where
  init w hw := by
    simp only [Lanes.Check.Model.toSpec, model, List.mem_singleton] at hw
    exact ⟨w, hw, rfl⟩
  step w _ ev w' hR htr := by
    subst hR
    exact ⟨[ev], w', .single (model_tr_of_next htr), rfl⟩

/-- The executable `Check.Model` of `p` composed with `o` refines `Process.withOutside`. -/
theorem withOutsideModel_refines [DecidableEq In] [DecidableEq Out]
    (p : Process S In Out) (o : Outside In Out D) (cfg : FaultConfig) (samples : D → List In) :
    Refines (p.withOutsideModel o cfg samples).toSpec (p.withOutside o cfg) Eq where
  init wd h := by
    simp only [Lanes.Check.Model.toSpec, withOutsideModel, List.mem_singleton] at h
    exact ⟨wd, h, rfl⟩
  step wd _ ev wd' hR htr := by
    subst hR
    exact ⟨[ev], wd', .single (withOutsideModel_tr_of_next htr), rfl⟩

end Lanes.Model.Process
