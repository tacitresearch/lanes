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

/-- Every input is offered by `inputs` in every world. -/
def CompleteInputs (inputs : World S In Out → List In) : Prop :=
  ∀ w x, x ∈ inputs w

/-- Every input allowed by `o` in state `d` appears in `samples d`. -/
def CompleteSamples (o : Outside In Out D) (samples : D → List In) : Prop :=
  ∀ d x, (o.allow d x).isSome → x ∈ samples d

private theorem mem_enabledEvents_of_stepWorld [DecidableEq In] [DecidableEq Out]
    {p : Process S In Out} {cfg : FaultConfig} {inputs : World S In Out → List In}
    {w w' : World S In Out} {ev : Event In Out}
    (hstep : p.stepWorld cfg w ev = some w')
    (hin : ∀ x, ev = .input x → x ∈ inputs w) :
    ev ∈ enabledEvents cfg inputs w := by
  unfold enabledEvents
  cases ev with
  | input x =>
    simp only [stepWorld] at hstep
    split at hstep
    · next hcap =>
      have hx : x ∈ inputs w := hin x rfl
      simp [hcap, hx]
    · cases hstep
  | deliver x =>
    simp only [stepWorld] at hstep
    cases hup : w.up with
    | false => simp [hup] at hstep
    | true =>
      simp only [hup, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hstep ⊢
      cases hre : cfg.mayReorder with
      | true =>
        simp only [hre, ↓reduceIte] at hstep ⊢
        split at hstep
        · next hmem => simp [hmem]
        · simp at hstep
      | false =>
        simp only [hre, Bool.false_eq_true, ↓reduceIte] at hstep ⊢
        cases hbox : w.inbox with
        | nil => simp [hbox] at hstep
        | cons y rest =>
          simp only [hbox] at hstep ⊢
          split at hstep
          · next heq =>
            have hxy : y = x := by simpa using heq
            subst hxy; simp
          · simp at hstep
  | output y =>
    simp only [stepWorld] at hstep
    cases hout : w.outbox with
    | nil => simp [hout] at hstep
    | cons z rest =>
      simp only [hout] at hstep ⊢
      split at hstep
      · next heq =>
        have hzy : z = y := by simpa using heq
        subst hzy; simp
      · simp at hstep
  | crash =>
    simp only [stepWorld] at hstep
    split at hstep
    · next hc => simp [hc]
    · cases hstep
  | restart =>
    simp only [stepWorld] at hstep
    split at hstep
    · next hu => simp [hu]
    · cases hstep

theorem model_next_of_tr [DecidableEq In] [DecidableEq Out]
    {p : Process S In Out} {cfg : FaultConfig} {inputs : World S In Out → List In}
    {w w' : World S In Out} {ev : Event In Out}
    (htr : (p.spec cfg).Tr w ev w') (hcomp : CompleteInputs inputs) :
    (ev, w') ∈ (p.model cfg inputs).next w := by
  simp only [model, List.mem_filterMap, Option.map_eq_some_iff, Prod.mk.injEq]
  exact ⟨ev, mem_enabledEvents_of_stepWorld htr (fun x _ => hcomp w x), w', htr, rfl, rfl⟩

theorem withOutsideModel_next_of_tr [DecidableEq In] [DecidableEq Out]
    {p : Process S In Out} {o : Outside In Out D} {cfg : FaultConfig} {samples : D → List In}
    {wd wd' : World S In Out × D} {ev : Event In Out}
    (htr : (p.withOutside o cfg).Tr wd ev wd') (hcomp : CompleteSamples o samples) :
    (ev, wd') ∈ (p.withOutsideModel o cfg samples).next wd := by
  rcases wd with ⟨w, d⟩
  rcases wd' with ⟨w', d'⟩
  rcases htr with ⟨hstep, hsee⟩
  have hev : ev ∈ enabledEvents cfg (fun _ => samples d) w := by
    apply mem_enabledEvents_of_stepWorld hstep
    intro x heq
    subst heq
    simp only [Outside.seeEvent] at hsee
    exact hcomp d x (by simp [hsee])
  simp only [withOutsideModel, List.mem_filterMap]
  exact ⟨ev, hev, by simp [hstep, hsee]⟩

/-- Completeness of `Process.model`: when `inputs` covers every input, `Process.spec` refines the
executable `Check.Model`. -/
theorem spec_refines_model [DecidableEq In] [DecidableEq Out]
    (p : Process S In Out) (cfg : FaultConfig) (inputs : World S In Out → List In)
    (hcomp : CompleteInputs inputs) :
    Refines (p.spec cfg) (p.model cfg inputs).toSpec Eq where
  init w hw := by
    simp only [spec] at hw
    exact ⟨w, by simp [Lanes.Check.Model.toSpec, model, hw], rfl⟩
  step w _ ev w' hR htr := by
    subst hR
    exact ⟨[ev], w', .single (model_next_of_tr htr hcomp), rfl⟩

/-- Completeness of `Process.withOutsideModel`: when `samples` covers every input allowed by `o`,
`Process.withOutside` refines the executable `Check.Model`. -/
theorem withOutside_refines_model [DecidableEq In] [DecidableEq Out]
    (p : Process S In Out) (o : Outside In Out D) (cfg : FaultConfig) (samples : D → List In)
    (hcomp : CompleteSamples o samples) :
    Refines (p.withOutside o cfg) (p.withOutsideModel o cfg samples).toSpec Eq where
  init wd h := by
    simp only [withOutside] at h
    exact ⟨wd, by simp [Lanes.Check.Model.toSpec, withOutsideModel, h], rfl⟩
  step wd _ ev wd' hR htr := by
    subst hR
    exact ⟨[ev], wd', .single (withOutsideModel_next_of_tr htr hcomp), rfl⟩

/-- Every invariant of the executable `Process.withOutsideModel` lifts to `Process.withOutside` when
`samples` covers every input allowed by `o`. -/
theorem withOutside_invariant_of_model [DecidableEq In] [DecidableEq Out]
    {p : Process S In Out} {o : Outside In Out D} {cfg : FaultConfig} {samples : D → List In}
    {P : World S In Out × D → Prop}
    (hcomp : CompleteSamples o samples)
    (hinv : (p.withOutsideModel o cfg samples).toSpec.Invariant P) :
    (p.withOutside o cfg).Invariant P := by
  have h := (withOutside_refines_model p o cfg samples hcomp).preserves_invariant hinv
  intro wd hreach
  obtain ⟨_, hEq, hP⟩ := h wd hreach
  exact hEq ▸ hP

/-- End-to-end checker soundness for `Process.withOutside`: a complete unconstrained `Check.search`
PASS under `CompleteSamples` proves the `always` property as an invariant of `p.withOutside o cfg`. -/
theorem withOutside_invariant_of_search [DecidableEq S] [DecidableEq In] [DecidableEq Out]
    [DecidableEq D] [Hashable S] [Hashable In] [Hashable Out] [Hashable D]
    {p : Process S In Out} {o : Outside In Out D} {cfg : FaultConfig} {samples : D → List In}
    {props : List (Lanes.Check.Property (World S In Out × D))}
    {opts : Lanes.Check.Options (World S In Out × D)}
    {labelName : Event In Out → String} {actions : List String}
    (hcomp : CompleteSamples o samples)
    (hunc : ∀ wd, opts.constraint wd = true)
    (hok : (letI : BEq (World S In Out × D) := instBEqOfDecidableEq
      Lanes.Check.search (p.withOutsideModel o cfg samples) props opts labelName actions).ok = true)
    {name : String} {prop : World S In Out × D → Bool}
    (hp : .always name prop ∈ props) :
    (p.withOutside o cfg).Invariant (fun wd => prop wd = true) := by
  letI : BEq (World S In Out × D) := instBEqOfDecidableEq
  have hspec := Lanes.Check.search_ok_spec_invariant hok hp
  have href : Refines (p.withOutsideModel o cfg samples).toSpec
      ((p.withOutsideModel o cfg samples).constrainedSpec opts.constraint) Eq :=
    { init := fun wd hw => ⟨wd, ⟨hw, hunc wd⟩, rfl⟩
      step := fun wd _ ev wd' hR htr => by
        subst hR
        exact ⟨[ev], wd', .single ⟨htr, hunc wd'⟩, rfl⟩ }
  have hinv : (p.withOutsideModel o cfg samples).toSpec.Invariant (fun wd => prop wd = true) := by
    have h := href.preserves_invariant hspec
    intro wd hreach
    obtain ⟨_, hEq, hP⟩ := h wd hreach
    exact hEq ▸ hP
  exact withOutside_invariant_of_model hcomp hinv

end Lanes.Model.Process
