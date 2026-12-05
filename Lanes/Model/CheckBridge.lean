/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Model.Outside
public import Lanes.Check.SearchSound
public import Lanes.Check.LassoSound

/-! Soundness bridge from executable `Check.Model` to `Lanes.Model.Spec`. -/

@[expose] public section

namespace Lanes.Check

variable {S L O : Type}

/-- View an executable `Check.Model` as a `Lanes.Model.Spec`. -/
def Model.toSpec (m : Model S L) : Lanes.Model.Spec S L where
  init s := s ∈ m.init
  Tr s l s' := (l, s') ∈ m.next s

/-- View an executable `Check.Model` restricted to a state constraint as a `Lanes.Model.Spec`. -/
def Model.toSpecWith (m : Model S L) (constraint : S → Bool) : Lanes.Model.Spec S L where
  init s := s ∈ m.init ∧ constraint s = true
  Tr s l s' := (l, s') ∈ m.next s ∧ constraint s' = true

/-- Constrained reachability of `Check.Model` coincides with `Spec.Reachable` of `toSpecWith`. -/
theorem Model.reachable_iff_toSpecWith (m : Model S L) (constraint : S → Bool) (s : S) :
    m.Reachable constraint s ↔ (m.toSpecWith constraint).Reachable s := by
  constructor
  · intro h
    induction h with
    | init hinit hc => exact .init ⟨hinit, hc⟩
    | step _ hnext hc ih => exact ih.step ⟨hnext, hc⟩
  · rintro ⟨s₀, ls, ⟨hinit, hc₀⟩, hmtr⟩
    have hr : m.Reachable constraint s₀ := .init hinit hc₀
    clear hinit hc₀
    induction hmtr with
    | refl => exact hr
    | step htr _ ih => exact ih (.step hr htr.1 htr.2)

/-- Unconstrained reachability of `Check.Model` coincides with `Spec.Reachable` of `toSpec`. -/
theorem Model.reachable_iff_toSpec (m : Model S L) (s : S) :
    m.Reachable (fun _ => true) s ↔ m.toSpec.Reachable s := by
  rw [Model.reachable_iff_toSpecWith]
  constructor
  · rintro ⟨s₀, ls, hinit, hmtr⟩
    refine ⟨s₀, ls, hinit.1, ?_⟩
    clear hinit
    induction hmtr with
    | refl => exact .refl
    | step htr _ ih => exact .step htr.1 ih
  · rintro ⟨s₀, ls, hinit, hmtr⟩
    refine ⟨s₀, ls, ⟨hinit, rfl⟩, ?_⟩
    clear hinit
    induction hmtr with
    | refl => exact .refl
    | step htr _ ih => exact .step ⟨htr, rfl⟩ ih

/-- The constrained spec refines the unconstrained spec identically. -/
theorem Model.toSpecWith_refines_toSpec (m : Model S L) (constraint : S → Bool) :
    Lanes.Model.Refines (m.toSpecWith constraint) m.toSpec Eq where
  init s hs := ⟨s, hs.1, rfl⟩
  step _ _ l s' hR htr := by subst hR; exact ⟨[l], s', .single htr.1, rfl⟩

/-- Valid model step lists correspond to multi-step transitions of `toSpec`. -/
theorem Model.steps_mtr {m : Model S L} :
    ∀ {s : S} {steps : List (L × S)}, m.Steps s steps →
      m.toSpec.MTr s (steps.map (·.1)) ((steps.getLast?.map (·.2)).getD s)
  | _, [], _ => .refl
  | s, (l, s') :: rest, ⟨hstep, hrest⟩ => by
    have ih := Model.steps_mtr hrest
    cases rest with
    | nil => exact .single hstep
    | cons hd tl =>
      have hlast : (((l, s') :: hd :: tl).getLast?.map (·.2)).getD s =
          (((hd :: tl).getLast?.map (·.2)).getD s') := by
        simp [List.getLast?_cons_cons, List.getLast?_eq_some_getLast (List.cons_ne_nil hd tl)]
      rw [hlast]
      exact .step hstep ih

/-- Every valid trace ends in a state reachable in `m.toSpec`. -/
theorem Trace.Valid.reachable_toSpec {m : Model S L} {t : Trace S L} (h : t.Valid m) :
    m.toSpec.Reachable t.last := by
  refine ⟨t.init, t.labels, h.1, ?_⟩
  have hmtr := Model.steps_mtr h.2
  have hlast : ((t.steps.getLast?.map (·.2)).getD t.init) = t.last := by
    unfold Trace.last
    cases t.steps.getLast? <;> rfl
  rwa [hlast] at hmtr

/-- Complete `Check.search` soundness restated as a `Lanes.Model.Spec.Invariant`. -/
theorem search_sound_toSpec [BEq S] [LawfulBEq S] [Hashable S]
    {m : Model S L} {props : List (Property S)} {opts : Options S}
    {labelName : L → String} {actions : List String}
    (hfailure : (search m props opts labelName actions).failure = none)
    (hcomplete : (search m props opts labelName actions).complete = true)
    {name : String} {p : S → Bool} (hp : .always name p ∈ props) :
    (m.toSpecWith opts.constraint).Invariant (fun s => p s = true) :=
  fun s hs =>
    search_sound_of_lawful hfailure hcomplete hp ((m.reachable_iff_toSpecWith opts.constraint s).mpr hs)

/-- Convert a `Check.Model.Run` to a `Lanes.Model.Run` of `m.toSpec`. -/
def Model.Run.toSpecRun {m : Model S L} (r : m.Run) : Lanes.Model.Run m.toSpec where
  state := r.state
  label := r.label
  init := r.init
  step := r.step

/-- Convert a `Lanes.Model.Run` of `m.toSpec` back to a `Check.Model.Run`. -/
def Model.Run.ofSpecRun {m : Model S L} (r : Lanes.Model.Run m.toSpec) : m.Run where
  state := r.state
  label := r.label
  init := r.init
  step := r.step

/-- Without restarts, `Check.Model.Run.Fair` coincides with `Lanes.Model.FairRun` on `toSpec`. -/
theorem Model.Run.fair_iff_toSpec {m : Model S L} {f : Fairness S L O}
    (hno : ∀ s l o, f.restarts s l o = false) (r : m.Run) :
    r.Fair f ↔
      Lanes.Model.FairRun m.toSpec (fun s o => o ∈ f.due s) (fun l o => f.takes l o = true)
        r.toSpecRun := by
  simp only [Model.Run.Fair, Lanes.Model.FairRun, Model.Run.toSpecRun, hno, implies_true, and_true]

end Lanes.Check

namespace Lanes.Model.Process

variable {S In Out D : Type}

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
