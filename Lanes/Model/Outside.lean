/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Model.Spec

/-! Signature-free outside environment models over `List (Out ⊕ In)` traces. -/

@[expose] public section

namespace Lanes.Model

/-- What the outside world may do: given state `D`, which inputs `In` it may send and how it
observes outputs `Out`. -/
structure Outside (In Out D : Type) where
  init : D
  allow : D → In → Option D
  observe : D → Out → D := fun d _ => d

namespace Outside

variable {In Out D I₁ I₂ O₁ O₂ D₁ D₂ : Type}

/-- Allows any input at any time without tracking state. -/
def any (In Out : Type) : Outside In Out Unit where
  init := ()
  allow _ _ := some ()

/-- Records every input sent so far, latest first. -/
def heard (In Out : Type) : Outside In Out (List In) where
  init := []
  allow xs x := some (x :: xs)

/-- Advance the outside on one visible trace item (`inl` = output observed, `inr` = input sent). -/
def see (o : Outside In Out D) (d : D) : Out ⊕ In → Option D
  | .inl y => some (o.observe d y)
  | .inr x => o.allow d x

/-- State of `o` after `tr`, or `none` if an input in `tr` was disallowed. -/
def after (o : Outside In Out D) (tr : List (Out ⊕ In)) : Option D :=
  tr.foldlM o.see o.init

/-- Executable check that `o` accepts every input in `tr`. -/
def allows (o : Outside In Out D) (tr : List (Out ⊕ In)) : Bool :=
  (o.after tr).isSome

/-- Proposition that `o` accepts `tr`. -/
def accepts (o : Outside In Out D) (tr : List (Out ⊕ In)) : Prop :=
  ∃ d, o.after tr = some d

theorem allows_eq_true_iff_accepts (o : Outside In Out D) (tr : List (Out ⊕ In)) :
    o.allows tr = true ↔ o.accepts tr := by
  simp [allows, accepts, Option.isSome_iff_exists]

@[simp] theorem after_nil (o : Outside In Out D) : o.after [] = some o.init := rfl

theorem after_snoc (o : Outside In Out D) (tr : List (Out ⊕ In)) (item : Out ⊕ In) :
    o.after (tr ++ [item]) = (o.after tr).bind (o.see · item) := by
  simp only [after, List.foldlM_append, List.foldlM_cons, List.foldlM_nil]
  cases List.foldlM o.see o.init tr with
  | none => rfl
  | some d => cases h : o.see d item <;> simp [h, bind, Option.bind]

theorem after_induction (o : Outside In Out D) {P : List (Out ⊕ In) → D → Prop}
    (init : P [] o.init)
    (step : ∀ tr d item d', P tr d → o.see d item = some d' → P (tr ++ [item]) d')
    {tr : List (Out ⊕ In)} {d : D} (h : o.after tr = some d) : P tr d := by
  suffices h' : ∀ (rest pre : List (Out ⊕ In)) (d₀ : D), P pre d₀ →
      rest.foldlM o.see d₀ = some d → P (pre ++ rest) d from h' tr [] _ init h
  intro rest
  induction rest with
  | nil =>
    intro pre d₀ hP hfold
    simp only [List.foldlM_nil, pure, Option.some.injEq] at hfold
    simpa [← hfold] using hP
  | cons item rest ih =>
    intro pre d₀ hP hfold
    simp only [List.foldlM_cons, bind, Option.bind] at hfold
    cases hsee : o.see d₀ item with
    | none => simp [hsee] at hfold
    | some d₁ =>
      simp only [hsee] at hfold
      simpa using ih (pre ++ [item]) d₁ (step pre d₀ item d₁ hP hsee) hfold

theorem after_invariant (o : Outside In Out D) (good : Out → Prop) (P : D → Prop)
    (init : P o.init)
    (allow : ∀ d x d', P d → o.allow d x = some d' → P d')
    (observe : ∀ d y, P d → good y → P (o.observe d y))
    {tr : List (Out ⊕ In)} (hgood : ∀ y, Sum.inl y ∈ tr → good y)
    {d : D} (h : o.after tr = some d) : P d := by
  have := o.after_induction (P := fun tr d => (∀ y, Sum.inl y ∈ tr → good y) → P d)
    (fun _ => init)
    (fun tr d item d' ih hsee hgood => by
      have hd := ih fun y hy => hgood y (List.mem_append_left _ hy)
      cases item with
      | inl y =>
        simp only [see, Option.some.injEq] at hsee
        exact hsee ▸ observe d y hd (hgood y (by simp))
      | inr x => exact allow d x d' hd hsee) h
  exact this hgood

/-! ### Composing two outside environments on disjoint inputs and outputs -/

/-- Compose two outside environments on disjoint input and output types. -/
def both (a : Outside I₁ O₁ D₁) (b : Outside I₂ O₂ D₂) :
    Outside (I₁ ⊕ I₂) (O₁ ⊕ O₂) (D₁ × D₂) where
  init := (a.init, b.init)
  allow d
    | .inl x => (a.allow d.1 x).map (·, d.2)
    | .inr y => (b.allow d.2 y).map (d.1, ·)
  observe d
    | .inl y => (a.observe d.1 y, d.2)
    | .inr z => (d.1, b.observe d.2 z)

/-- Project a combined trace to the left environment's trace. -/
def traceFst (tr : List ((O₁ ⊕ O₂) ⊕ (I₁ ⊕ I₂))) : List (O₁ ⊕ I₁) :=
  tr.filterMap fun
    | .inl (.inl y) => some (.inl y)
    | .inr (.inl x) => some (.inr x)
    | .inl (.inr _) | .inr (.inr _) => none

/-- Project a combined trace to the right environment's trace. -/
def traceSnd (tr : List ((O₁ ⊕ O₂) ⊕ (I₁ ⊕ I₂))) : List (O₂ ⊕ I₂) :=
  tr.filterMap fun
    | .inl (.inr z) => some (.inl z)
    | .inr (.inr y) => some (.inr y)
    | .inl (.inl _) | .inr (.inl _) => none

private theorem foldlM_both_iff (a : Outside I₁ O₁ D₁) (b : Outside I₂ O₂ D₂) :
    ∀ (tr : List ((O₁ ⊕ O₂) ⊕ (I₁ ⊕ I₂))) (d₁ : D₁) (d₂ : D₂) (d₁' : D₁) (d₂' : D₂),
      tr.foldlM (a.both b).see (d₁, d₂) = some (d₁', d₂') ↔
        (traceFst tr).foldlM a.see d₁ = some d₁' ∧ (traceSnd tr).foldlM b.see d₂ = some d₂'
  | [], d₁, d₂, d₁', d₂' => by simp [traceFst, traceSnd, pure]
  | item :: rest, d₁, d₂, d₁', d₂' => by
    cases item with
    | inl out =>
      cases out with
      | inl y =>
        simpa [traceFst, traceSnd, see, both, bind, Option.bind] using
          foldlM_both_iff a b rest (a.observe d₁ y) d₂ d₁' d₂'
      | inr z =>
        simpa [traceFst, traceSnd, see, both, bind, Option.bind] using
          foldlM_both_iff a b rest d₁ (b.observe d₂ z) d₁' d₂'
    | inr inp =>
      cases inp with
      | inl x =>
        simp only [List.foldlM_cons, bind, Option.bind]
        have hfst : traceFst (.inr (.inl x) :: rest) = .inr x :: traceFst rest := rfl
        have hsnd : traceSnd (.inr (.inl x) :: rest) = traceSnd rest := rfl
        rw [hfst, hsnd, List.foldlM_cons]
        simp only [see, both, bind, Option.bind]
        cases h : a.allow d₁ x with
        | none => simp
        | some d₁'' => simpa [both] using foldlM_both_iff a b rest d₁'' d₂ d₁' d₂'
      | inr y =>
        simp only [List.foldlM_cons, bind, Option.bind]
        have hfst : traceFst (.inr (.inr y) :: rest) = traceFst rest := rfl
        have hsnd : traceSnd (.inr (.inr y) :: rest) = .inr y :: traceSnd rest := rfl
        rw [hfst, hsnd, List.foldlM_cons]
        simp only [see, both, bind, Option.bind]
        cases h : b.allow d₂ y with
        | none => simp
        | some d₂'' => simpa [both] using foldlM_both_iff a b rest d₁ d₂'' d₁' d₂'

theorem after_both_iff (a : Outside I₁ O₁ D₁) (b : Outside I₂ O₂ D₂)
    (tr : List ((O₁ ⊕ O₂) ⊕ (I₁ ⊕ I₂))) (d₁ : D₁) (d₂ : D₂) :
    (a.both b).after tr = some (d₁, d₂) ↔
      a.after (traceFst tr) = some d₁ ∧ b.after (traceSnd tr) = some d₂ :=
  foldlM_both_iff a b tr a.init b.init d₁ d₂

theorem accepts_both_iff (a : Outside I₁ O₁ D₁) (b : Outside I₂ O₂ D₂)
    (tr : List ((O₁ ⊕ O₂) ⊕ (I₁ ⊕ I₂))) :
    (a.both b).accepts tr ↔ a.accepts (traceFst tr) ∧ b.accepts (traceSnd tr) := by
  constructor
  · rintro ⟨⟨d₁, d₂⟩, h⟩
    obtain ⟨ha, hb⟩ := (after_both_iff a b tr d₁ d₂).mp h
    exact ⟨⟨d₁, ha⟩, ⟨d₂, hb⟩⟩
  · rintro ⟨⟨d₁, ha⟩, ⟨d₂, hb⟩⟩
    exact ⟨(d₁, d₂), (after_both_iff a b tr d₁ d₂).mpr ⟨ha, hb⟩⟩

end Outside

end Lanes.Model
