/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Model.Process

/-! Signature-free outside environment models over `List (Out ⊕ In)` traces and process composition. -/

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

/-- Advance `o` on a `Process.Event`: inputs check `allow`, outputs call `observe`, internal
events leave `d` unchanged. -/
def seeEvent (o : Outside In Out D) (d : D) : Process.Event In Out → Option D
  | .input x => o.allow d x
  | .output y => some (o.observe d y)
  | .deliver _ | .crash | .restart => some d

end Outside

/-! ### Process composed with an Outside environment -/

namespace Process

variable {S In Out D : Type}

/-- Visible trace item of a process event, if any. -/
def Event.visible? : Event In Out → Option (Out ⊕ In)
  | .input x => some (.inr x)
  | .output y => some (.inl y)
  | .deliver _ | .crash | .restart => none

/-- Extract the visible `Out ⊕ In` trace from a list of process events. -/
def Event.trace (evs : List (Event In Out)) : List (Out ⊕ In) :=
  evs.filterMap Event.visible?

/-- Compose a process with an outside environment model under fault config `cfg`. -/
def withOutside [DecidableEq In] [DecidableEq Out]
    (p : Process S In Out) (o : Outside In Out D) (cfg : FaultConfig := {}) :
    Spec (World S In Out × D) (Event In Out) where
  init wd := wd = (World.init p, o.init)
  Tr wd ev wd' := p.stepWorld cfg wd.1 ev = some wd'.1 ∧ o.seeEvent wd.2 ev = some wd'.2

/-- Composing with an outside environment refines the unconstrained process spec. -/
theorem withOutside_refines_process [DecidableEq In] [DecidableEq Out]
    (p : Process S In Out) (o : Outside In Out D) (cfg : FaultConfig := {}) :
    Refines (p.withOutside o cfg) (p.spec cfg) (fun wd w => w = wd.1) where
  init wd h := by subst h; exact ⟨World.init p, rfl, rfl⟩
  step _ _ ev wd' hR htr := by subst hR; exact ⟨[ev], wd'.1, .single htr.1, rfl⟩

private theorem foldlM_see_of_withOutside [DecidableEq In] [DecidableEq Out]
    {p : Process S In Out} {o : Outside In Out D} {cfg : FaultConfig}
    {wd wd' : World S In Out × D} {evs : List (Event In Out)}
    (h : (p.withOutside o cfg).MTr wd evs wd') :
    (Event.trace evs).foldlM o.see wd.2 = some wd'.2 := by
  induction h with
  | refl => rfl
  | @step s₁ s₂ s₃ ev evs htr _ ih =>
    cases ev with
    | input x =>
      have h2 : o.allow s₁.2 x = some s₂.2 := htr.2
      have htr' : Event.trace (.input x :: evs) = .inr x :: Event.trace evs := rfl
      rw [htr', List.foldlM_cons]
      simpa [Outside.see, bind, Option.bind, h2] using ih
    | output y =>
      have h2 : o.observe s₁.2 y = s₂.2 := Option.some.inj htr.2
      have htr' : Event.trace (.output y :: evs) = .inl y :: Event.trace evs := rfl
      rw [htr', List.foldlM_cons]
      simpa [Outside.see, bind, Option.bind, h2] using ih
    | deliver x =>
      have h2 : s₁.2 = s₂.2 := Option.some.inj htr.2
      have htr' : Event.trace (.deliver x :: evs) = Event.trace evs := rfl
      rw [htr', h2]; exact ih
    | crash =>
      have h2 : s₁.2 = s₂.2 := Option.some.inj htr.2
      have htr' : Event.trace (.crash :: evs) = Event.trace evs := rfl
      rw [htr', h2]; exact ih
    | restart =>
      have h2 : s₁.2 = s₂.2 := Option.some.inj htr.2
      have htr' : Event.trace (.restart :: evs) = Event.trace evs := rfl
      rw [htr', h2]; exact ih

/-- Trace soundness: every run of `p.withOutside o cfg` produces a visible trace accepted by `o`
ending in the exact outside state `d`. -/
theorem withOutside_trace_after [DecidableEq In] [DecidableEq Out]
    {p : Process S In Out} {o : Outside In Out D} {cfg : FaultConfig}
    {evs : List (Event In Out)} {w : World S In Out} {d : D}
    (h : (p.withOutside o cfg).MTr (World.init p, o.init) evs (w, d)) :
    o.after (Event.trace evs) = some d :=
  foldlM_see_of_withOutside h

theorem withOutside_trace_accepted [DecidableEq In] [DecidableEq Out]
    {p : Process S In Out} {o : Outside In Out D} {cfg : FaultConfig}
    {evs : List (Event In Out)} {w : World S In Out} {d : D}
    (h : (p.withOutside o cfg).MTr (World.init p, o.init) evs (w, d)) :
    o.accepts (Event.trace evs) :=
  ⟨d, withOutside_trace_after h⟩

private theorem heard_after_eq (tr : List (Out ⊕ In)) (acc : List In) :
    tr.foldlM (Outside.heard In Out).see acc = some ((tr.filterMap Sum.getRight?).reverse ++ acc) := by
  induction tr generalizing acc with
  | nil => simp [pure]
  | cons item rest ih =>
    cases item with
    | inl y =>
      have hfm : (Sum.inl y :: rest).filterMap Sum.getRight? = rest.filterMap Sum.getRight? := rfl
      rw [hfm]
      simpa [Outside.see, Outside.heard, bind, Option.bind] using ih acc
    | inr x =>
      simp only [List.foldlM_cons, Outside.see, Outside.heard, bind, Option.bind,
        List.filterMap_cons, Sum.getRight?_inr, List.reverse_cons, List.append_assoc,
        List.singleton_append]
      exact ih (x :: acc)

/-- Projection lemma for `Outside.heard`: the state tracked by `Outside.heard` along any run is the
exact reverse list of inputs emitted in the run. -/
theorem withOutside_heard [DecidableEq In] [DecidableEq Out]
    {p : Process S In Out} {cfg : FaultConfig}
    {evs : List (Event In Out)} {w : World S In Out} {xs : List In}
    (h : (p.withOutside (Outside.heard In Out) cfg).MTr (World.init p, []) evs (w, xs)) :
    xs = ((Event.trace evs).filterMap Sum.getRight?).reverse := by
  have ha := withOutside_trace_after h
  rw [Outside.after, heard_after_eq] at ha
  simpa [Outside.heard] using (Option.some.inj ha).symm

/-- Executable `Check.Model` for `p` composed with outside `o` and input sampler `samples`. -/
def withOutsideModel [DecidableEq In] [DecidableEq Out]
    (p : Process S In Out) (o : Outside In Out D) (cfg : FaultConfig) (samples : D → List In) :
    Lanes.Check.Model (World S In Out × D) (Event In Out) where
  init := [(World.init p, o.init)]
  next wd :=
    let (w, d) := wd
    (enabledEvents cfg (fun _ => samples d) w).filterMap fun ev =>
      match p.stepWorld cfg w ev, o.seeEvent d ev with
      | some w', some d' => some (ev, (w', d'))
      | _, _ => none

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

end Process

end Lanes.Model
