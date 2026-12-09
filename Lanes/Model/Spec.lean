/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Init

/-! Core transition system kernel: specs, reachability, invariants, refinement, fair runs, and leads-to. -/

@[expose] public section

namespace Lanes.Model

instance (priority := low) sumHashable {α β : Type} [Hashable α] [Hashable β] : Hashable (α ⊕ β) where
  hash
    | .inl a => mixHash 0 (hash a)
    | .inr b => mixHash 1 (hash b)

universe u v w u₁ u₂ u₃

/-- A labelled transition system with initial states. -/
structure Spec (S : Type u) (L : Type v) where
  init : S → Prop
  Tr : S → L → S → Prop

namespace Spec

variable {S : Type u} {L : Type v}

/-- Zero or more transitions along a list of labels. -/
inductive MTr (spec : Spec S L) : S → List L → S → Prop where
  | refl {s : S} : spec.MTr s [] s
  | step {s₁ s₂ s₃ : S} {l : L} {ls : List L} :
      spec.Tr s₁ l s₂ → spec.MTr s₂ ls s₃ → spec.MTr s₁ (l :: ls) s₃

theorem MTr.single {spec : Spec S L} {s₁ s₂ : S} {l : L} (h : spec.Tr s₁ l s₂) :
    spec.MTr s₁ [l] s₂ :=
  .step h .refl

theorem MTr.snoc {spec : Spec S L} {s₁ s₂ s₃ : S} {ls : List L} {l : L}
    (h₁ : spec.MTr s₁ ls s₂) (h₂ : spec.Tr s₂ l s₃) : spec.MTr s₁ (ls ++ [l]) s₃ := by
  induction h₁ with
  | refl => exact .single h₂
  | step h _ ih => exact .step h (ih h₂)

theorem MTr.trans {spec : Spec S L} {s₁ s₂ s₃ : S} {ls₁ ls₂ : List L}
    (h₁ : spec.MTr s₁ ls₁ s₂) (h₂ : spec.MTr s₂ ls₂ s₃) : spec.MTr s₁ (ls₁ ++ ls₂) s₃ := by
  induction h₁ with
  | refl => exact h₂
  | step h _ ih => exact .step h (ih h₂)

/-- `s` is reachable from some initial state by zero or more transitions. -/
def Reachable (spec : Spec S L) (s : S) : Prop :=
  ∃ s₀ ls, spec.init s₀ ∧ spec.MTr s₀ ls s

theorem Reachable.init {spec : Spec S L} {s : S} (h : spec.init s) : spec.Reachable s :=
  ⟨s, [], h, .refl⟩

theorem Reachable.step {spec : Spec S L} {s s' : S} {l : L}
    (hs : spec.Reachable s) (htr : spec.Tr s l s') : spec.Reachable s' := by
  obtain ⟨s₀, ls, h₀, hmtr⟩ := hs
  exact ⟨s₀, ls ++ [l], h₀, hmtr.snoc htr⟩

theorem Reachable.mtr {spec : Spec S L} {s s' : S} {ls : List L}
    (hs : spec.Reachable s) (hmtr : spec.MTr s ls s') : spec.Reachable s' := by
  obtain ⟨s₀, ls₀, h₀, hmtr₀⟩ := hs
  exact ⟨s₀, ls₀ ++ ls, h₀, hmtr₀.trans hmtr⟩

/-- `P` holds in every reachable state of `spec`. -/
def Invariant (spec : Spec S L) (P : S → Prop) : Prop :=
  ∀ s, spec.Reachable s → P s

namespace Invariant

variable {spec : Spec S L} {I P Q : S → Prop}

theorem of_inductive (init : ∀ s, spec.init s → P s)
    (step : ∀ s l s', P s → spec.Tr s l s' → P s') : spec.Invariant P := by
  rintro s ⟨s₀, ls, h₀, hmtr⟩
  have h := init s₀ h₀
  clear h₀
  induction hmtr with
  | refl => exact h
  | step htr _ ih => exact ih (step _ _ _ h htr)

theorem of_inductive_under (hI : spec.Invariant I) (init : ∀ s, spec.init s → P s)
    (step : ∀ s l s', I s → P s → spec.Tr s l s' → P s') : spec.Invariant P := by
  rintro s ⟨s₀, ls, h₀, hmtr⟩
  have hr : spec.Reachable s₀ := .init h₀
  have h : P s₀ := init s₀ h₀
  clear h₀
  induction hmtr with
  | refl => exact h
  | step htr _ ih => exact ih (hr.step htr) (step _ _ _ (hI _ hr) h htr)

theorem and (hP : spec.Invariant P) (hQ : spec.Invariant Q) :
    spec.Invariant (fun s => P s ∧ Q s) :=
  fun s hs => ⟨hP s hs, hQ s hs⟩

theorem mono (hP : spec.Invariant P) (h : ∀ s, P s → Q s) : spec.Invariant Q :=
  fun s hs => h s (hP s hs)

end Invariant

/-- `T` relates every transition `s → s'` taken from a reachable state of `spec`. -/
def StepInvariant (spec : Spec S L) (T : S → S → Prop) : Prop :=
  ∀ s l s', spec.Reachable s → spec.Tr s l s' → T s s'

namespace StepInvariant

variable {spec : Spec S L} {I : S → Prop} {T U : S → S → Prop}

theorem of_step (h : ∀ s l s', spec.Tr s l s' → T s s') : spec.StepInvariant T :=
  fun s l s' _ htr => h s l s' htr

theorem of_under (hI : spec.Invariant I)
    (h : ∀ s l s', I s → spec.Tr s l s' → T s s') : spec.StepInvariant T :=
  fun s l s' hs htr => h s l s' (hI s hs) htr

theorem and (hT : spec.StepInvariant T) (hU : spec.StepInvariant U) :
    spec.StepInvariant (fun s s' => T s s' ∧ U s s') :=
  fun s l s' hs htr => ⟨hT s l s' hs htr, hU s l s' hs htr⟩

theorem mono (hT : spec.StepInvariant T) (h : ∀ s s', T s s' → U s s') :
    spec.StepInvariant U :=
  fun s l s' hs htr => h s s' (hT s l s' hs htr)

/-- A reflexive, transitive `StepInvariant` holds across any multi-step run `s →* s'` from a
reachable state `s` (temporal monotonicity: e.g. once settled, always settled). -/
theorem mtr (hT : spec.StepInvariant T)
    (hrefl : ∀ s, spec.Reachable s → T s s)
    (htrans : ∀ a b c, T a b → T b c → T a c)
    {s s' : S} {ls : List L} (hs : spec.Reachable s) (hmtr : spec.MTr s ls s') : T s s' := by
  induction hmtr with
  | refl => exact hrefl _ hs
  | step htr _ ih => exact htrans _ _ _ (hT _ _ _ hs htr) (ih (hs.step htr))

end StepInvariant

end Spec

/-! ### Forward simulation refinement -/

/-- `impl` refines `spec` under relation `R`: every initial `impl` state relates to an initial
`spec` state, and every `impl` step is matched by zero or more `spec` steps (0 steps = stuttering). -/
structure Refines {S₁ : Type u} {S₂ : Type v} {L₁ : Type u₁} {L₂ : Type u₂}
    (impl : Spec S₁ L₁) (spec : Spec S₂ L₂) (R : S₁ → S₂ → Prop) : Prop where
  init : ∀ s, impl.init s → ∃ t, spec.init t ∧ R s t
  step : ∀ s t l s', R s t → impl.Tr s l s' → ∃ ls t', spec.MTr t ls t' ∧ R s' t'

namespace Refines

variable {S₁ : Type u} {S₂ : Type v} {S₃ : Type w}
  {L₁ : Type u₁} {L₂ : Type u₂} {L₃ : Type u₃}

theorem id (spec : Spec S₁ L₁) : Refines spec spec Eq where
  init s hs := ⟨s, hs, rfl⟩
  step s _ l s' h htr := by subst h; exact ⟨[l], s', .single htr, rfl⟩

theorem mtr {impl : Spec S₁ L₁} {spec : Spec S₂ L₂} {R : S₁ → S₂ → Prop}
    (h : Refines impl spec R) {s s' : S₁} {t : S₂} {ls : List L₁}
    (hR : R s t) (hmtr : impl.MTr s ls s') : ∃ ls' t', spec.MTr t ls' t' ∧ R s' t' := by
  induction hmtr generalizing t with
  | refl => exact ⟨[], t, .refl, hR⟩
  | step htr _ ih =>
    obtain ⟨ls₁, t₁, hm₁, hR₁⟩ := h.step _ t _ _ hR htr
    obtain ⟨ls₂, t₂, hm₂, hR₂⟩ := ih hR₁
    exact ⟨ls₁ ++ ls₂, t₂, hm₁.trans hm₂, hR₂⟩

theorem trans {s₁ : Spec S₁ L₁} {s₂ : Spec S₂ L₂} {s₃ : Spec S₃ L₃}
    {R₁ : S₁ → S₂ → Prop} {R₂ : S₂ → S₃ → Prop}
    (h₁ : Refines s₁ s₂ R₁) (h₂ : Refines s₂ s₃ R₂) :
    Refines s₁ s₃ (fun a c => ∃ b, R₁ a b ∧ R₂ b c) where
  init a ha := by
    obtain ⟨b, hb, hR₁⟩ := h₁.init a ha
    obtain ⟨c, hc, hR₂⟩ := h₂.init b hb
    exact ⟨c, hc, b, hR₁, hR₂⟩
  step a c l a' hR htr := by
    obtain ⟨b, hR₁, hR₂⟩ := hR
    obtain ⟨ls₁, b', hm₁, hR₁'⟩ := h₁.step a b l a' hR₁ htr
    obtain ⟨ls₂, c', hm₂, hR₂'⟩ := h₂.mtr hR₂ hm₁
    exact ⟨ls₂, c', hm₂, b', hR₁', hR₂'⟩

theorem reachable {impl : Spec S₁ L₁} {spec : Spec S₂ L₂} {R : S₁ → S₂ → Prop}
    (h : Refines impl spec R) {s : S₁} (hs : impl.Reachable s) :
    ∃ t, spec.Reachable t ∧ R s t := by
  obtain ⟨s₀, ls, h₀, hmtr⟩ := hs
  obtain ⟨t₀, ht₀, hR₀⟩ := h.init s₀ h₀
  obtain ⟨ls', t, hmtr', hR⟩ := h.mtr hR₀ hmtr
  exact ⟨t, ⟨t₀, ls', ht₀, hmtr'⟩, hR⟩

theorem preserves_invariant {impl : Spec S₁ L₁} {spec : Spec S₂ L₂} {R : S₁ → S₂ → Prop}
    (h : Refines impl spec R) {Q : S₂ → Prop} (hQ : spec.Invariant Q) :
    impl.Invariant (fun s => ∃ t, R s t ∧ Q t) := by
  intro s hs
  obtain ⟨t, ht, hR⟩ := h.reachable hs
  exact ⟨t, hR, hQ t ht⟩

theorem preserves_stepInvariant {impl : Spec S₁ L₁} {spec : Spec S₂ L₂} {R : S₁ → S₂ → Prop}
    (h : Refines impl spec R) {T : S₂ → S₂ → Prop}
    (hT : spec.StepInvariant T)
    (hrefl : ∀ t, spec.Reachable t → T t t)
    (htrans : ∀ a b c, T a b → T b c → T a c) :
    impl.StepInvariant (fun s s' => ∃ t t', R s t ∧ R s' t' ∧ spec.Reachable t ∧ spec.Reachable t' ∧ T t t') := by
  intro s l s' hs htr
  obtain ⟨t, ht, hR⟩ := h.reachable hs
  obtain ⟨ls', t', hmtr', hR'⟩ := h.step s t l s' hR htr
  exact ⟨t, t', hR, hR', ht, ht.mtr hmtr', hT.mtr hrefl htrans ht hmtr'⟩

theorem of_map {impl : Spec S₁ L₁} {spec : Spec S₂ L₂} (abs : S₁ → S₂) (inv : S₁ → Prop)
    (init : ∀ s, impl.init s → inv s ∧ spec.init (abs s))
    (inv_step : ∀ s l s', inv s → impl.Tr s l s' → inv s')
    (step : ∀ s l s', inv s → impl.Tr s l s' →
      abs s' = abs s ∨ ∃ l', spec.Tr (abs s) l' (abs s')) :
    Refines impl spec (fun s t => inv s ∧ t = abs s) where
  init s hs := ⟨abs s, (init s hs).2, (init s hs).1, rfl⟩
  step s t l s' h htr := by
    obtain ⟨hinv, rfl⟩ := h
    have hinv' := inv_step s l s' hinv htr
    rcases step s l s' hinv htr with heq | ⟨l', hspec⟩
    · exact ⟨[], abs s', heq ▸ .refl, hinv', rfl⟩
    · exact ⟨[l'], abs s', .single hspec, hinv', rfl⟩

theorem invariant_of_map {impl : Spec S₁ L₁} {spec : Spec S₂ L₂} {abs : S₁ → S₂}
    (h : Refines impl spec (fun s t => t = abs s)) {Q : S₂ → Prop} (hQ : spec.Invariant Q) :
    impl.Invariant (fun s => Q (abs s)) := by
  intro s hs
  obtain ⟨t, rfl, ht⟩ := h.preserves_invariant hQ s hs
  exact ht

end Refines

/-! ### Infinite runs, weak fairness, and leads-to -/

/-- An infinite sequence indexed by position. -/
abbrev Seq (S : Type u) := Nat → S

private theorem le_induction {m : Nat} {P : ∀ n, m ≤ n → Prop} (base : P m (Nat.le_refl m))
    (succ : ∀ n hmn, P n hmn → P (n + 1) (Nat.le_succ_of_le hmn)) : ∀ n hmn, P n hmn := by
  intro n hmn
  induction hmn with
  | refl => exact base
  | step hmn ih => exact succ _ hmn ih

/-- An infinite stuttering execution of `spec` starting from an initial state. -/
structure Run {S : Type u} {L : Type v} (spec : Spec S L) where
  state : Seq S
  label : Seq (Option L)
  init : spec.init (state 0)
  step : ∀ n, (label n = none ∧ state (n + 1) = state n) ∨
    ∃ l, label n = some l ∧ spec.Tr (state n) l (state (n + 1))

namespace Run

variable {S : Type u} {L : Type v} {spec : Spec S L}

/-- A stuttering run that remains in initial state `s₀` forever. -/
def idle {s₀ : S} (h₀ : spec.init s₀) : Run spec where
  state _ := s₀
  label _ := none
  init := h₀
  step _ := .inl ⟨rfl, rfl⟩

theorem step_none {r : Run spec} {n : Nat} (h : r.label n = none) :
    r.state (n + 1) = r.state n := by
  rcases r.step n with ⟨_, heq⟩ | ⟨_, hsome, _⟩
  · exact heq
  · rw [h] at hsome; cases hsome

theorem step_some {r : Run spec} {n : Nat} {l : L} (h : r.label n = some l) :
    spec.Tr (r.state n) l (r.state (n + 1)) := by
  rcases r.step n with ⟨hnone, _⟩ | ⟨l', hsome, htr⟩
  · rw [h] at hnone; cases hnone
  · rw [h] at hsome; cases hsome; exact htr

theorem reachable (r : Run spec) (n : Nat) : spec.Reachable (r.state n) := by
  induction n with
  | zero => exact .init r.init
  | succ n ih =>
    rcases r.step n with ⟨_, heq⟩ | ⟨_, _, htr⟩
    · exact heq ▸ ih
    · exact ih.step htr

/-- `P` holds at position `n` or later. -/
def eventually (r : Run spec) (P : S → Prop) (n : Nat := 0) : Prop :=
  ∃ m, n ≤ m ∧ P (r.state m)

/-- `P` holds at every position from `n` onward. -/
def always (r : Run spec) (P : S → Prop) (n : Nat := 0) : Prop :=
  ∀ m, n ≤ m → P (r.state m)

/-- `P` holds at arbitrarily large positions along `r`. -/
def infinitelyOften (r : Run spec) (P : S → Prop) : Prop :=
  ∀ n, r.eventually P n

end Run

/-- Weak fairness: any obligation `o` that remains `due` from some position onward is eventually
taken by some transition. -/
def FairRun {S : Type u} {L : Type v} {O : Type w}
    (spec : Spec S L) (due : S → O → Prop) (takes : L → O → Prop) (r : Run spec) : Prop :=
  ∀ (o : O) (n : Nat),
    (∀ m, n ≤ m → due (r.state m) o) →
    ∃ m, n ≤ m ∧ ∃ l, r.label m = some l ∧ takes l o

/-- In every fair run of `spec`, whenever `P` holds, `Q` holds then or later. -/
def LeadsTo {S : Type u} {L : Type v} {O : Type w}
    (spec : Spec S L) (due : S → O → Prop) (takes : L → O → Prop) (P Q : S → Prop) : Prop :=
  ∀ r : Run spec, FairRun spec due takes r → ∀ n, P (r.state n) → r.eventually Q n

namespace LeadsTo

variable {S : Type u} {L : Type v} {O : Type w} {spec : Spec S L}
  {due : S → O → Prop} {takes : L → O → Prop} {I P P' Q Q' R : S → Prop}

/-- What already holds under an invariant `I` is reached immediately. -/
theorem of_invariant (hI : spec.Invariant I) (h : ∀ s, I s → P s → Q s) :
    LeadsTo spec due takes P Q :=
  fun r _ n hP => ⟨n, Nat.le_refl n, h _ (hI _ (r.reachable n)) hP⟩

theorem of_imp (h : ∀ s, P s → Q s) : LeadsTo spec due takes P Q :=
  fun _ _ n hP => ⟨n, Nat.le_refl n, h _ hP⟩

theorem trans (h₁ : LeadsTo spec due takes P Q) (h₂ : LeadsTo spec due takes Q R) :
    LeadsTo spec due takes P R := by
  intro r hfair n hP
  obtain ⟨m₁, hm₁, hQ⟩ := h₁ r hfair n hP
  obtain ⟨m₂, hm₂, hR⟩ := h₂ r hfair m₁ hQ
  exact ⟨m₂, Nat.le_trans hm₁ hm₂, hR⟩

theorem mono_of_invariant (hI : spec.Invariant I) (hP : ∀ s, I s → P' s → P s)
    (hQ : ∀ s, I s → Q s → Q' s) (h : LeadsTo spec due takes P Q) :
    LeadsTo spec due takes P' Q' := by
  intro r hfair n hP'
  obtain ⟨m, hm, hQm⟩ := h r hfair n (hP _ (hI _ (r.reachable n)) hP')
  exact ⟨m, hm, hQ _ (hI _ (r.reachable m)) hQm⟩

/-- Lamport's WF1 proof rule under an invariant `I`. -/
theorem ensures_of_invariant (hI : spec.Invariant I) (o : O)
    (step : ∀ s l s', I s → P s → ¬Q s → spec.Tr s l s' → P s' ∨ Q s')
    (due_ok : ∀ s, I s → P s → ¬Q s → due s o)
    (progress : ∀ s l s', I s → P s → ¬Q s → spec.Tr s l s' → takes l o → Q s') :
    LeadsTo spec due takes P Q := by
  intro r hfair n hP
  refine Classical.byContradiction fun hnever => ?_
  have hQ (m : Nat) (hm : n ≤ m) : ¬Q (r.state m) := fun h => hnever ⟨m, hm, h⟩
  have hP_all (m : Nat) (hm : n ≤ m) : P (r.state m) := by
    induction m, hm using le_induction with
    | base => exact hP
    | succ m hm ih =>
      rcases r.step m with ⟨_, heq⟩ | ⟨l, _, htr⟩
      · exact heq ▸ ih
      · exact (step _ l _ (hI _ (r.reachable m)) ih (hQ m hm) htr).resolve_right
          (hQ (m + 1) (Nat.le_succ_of_le hm))
  obtain ⟨m, hm, l, hlbl, htakes⟩ :=
    hfair o n fun m hm => due_ok _ (hI _ (r.reachable m)) (hP_all m hm) (hQ m hm)
  exact hQ (m + 1) (Nat.le_succ_of_le hm)
    (progress _ l _ (hI _ (r.reachable m)) (hP_all m hm) (hQ m hm) (r.step_some hlbl) htakes)

/-- Well-founded leads-to induction over a `Nat` measure. -/
theorem induction (f : S → Nat)
    (h : ∀ k, LeadsTo spec due takes (fun s => P s ∧ f s = k) (fun s => Q s ∨ (P s ∧ f s < k))) :
    LeadsTo spec due takes P Q := by
  intro r hfair n hP
  suffices hk : ∀ k n, P (r.state n) → f (r.state n) = k → r.eventually Q n from hk _ n hP rfl
  intro k
  induction k using Nat.strongRecOn with
  | _ k ih =>
    intro n hP hf
    obtain ⟨m, hm, hQ | ⟨hP', hlt⟩⟩ := h k r hfair n ⟨hP, hf⟩
    · exact ⟨m, hm, hQ⟩
    · obtain ⟨m', hm', hQ'⟩ := ih _ hlt m hP' rfl
      exact ⟨m', Nat.le_trans hm hm', hQ'⟩

end LeadsTo

end Lanes.Model
