/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Check.FuzzModel
public import Lanes.Check.SearchSound

/-!
# Soundness of `Check.fuzzModel`

Every failure reported by `Check.fuzzModel` carries a valid execution trace of `m` starting in
`m.init` and ending in a state that violates the reported `always` property, and every `sometimes`
property not reported in `unreached` is witnessed by a reachable state of `m`.
-/

@[expose] public section

namespace Lanes.Check

variable {S L : Type}

private theorem fuzzViolated_some {props : List (Property S)} {s : S} {name : String}
    (h : fuzzViolated props s = some name) :
    ∃ p, Property.always name p ∈ props ∧ p s = false := by
  induction props with
  | nil => simp [fuzzViolated] at h
  | cons prop rest ih =>
    unfold fuzzViolated at h
    simp only [List.findSome?_cons] at h
    cases prop with
    | always n p =>
      cases hp : p s <;> simp [hp] at h
      · subst h
        exact ⟨p, List.mem_cons_self, hp⟩
      · obtain ⟨p', hm, hf⟩ := ih h
        exact ⟨p', List.mem_cons_of_mem _ hm, hf⟩
    | sometimes _ _ =>
      simp only at h
      obtain ⟨p', hm, hf⟩ := ih h
      exact ⟨p', List.mem_cons_of_mem _ hm, hf⟩

private theorem last_cons_cons (s : S) (a b : L × S) (rest : List (L × S)) :
    (Trace.mk s (a :: b :: rest)).last = (Trace.mk a.2 (b :: rest)).last := by
  simp only [Trace.last, List.getLast?_cons_cons]
  cases h : (b :: rest).getLast? with
  | none => simp at h
  | some _ => rfl

private theorem steps_append {m : Model S L} {s : S} {xs ys : List (L × S)}
    (hx : m.Steps s xs) (hy : m.Steps (Trace.mk s xs).last ys) :
    m.Steps s (xs ++ ys) := by
  induction xs generalizing s with
  | nil => simpa [Trace.last] using hy
  | cons step rest ih =>
    simp only [List.cons_append, Model.Steps] at hx ⊢
    refine ⟨hx.1, ih hx.2 ?_⟩
    cases rest with
    | nil => simpa [Trace.last] using hy
    | cons b rest' =>
      rw [last_cons_cons] at hy
      exact hy

private theorem last_append_singleton (init : S) (xs : List (L × S)) (step : L × S) :
    (Trace.mk init (xs ++ [step])).last = step.2 := by
  simp [Trace.last, List.getLast?_append]

private theorem fuzzReach_length (props : List (Property S)) (s : S) (seen : List Bool)
    (hlen : seen.length = props.length) :
    (fuzzReach props s seen).length = props.length := by
  simp [fuzzReach, List.length_zipWith, hlen]

/-- Soundness invariant for `seen` flags: any `true` bit at a `.sometimes` index corresponds to a
reachable state satisfying that property. -/
def SeenValid (m : Model S L) (props : List (Property S)) (seen : List Bool) : Prop :=
  seen.length = props.length ∧
    ∀ i (h : i < props.length),
      match props[i] with
      | .sometimes _ p => seen[i]? = some true → ∃ s, m.Reachable (fun _ => true) s ∧ p s = true
      | .always .. => True

private theorem seenValid_init (m : Model S L) (props : List (Property S)) :
    SeenValid m props (props.map fun _ => false) := by
  refine ⟨by simp, fun i hi => ?_⟩
  split
  · intro h
    simp [hi] at h
  · trivial

private theorem seenValid_reach {m : Model S L} {props : List (Property S)} {seen : List Bool}
    {s : S} (hseen : SeenValid m props seen) (hreach : m.Reachable (fun _ => true) s) :
    SeenValid m props (fuzzReach props s seen) := by
  refine ⟨fuzzReach_length props s seen hseen.1, fun i hi => ?_⟩
  have his : i < seen.length := hseen.1.symm ▸ hi
  have hget : (fuzzReach props s seen)[i]? =
      some (seen[i] || match props[i] with | .sometimes _ p => p s | .always .. => true) := by
    simp [fuzzReach, List.getElem?_zipWith, hi, his]
    rfl
  split
  · next name p hprop =>
    intro htrue
    rw [hget, hprop] at htrue
    simp only [Option.some.injEq, Bool.or_eq_true] at htrue
    rcases htrue with hold | hnow
    · have hprev := hseen.2 i hi
      rw [hprop] at hprev
      exact hprev (by simp [his, hold])
    · exact ⟨s, hreach, hnow⟩
  · trivial

/-- Soundness invariant for a `FuzzFailure`. -/
def FailureValid (m : Model S L) (props : List (Property S)) (f : FuzzFailure S L) : Prop :=
  f.trace.Valid m ∧ ∃ p, Property.always f.property p ∈ props ∧ p f.trace.last = false

private theorem walkSteps_sound (m : Model S L) (props : List (Property S)) (seed : Nat)
    (init : S) (hinit : init ∈ m.init) :
    ∀ (fuel : Nat) (gen : StdGen) (s : S) (revPath : List (L × S)) (baseSteps : Nat)
      (seen : List Bool),
      m.Steps init revPath.reverse →
      (Trace.mk init revPath.reverse).last = s →
      m.Reachable (fun _ => true) s →
      SeenValid m props seen →
      SeenValid m props (walkSteps m props seed init fuel gen s revPath baseSteps seen).seen ∧
        ∀ f, (walkSteps m props seed init fuel gen s revPath baseSteps seen).failure = some f →
          FailureValid m props f
  | 0, _, _, _, _, _, _, _, _, hseen => ⟨hseen, fun _ hf => by simp [walkSteps] at hf⟩
  | fuel + 1, gen, s, revPath, baseSteps, seen, hsteps, hlast, hreach, hseen => by
    unfold walkSteps
    dsimp only
    split
    · exact ⟨hseen, fun _ hf => by cases hf⟩
    · split
      · exact ⟨hseen, fun _ hf => by cases hf⟩
      · next l next hchoice =>
        have hmem : (l, next) ∈ m.next s := List.mem_of_getElem? hchoice
        have hreach' : m.Reachable (fun _ => true) next := .step hreach hmem rfl
        have hsteps' : m.Steps init ((l, next) :: revPath).reverse := by
          rw [List.reverse_cons]
          exact steps_append hsteps (by rw [hlast]; exact ⟨hmem, trivial⟩)
        have hlast' : (Trace.mk init ((l, next) :: revPath).reverse).last = next := by
          rw [List.reverse_cons, last_append_singleton]
        have hseen' := seenValid_reach hseen hreach'
        split
        · next property hv =>
          refine ⟨hseen', fun f hf => ?_⟩
          cases hf
          refine ⟨⟨hinit, hsteps'⟩, ?_⟩
          obtain ⟨p, hp, hfalse⟩ := fuzzViolated_some hv
          exact ⟨p, hp, by rw [hlast']; exact hfalse⟩
        · exact walkSteps_sound m props seed init hinit fuel _ next ((l, next) :: revPath)
            baseSteps (fuzzReach props next seen) hsteps' hlast' hreach' hseen'

private theorem runModel_sound (m : Model S L) (props : List (Property S))
    (maxSteps seed : Nat) (walk : ModelWalk S L)
    (hseen : SeenValid m props walk.seen)
    (hfail : ∀ f, walk.failure = some f → FailureValid m props f) :
    SeenValid m props (runModel m props maxSteps seed walk).seen ∧
      ∀ f, (runModel m props maxSteps seed walk).failure = some f → FailureValid m props f := by
  unfold runModel
  dsimp only
  split
  · exact ⟨hseen, hfail⟩
  · split
    · exact ⟨hseen, hfail⟩
    · next init hget =>
      have hinit : init ∈ m.init := List.mem_of_getElem? hget
      have hreach : m.Reachable (fun _ => true) init := .init hinit rfl
      have hseen' := seenValid_reach hseen hreach
      split
      · next property hv =>
        refine ⟨hseen', fun f hf => ?_⟩
        cases hf
        obtain ⟨p, hp, hfalse⟩ := fuzzViolated_some hv
        exact ⟨⟨hinit, trivial⟩, p, hp, hfalse⟩
      · exact walkSteps_sound m props seed init hinit maxSteps _ init [] walk.steps
          (fuzzReach props init walk.seen) trivial rfl hreach hseen'

private theorem fuzzRuns_sound (m : Model S L) (props : List (Property S)) (maxSteps : Nat) :
    ∀ (rem seed done : Nat) (walk : ModelWalk S L),
      SeenValid m props walk.seen →
      (∀ f, walk.failure = some f → FailureValid m props f) →
      SeenValid m props (fuzzRuns m props maxSteps rem seed done walk).2.seen ∧
        ∀ f, (fuzzRuns m props maxSteps rem seed done walk).2.failure = some f →
          FailureValid m props f
  | 0, _, _, _, hseen, hfail => ⟨hseen, hfail⟩
  | rem + 1, seed, done, walk, hseen, hfail => by
    unfold fuzzRuns
    have hstep := runModel_sound m props maxSteps seed walk hseen hfail
    dsimp only
    split
    · exact hstep
    · exact fuzzRuns_sound m props maxSteps rem (seed + 1) (done + 1) _ hstep.1 hstep.2

/-- **Every failure reported by `Check.fuzzModel` is a genuine execution trace of `m`** starting
in `m.init` and ending in a state that violates the named `always` property. -/
theorem fuzzModel_failure_valid (m : Model S L) (props : List (Property S))
    (runs maxSteps firstSeed : Nat) {f : FuzzFailure S L}
    (h : (fuzzModel m props runs maxSteps firstSeed).failure = some f) :
    f.trace.Valid m ∧ ∃ p, Property.always f.property p ∈ props ∧ p f.trace.last = false := by
  have hres := fuzzRuns_sound m props maxSteps runs firstSeed 0
    { seen := props.map fun _ => false } (seenValid_init m props) (fun _ hf => by cases hf)
  exact hres.2 f h

/-- **Every `sometimes` property not listed in `unreached` is witnessed by a reachable state of
`m`.** -/
theorem fuzzModel_reached_sound (m : Model S L) (props : List (Property S))
    (runs maxSteps firstSeed : Nat) {name : String} {p : S → Bool}
    (hmem : Property.sometimes name p ∈ props)
    (hreached : name ∉ (fuzzModel m props runs maxSteps firstSeed).unreached) :
    ∃ s, m.Reachable (fun _ => true) s ∧ p s = true := by
  have hres := fuzzRuns_sound m props maxSteps runs firstSeed 0
    { seen := props.map fun _ => false } (seenValid_init m props) (fun _ hf => by cases hf)
  let walk := (fuzzRuns m props maxSteps runs firstSeed 0 { seen := props.map fun _ => false }).2
  obtain ⟨i, hi, hprop⟩ := List.getElem_of_mem hmem
  have hseenLen : walk.seen.length = props.length := hres.1.1
  have his : i < walk.seen.length := hseenLen.symm ▸ hi
  cases hval : walk.seen[i] with
  | true =>
    have hv := hres.1.2 i hi
    rw [hprop] at hv
    exact hv (by rw [List.getElem?_eq_getElem his, hval])
  | false =>
    exfalso
    apply hreached
    simp only [fuzzModel, List.mem_filterMap]
    have hzipLen : i < (props.zip walk.seen).length := by simp only [List.length_zip]; omega
    refine ⟨(props.zip walk.seen)[i], List.getElem_mem hzipLen, ?_⟩
    simp [List.getElem_zip, hval, hprop, Property.name]

end Lanes.Check
