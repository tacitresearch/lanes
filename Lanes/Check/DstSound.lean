/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Check.Dst
public import Lanes.Check.SearchSound

/-!
# Soundness of `Check.dstWithRole`, `Check.dstWithPolicy`, `Check.dst`, `Check.fuzzModel`, and `Check.shrinkTrace`

Every reported or shrunk failure is a genuine execution trace of `m` ending in a violating state
reachable in `m.toSpec`, and every `sometimes` property not listed in `unreached` is witnessed by
a state reachable in `m.toSpec`.
-/

@[expose] public section

namespace Lanes.Check

variable {S L : Type}

/-! ## Weighted selection -/

private theorem pickFromWeighted_mem {α : Type} :
    ∀ {xs : List (α × Nat)} {r : Nat} {x : α},
      pickFromWeighted xs r = some x → ∃ wt, (x, wt) ∈ xs
  | [], _, _, h => by simp [pickFromWeighted] at h
  | [(y, wt)], _, x, h => by
    simp only [pickFromWeighted, Option.some.injEq] at h
    exact ⟨wt, h ▸ List.mem_cons_self⟩
  | (y, wt) :: z :: rest, r, x, h => by
    simp only [pickFromWeighted] at h
    split at h
    · simp only [Option.some.injEq] at h
      exact ⟨wt, h ▸ List.mem_cons_self⟩
    · obtain ⟨wt', hmem⟩ := pickFromWeighted_mem h
      exact ⟨wt', List.mem_cons_of_mem _ hmem⟩

private theorem pickWeighted_mem {weight : L → Nat} {gen gen' : StdGen}
    {choices : List (L × S)} {c : L × S}
    (h : pickWeighted weight gen choices = (some c, gen')) : c ∈ choices := by
  unfold pickWeighted at h
  dsimp only at h
  split at h
  · simp at h
  · simp only [Prod.mk.injEq] at h
    obtain ⟨wt, hmem⟩ := pickFromWeighted_mem h.1
    obtain ⟨c', hc', hsome⟩ := List.mem_filterMap.mp hmem
    split at hsome
    · simp only [Option.some.injEq, Prod.mk.injEq] at hsome
      exact hsome.1 ▸ hc'
    · simp at hsome

/-! ## Trace shrinking soundness -/

private theorem replaySteps_valid [BEq L] {m : Model S L} :
    ∀ {cur : S} {ls : List L} {steps : List (L × S)},
      replaySteps m cur ls = some steps →
      m.Steps cur steps ∧ steps.length = ls.length
  | _, [], steps, h => by
    simp only [replaySteps, Option.some.injEq] at h
    subst h
    exact ⟨trivial, rfl⟩
  | cur, l :: rest, steps, h => by
    simp only [replaySteps] at h
    cases hfind : (m.next cur).find? (fun step => step.1 == l) with
    | none => simp [hfind] at h
    | some step =>
      rw [hfind] at h
      obtain ⟨restSteps, hrest, rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨hsteps, hlen⟩ := replaySteps_valid hrest
      exact ⟨⟨List.mem_of_find?_eq_some hfind, hsteps⟩, by simp [hlen]⟩

private theorem replayLabels_valid [BEq L] {m : Model S L} {init : S} {ls : List L}
    {t : Trace S L} (hinit : init ∈ m.init) (h : replayLabels m init ls = some t) :
    t.Valid m ∧ t.steps.length = ls.length := by
  obtain ⟨steps, hsteps, rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨hvalid, hlen⟩ := replaySteps_valid hsteps
  exact ⟨⟨hinit, hvalid⟩, hlen⟩

private theorem tryShrink_sound [BEq L] {m : Model S L} {p : S → Bool} {best : Trace S L}
    {cand : List L} (hv : best.Valid m) (hf : p best.last = false) :
    (tryShrink m p best cand).Valid m ∧ p (tryShrink m p best cand).last = false ∧
      (tryShrink m p best cand).steps.length ≤ best.steps.length := by
  unfold tryShrink
  split
  · next hlt =>
    cases hrep : replayLabels m best.init cand with
    | none => exact ⟨hv, hf, Nat.le_refl _⟩
    | some t =>
      obtain ⟨htv, htlen⟩ := replayLabels_valid hv.1 hrep
      dsimp only
      split
      · next hpf =>
        exact ⟨htv, by simpa using hpf, by omega⟩
      · exact ⟨hv, hf, Nat.le_refl _⟩
  · exact ⟨hv, hf, Nat.le_refl _⟩

private theorem shrinkPass_sound [BEq L] {m : Model S L} {p : S → Bool} {chunkSize : Nat} :
    ∀ (budget idx : Nat) (best : Trace S L),
      best.Valid m → p best.last = false →
      (shrinkPass m p chunkSize budget idx best).2.Valid m ∧
        p (shrinkPass m p chunkSize budget idx best).2.last = false ∧
        (shrinkPass m p chunkSize budget idx best).2.steps.length ≤ best.steps.length
  | 0, _, best, hv, hf => ⟨hv, hf, Nat.le_refl _⟩
  | budget + 1, idx, best, hv, hf => by
    unfold shrinkPass
    split
    · exact ⟨hv, hf, Nat.le_refl _⟩
    · dsimp only
      have ⟨hv', hf', hle'⟩ := tryShrink_sound (cand := removeSlice best.labels idx chunkSize) hv hf
      split
      · have ⟨hv'', hf'', hle''⟩ := shrinkPass_sound (chunkSize := chunkSize) budget idx _ hv' hf'
        exact ⟨hv'', hf'', Nat.le_trans hle'' hle'⟩
      · exact shrinkPass_sound (chunkSize := chunkSize) budget (idx + chunkSize) best hv hf

private theorem shrinkChunks_sound [BEq L] {m : Model S L} {p : S → Bool} :
    ∀ (rounds budget chunkSize : Nat) (best : Trace S L),
      best.Valid m → p best.last = false →
      (shrinkChunks m p rounds budget chunkSize best).2.Valid m ∧
        p (shrinkChunks m p rounds budget chunkSize best).2.last = false ∧
        (shrinkChunks m p rounds budget chunkSize best).2.steps.length ≤ best.steps.length
  | 0, _, _, best, hv, hf => ⟨hv, hf, Nat.le_refl _⟩
  | rounds + 1, budget, chunkSize, best, hv, hf => by
    unfold shrinkChunks
    split
    · exact ⟨hv, hf, Nat.le_refl _⟩
    · dsimp only
      have ⟨hv', hf', hle'⟩ := shrinkPass_sound (chunkSize := chunkSize) budget 0 best hv hf
      have ⟨hv'', hf'', hle''⟩ := shrinkChunks_sound rounds
        (shrinkPass m p chunkSize budget 0 best).1
        (if chunkSize ≤ 1 then 0 else chunkSize / 2)
        (shrinkPass m p chunkSize budget 0 best).2 hv' hf'
      exact ⟨hv'', hf'', Nat.le_trans hle'' hle'⟩

/-- **Shrinking a failing trace preserves validity, keeps the property violated, and never
increases trace length.** -/
theorem shrinkTrace_sound [BEq L] {m : Model S L} {p : S → Bool} {t : Trace S L}
    (hv : t.Valid m) (hf : p t.last = false) (budget : Nat := 200) :
    (shrinkTrace m p t budget).Valid m ∧ p (shrinkTrace m p t budget).last = false ∧
      (shrinkTrace m p t budget).steps.length ≤ t.steps.length := by
  unfold shrinkTrace
  dsimp only
  have ⟨hv1, hf1, hle1⟩ := shrinkChunks_sound (t.steps.length + 2) budget (max 1 (t.steps.length / 2))
    t hv hf
  let res1 := shrinkChunks m p (t.steps.length + 2) budget (max 1 (t.steps.length / 2)) t
  split
  · have ⟨hv2, hf2, hle2⟩ := shrinkChunks_sound (res1.2.steps.length + 2) res1.1
      (max 1 (res1.2.steps.length / 2)) res1.2 hv1 hf1
    exact ⟨hv2, hf2, Nat.le_trans hle2 hle1⟩
  · exact ⟨hv1, hf1, hle1⟩

/-! ## Unified DST and fuzzing soundness over `Model.toSpec` -/

private theorem fuzzViolatedWith_some {props : List (Property S)} {s : S}
    {name : String} {p : S → Bool} (h : fuzzViolatedWith props s = some (name, p)) :
    Property.always name p ∈ props ∧ p s = false := by
  obtain ⟨prop, hmem, hsome⟩ := List.exists_of_findSome?_eq_some h
  cases prop with
  | sometimes _ _ => simp at hsome
  | always n q =>
    dsimp only at hsome
    split at hsome
    · simp at hsome
    · next hq =>
      simp only [Option.some.injEq, Prod.mk.injEq] at hsome
      obtain ⟨rfl, rfl⟩ := hsome
      exact ⟨hmem, by simpa using hq⟩

private theorem steps_append {m : Model S L} {s : S} {xs ys : List (L × S)}
    (hx : m.Steps s xs) (hy : m.Steps (Trace.mk s xs).last ys) :
    m.Steps s (xs ++ ys) := by
  induction xs generalizing s with
  | nil => simpa [Trace.last] using hy
  | cons step rest ih =>
    simp only [List.cons_append, Model.Steps] at hx ⊢
    refine ⟨hx.1, ih hx.2 ?_⟩
    rw [Trace.last_cons] at hy
    exact hy

private theorem last_append_singleton (init : S) (xs : List (L × S)) (step : L × S) :
    (Trace.mk init (xs ++ [step])).last = step.2 := by
  simp [Trace.last, List.getLast?_append]

/-- Soundness invariant for `seen` flags directly over `m.toSpec.Reachable`: any `true` bit at a
`.sometimes` index is witnessed by a state reachable in `m.toSpec`. -/
def SeenValid (m : Model S L) (props : List (Property S)) (seen : List Bool) : Prop :=
  seen.length = props.length ∧
    ∀ i (h : i < props.length),
      match props[i] with
      | .sometimes _ p => seen[i]? = some true → ∃ s, m.toSpec.Reachable s ∧ p s = true
      | .always .. => True

private theorem seenValid_init (m : Model S L) (props : List (Property S)) :
    SeenValid m props (props.map fun _ => false) := by
  refine ⟨by simp, fun i hi => ?_⟩
  split
  · intro h; simp [hi] at h
  · trivial

private theorem seenValid_reach {m : Model S L} {props : List (Property S)} {seen : List Bool}
    {s : S} (hseen : SeenValid m props seen) (hreach : m.toSpec.Reachable s) :
    SeenValid m props (fuzzReach props s seen) := by
  refine ⟨by simp [fuzzReach, List.length_zipWith, hseen.1], fun i hi => ?_⟩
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

/-- Soundness invariant for a `DstFailure` directly over `m.toSpec`. -/
def DstFailureValid (m : Model S L) (props : List (Property S)) (f : DstFailure S L) : Prop :=
  f.trace.Valid m ∧ m.toSpec.Reachable f.trace.last ∧
    ∃ p, Property.always f.property p ∈ props ∧ p f.trace.last = false

private theorem dstWalkSteps_sound (m : Model S L) (props : List (Property S))
    (policy : Dst.Policy S L) (shrinker : (S → Bool) → Trace S L → Trace S L)
    (hshrink : ∀ p t, t.Valid m → p t.last = false →
      (shrinker p t).Valid m ∧ p (shrinker p t).last = false)
    (profileName : String) (seed : Nat) (init : S) (hinit : init ∈ m.init) :
    ∀ (fuel taken : Nat) (gen : StdGen) (s : S) (revPath : List (L × S)) (baseSteps : Nat)
      (seen : List Bool),
      m.Steps init revPath.reverse →
      (Trace.mk init revPath.reverse).last = s →
      m.toSpec.Reachable s →
      SeenValid m props seen →
      SeenValid m props
        (dstWalkSteps m props policy shrinker profileName seed init fuel taken gen s revPath
          baseSteps seen).seen ∧
      ∀ f,
        (dstWalkSteps m props policy shrinker profileName seed init fuel taken gen s revPath
          baseSteps seen).failure = some f →
          DstFailureValid m props f
  | 0, _, _, _, _, _, _, _, _, _, hseen => ⟨hseen, fun _ hf => by cases hf⟩
  | fuel + 1, taken, gen, s, revPath, baseSteps, seen, hsteps, hlast, hreach, hseen => by
    unfold dstWalkSteps
    dsimp only
    cases hpick : pickWeighted (policy taken s) gen (m.next s) with
    | mk picked gen' =>
      cases picked with
      | none => exact ⟨hseen, fun _ hf => by cases hf⟩
      | some step =>
        rcases step with ⟨l, next⟩
        have hmem : (l, next) ∈ m.next s := pickWeighted_mem hpick
        have hreach' : m.toSpec.Reachable next := hreach.step hmem
        have hsteps' : m.Steps init ((l, next) :: revPath).reverse := by
          rw [List.reverse_cons]
          exact steps_append hsteps (by rw [hlast]; exact ⟨hmem, trivial⟩)
        have hlast' : (Trace.mk init ((l, next) :: revPath).reverse).last = next := by
          rw [List.reverse_cons, last_append_singleton]
        have hseen' := seenValid_reach hseen hreach'
        dsimp only
        cases hv : fuzzViolatedWith props next with
        | some pair =>
          rcases pair with ⟨property, pred⟩
          obtain ⟨hpmem, hpf⟩ := fuzzViolatedWith_some hv
          refine ⟨hseen', fun f hf => ?_⟩
          cases hf
          have hrawValid : (Trace.mk init ((l, next) :: revPath).reverse).Valid m := ⟨hinit, hsteps'⟩
          have hrawFalse : pred (Trace.mk init ((l, next) :: revPath).reverse).last = false := by
            rw [hlast']; exact hpf
          obtain ⟨hsv, hsf⟩ := hshrink pred _ hrawValid hrawFalse
          exact ⟨hsv, hsv.reachable_toSpec, pred, hpmem, hsf⟩
        | none =>
          exact dstWalkSteps_sound m props policy shrinker hshrink profileName seed init hinit
            fuel (taken + 1) gen' next ((l, next) :: revPath) baseSteps (fuzzReach props next seen)
            hsteps' hlast' hreach' hseen'

private theorem dstRunOne_sound (m : Model S L) (props : List (Property S))
    (policyFor : Nat → String × Dst.Policy S L) (shrinker : (S → Bool) → Trace S L → Trace S L)
    (hshrink : ∀ p t, t.Valid m → p t.last = false →
      (shrinker p t).Valid m ∧ p (shrinker p t).last = false)
    (maxSteps seed : Nat) (walk : DstWalk S L)
    (hseen : SeenValid m props walk.seen)
    (hfail : ∀ f, walk.failure = some f → DstFailureValid m props f) :
    SeenValid m props (dstRunOne m props policyFor shrinker maxSteps seed walk).seen ∧
      ∀ f, (dstRunOne m props policyFor shrinker maxSteps seed walk).failure = some f →
        DstFailureValid m props f := by
  unfold dstRunOne
  dsimp only
  split
  · exact ⟨hseen, hfail⟩
  · split
    · exact ⟨hseen, hfail⟩
    · next init hget =>
      have hinit : init ∈ m.init := List.mem_of_getElem? hget
      have hreach : m.toSpec.Reachable init := .init hinit
      have hseen' := seenValid_reach hseen hreach
      split
      · next property pred hv =>
        refine ⟨hseen', fun f hf => ?_⟩
        cases hf
        obtain ⟨hpmem, hpf⟩ := fuzzViolatedWith_some hv
        exact ⟨⟨hinit, trivial⟩, hreach, pred, hpmem, hpf⟩
      · exact dstWalkSteps_sound m props (policyFor seed).2 shrinker hshrink (policyFor seed).1
          seed init hinit maxSteps 0 _ init [] walk.steps (fuzzReach props init walk.seen)
          trivial rfl hreach hseen'

private theorem dstRuns_sound (m : Model S L) (props : List (Property S))
    (policyFor : Nat → String × Dst.Policy S L) (shrinker : (S → Bool) → Trace S L → Trace S L)
    (hshrink : ∀ p t, t.Valid m → p t.last = false →
      (shrinker p t).Valid m ∧ p (shrinker p t).last = false)
    (maxSteps : Nat) :
    ∀ (rem seed done : Nat) (walk : DstWalk S L),
      SeenValid m props walk.seen →
      (∀ f, walk.failure = some f → DstFailureValid m props f) →
      SeenValid m props (dstRuns m props policyFor shrinker maxSteps rem seed done walk).2.seen ∧
        ∀ f, (dstRuns m props policyFor shrinker maxSteps rem seed done walk).2.failure = some f →
          DstFailureValid m props f
  | 0, _, _, _, hseen, hfail => ⟨hseen, hfail⟩
  | rem + 1, seed, done, walk, hseen, hfail => by
    unfold dstRuns
    have hstep := dstRunOne_sound m props policyFor shrinker hshrink maxSteps seed walk hseen hfail
    dsimp only
    split
    · exact hstep
    · exact dstRuns_sound m props policyFor shrinker hshrink maxSteps rem (seed + 1) (done + 1) _
        hstep.1 hstep.2

private theorem dstEngine_walk_sound (m : Model S L) (props : List (Property S))
    (policyFor : Nat → String × Dst.Policy S L) (shrinker : (S → Bool) → Trace S L → Trace S L)
    (hshrink : ∀ p t, t.Valid m → p t.last = false →
      (shrinker p t).Valid m ∧ p (shrinker p t).last = false)
    (runs maxSteps firstSeed : Nat) :
    let initWalk : DstWalk S L := { seen := props.map fun _ => false }
    let walk := (if m.init.isEmpty then (0, initWalk)
      else dstRuns m props policyFor shrinker maxSteps runs firstSeed 0 initWalk).2
    SeenValid m props walk.seen ∧ ∀ f, walk.failure = some f → DstFailureValid m props f := by
  dsimp only
  split
  · exact ⟨seenValid_init m props, fun _ hf => by cases hf⟩
  · exact dstRuns_sound m props policyFor shrinker hshrink maxSteps runs firstSeed 0
      { seen := props.map fun _ => false } (seenValid_init m props) (fun _ hf => by cases hf)

theorem dstEngine_sound_spec (m : Model S L) (props : List (Property S))
    (policyFor : Nat → String × Dst.Policy S L) (shrinker : (S → Bool) → Trace S L → Trace S L)
    (hshrink : ∀ p t, t.Valid m → p t.last = false →
      (shrinker p t).Valid m ∧ p (shrinker p t).last = false)
    (runs maxSteps firstSeed : Nat) {f : DstFailure S L}
    (h : (dstEngine m props policyFor shrinker runs maxSteps firstSeed).failure = some f) :
    f.trace.Valid m ∧ m.toSpec.Reachable f.trace.last ∧
      ∃ p, Property.always f.property p ∈ props ∧ p f.trace.last = false :=
  (dstEngine_walk_sound m props policyFor shrinker hshrink runs maxSteps firstSeed).2 f h

theorem dstEngine_reached_spec (m : Model S L) (props : List (Property S))
    (policyFor : Nat → String × Dst.Policy S L) (shrinker : (S → Bool) → Trace S L → Trace S L)
    (hshrink : ∀ p t, t.Valid m → p t.last = false →
      (shrinker p t).Valid m ∧ p (shrinker p t).last = false)
    (runs maxSteps firstSeed : Nat) {name : String} {p : S → Bool}
    (hmem : Property.sometimes name p ∈ props)
    (hreached : name ∉ (dstEngine m props policyFor shrinker runs maxSteps firstSeed).unreached) :
    ∃ s, m.toSpec.Reachable s ∧ p s = true := by
  have hres := dstEngine_walk_sound m props policyFor shrinker hshrink runs maxSteps firstSeed
  let initWalk : DstWalk S L := { seen := props.map fun _ => false }
  let walk := (if m.init.isEmpty then (0, initWalk)
    else dstRuns m props policyFor shrinker maxSteps runs firstSeed 0 initWalk).2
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
    simp only [dstEngine, List.mem_filterMap]
    have hzipLen : i < (props.zip walk.seen).length := by simp only [List.length_zip]; omega
    refine ⟨(props.zip walk.seen)[i], List.getElem_mem hzipLen, ?_⟩
    simp [List.getElem_zip, hval, hprop]

private theorem cfgShrinker_sound [BEq L] (m : Model S L) (cfg : Dst.Config) :
    ∀ p t, t.Valid m → p t.last = false →
      ((if cfg.shrink then fun p t => shrinkTrace m p t cfg.shrinkBudget else fun _ t => t) p t).Valid m ∧
      p ((if cfg.shrink then fun p t => shrinkTrace m p t cfg.shrinkBudget else fun _ t => t) p t).last = false := by
  intro p t hv hf
  split
  · have ⟨hsv, hsf, _⟩ := shrinkTrace_sound hv hf cfg.shrinkBudget
    exact ⟨hsv, hsf⟩
  · exact ⟨hv, hf⟩

/-- **Every failure reported by `Check.dstWithPolicy` (shrunk or raw) reaches a violating state
in `m.toSpec`.** -/
theorem dstWithPolicy_sound_spec [BEq L] (m : Model S L) (props : List (Property S))
    (policy : Dst.Policy S L) (cfg : Dst.Config) {f : DstFailure S L}
    (h : (dstWithPolicy m props policy cfg).failure = some f) :
    f.trace.Valid m ∧ m.toSpec.Reachable f.trace.last ∧
      ∃ p, Property.always f.property p ∈ props ∧ p f.trace.last = false :=
  dstEngine_sound_spec m props _ _ (cfgShrinker_sound m cfg) cfg.runs cfg.maxSteps cfg.firstSeed h

/-- **Every `sometimes` property not listed in `unreached` by `Check.dstWithPolicy` is witnessed
by a state reachable in `m.toSpec`.** -/
theorem dstWithPolicy_reached_spec [BEq L] (m : Model S L) (props : List (Property S))
    (policy : Dst.Policy S L) (cfg : Dst.Config) {name : String} {p : S → Bool}
    (hmem : Property.sometimes name p ∈ props)
    (hreached : name ∉ (dstWithPolicy m props policy cfg).unreached) :
    ∃ s, m.toSpec.Reachable s ∧ p s = true :=
  dstEngine_reached_spec m props _ _ (cfgShrinker_sound m cfg) cfg.runs cfg.maxSteps cfg.firstSeed
    hmem hreached

/-- **Every failure reported by `Check.dstWithRole` (shrunk or raw) reaches a violating state
in `m.toSpec`.** -/
theorem dstWithRole_sound_spec [BEq L] (m : Model S L) (props : List (Property S))
    (role : L → Dst.Role) (cfg : Dst.Config) {f : DstFailure S L}
    (h : (dstWithRole m props role cfg).failure = some f) :
    f.trace.Valid m ∧ m.toSpec.Reachable f.trace.last ∧
      ∃ p, Property.always f.property p ∈ props ∧ p f.trace.last = false :=
  dstEngine_sound_spec m props _ _ (cfgShrinker_sound m cfg) cfg.runs cfg.maxSteps cfg.firstSeed h

/-- **Every `sometimes` property not listed in `unreached` by `Check.dstWithRole` is witnessed
by a state reachable in `m.toSpec`.** -/
theorem dstWithRole_reached_spec [BEq L] (m : Model S L) (props : List (Property S))
    (role : L → Dst.Role) (cfg : Dst.Config) {name : String} {p : S → Bool}
    (hmem : Property.sometimes name p ∈ props)
    (hreached : name ∉ (dstWithRole m props role cfg).unreached) :
    ∃ s, m.toSpec.Reachable s ∧ p s = true :=
  dstEngine_reached_spec m props _ _ (cfgShrinker_sound m cfg) cfg.runs cfg.maxSteps cfg.firstSeed
    hmem hreached

/-- **Every failure reported by `Check.dst` (shrunk or raw) reaches a violating state in
`m.toSpec`.** -/
theorem dst_sound_spec [BEq L] (m : Model S L) (props : List (Property S))
    (labelKind : L → String) (cfg : Dst.Config) {f : DstFailure S L}
    (h : (dst m props labelKind cfg).failure = some f) :
    f.trace.Valid m ∧ m.toSpec.Reachable f.trace.last ∧
      ∃ p, Property.always f.property p ∈ props ∧ p f.trace.last = false :=
  dstEngine_sound_spec m props _ _ (cfgShrinker_sound m cfg) cfg.runs cfg.maxSteps cfg.firstSeed h

/-- **Every `sometimes` property not listed in `unreached` by `Check.dst` is witnessed by a state
reachable in `m.toSpec`.** -/
theorem dst_reached_spec [BEq L] (m : Model S L) (props : List (Property S))
    (labelKind : L → String) (cfg : Dst.Config) {name : String} {p : S → Bool}
    (hmem : Property.sometimes name p ∈ props)
    (hreached : name ∉ (dst m props labelKind cfg).unreached) :
    ∃ s, m.toSpec.Reachable s ∧ p s = true :=
  dstEngine_reached_spec m props _ _ (cfgShrinker_sound m cfg) cfg.runs cfg.maxSteps cfg.firstSeed
    hmem hreached

/-- **Every failure reported by `Check.dst` (shrunk or raw) is a genuine execution trace of `m`**
starting in `m.init` and ending in a state that violates the named `always` property. -/
theorem dst_failure_valid [BEq L] (m : Model S L) (props : List (Property S))
    (labelKind : L → String) (cfg : Dst.Config) {f : DstFailure S L}
    (h : (dst m props labelKind cfg).failure = some f) :
    f.trace.Valid m ∧ ∃ p, Property.always f.property p ∈ props ∧ p f.trace.last = false :=
  let ⟨hv, _, hp⟩ := dst_sound_spec m props labelKind cfg h
  ⟨hv, hp⟩

/-- **Every `sometimes` property not listed in `unreached` is witnessed by a reachable state of
`m`.** -/
theorem dst_reached_sound [BEq L] (m : Model S L) (props : List (Property S))
    (labelKind : L → String) (cfg : Dst.Config) {name : String} {p : S → Bool}
    (hmem : Property.sometimes name p ∈ props)
    (hreached : name ∉ (dst m props labelKind cfg).unreached) :
    ∃ s, m.Reachable (fun _ => true) s ∧ p s = true :=
  let ⟨s, hs, hp⟩ := dst_reached_spec m props labelKind cfg hmem hreached
  ⟨s, (m.reachable_iff_toSpec s).mpr hs, hp⟩

/-- **Every failure reported by `Check.fuzzModel` is a genuine execution trace of `m`** starting
in `m.init` and ending in a state that violates the named `always` property. -/
theorem fuzzModel_failure_valid (m : Model S L) (props : List (Property S))
    (runs maxSteps firstSeed : Nat) {f : FuzzFailure S L}
    (h : (fuzzModel m props runs maxSteps firstSeed).failure = some f) :
    f.trace.Valid m ∧ ∃ p, Property.always f.property p ∈ props ∧ p f.trace.last = false :=
  let ⟨hv, _, hp⟩ := dstEngine_sound_spec m props _ _ (fun _ _ hv hf => ⟨hv, hf⟩)
    runs maxSteps firstSeed h
  ⟨hv, hp⟩

/-- **Every `sometimes` property not listed in `unreached` by `Check.fuzzModel` is witnessed by
a reachable state of `m`.** -/
theorem fuzzModel_reached_sound (m : Model S L) (props : List (Property S))
    (runs maxSteps firstSeed : Nat) {name : String} {p : S → Bool}
    (hmem : Property.sometimes name p ∈ props)
    (hreached : name ∉ (fuzzModel m props runs maxSteps firstSeed).unreached) :
    ∃ s, m.Reachable (fun _ => true) s ∧ p s = true :=
  let ⟨s, hs, hp⟩ := dstEngine_reached_spec m props _ _ (fun _ _ hv hf => ⟨hv, hf⟩)
    runs maxSteps firstSeed hmem hreached
  ⟨s, (m.reachable_iff_toSpec s).mpr hs, hp⟩

end Lanes.Check
