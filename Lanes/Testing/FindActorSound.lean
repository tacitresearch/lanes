/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Testing.FindActor

/-! A counterexample found for an actor refutes `Actor.Inductive`, and a search that ended without one leaves none among what it tried. -/

@[expose] public section

namespace Lanes.Find.Actor

variable {S Msg Eff Id : Type}

/-- **A counterexample is a real one**: the clauses are not an inductive invariant of the actor,
which is what `actor_invariant` proves. -/
theorem Counterexample.refutes {A : Lanes.Actor S Msg Eff Id} {cs : List (Clause S)}
    (e : Counterexample A cs) : ¬ A.Inductive (All cs) := fun h =>
  match e with
  | .init breaks => breaks h.init
  | .step c s m holds breaks => breaks (h.step c s m holds)
  | .recover t s holds breaks => breaks (h.recover t s holds)

namespace Problem

variable (p : Problem S Msg Eff Id) [DecidableEq S]

/-- Every step and restart tried from `s` keeps the clauses, if they hold of it. -/
def Keeps (s : S) : Prop :=
  All p.clauses s →
    (∀ m ∈ p.messages, ∀ c ∈ p.contexts, All p.clauses (p.actor.stepAt c s m).1)
    ∧ ∀ t ∈ p.moments, All p.clauses (p.actor.recoverAt t s).1

theorem tryStep_over {s : S} {holds : All p.clauses s} {t : p.Found} {c : Ctx Id} {m : Msg}
    (h : (p.tryStep s holds t c m).over = false) :
    t.over = false ∧ All p.clauses (p.actor.stepAt c s m).1 := by
  simp only [tryStep] at h
  split at h
  · next ht => simp [ht] at h
  · next ht =>
    refine ⟨by simpa using ht, ?_⟩
    split at h
    · next hs => rw [hs] at h; cases h
    split at h
    · next hb => exact hb
    · simp [Tally.over] at h

theorem tryRecover_over {s : S} {holds : All p.clauses s} {t : p.Found} {moment : Moment}
    (h : (p.tryRecover s holds t moment).over = false) :
    t.over = false ∧ All p.clauses (p.actor.recoverAt moment s).1 := by
  simp only [tryRecover] at h
  split at h
  · next ht => simp [ht] at h
  · next ht =>
    refine ⟨by simpa using ht, ?_⟩
    split at h
    · next hs => rw [hs] at h; cases h
    split at h
    · next hb => exact hb
    · simp [Tally.over] at h

theorem fromState_keeps {t : p.Found} {s : S} (h : (p.fromState t s).over = false) :
    t.over = false ∧ p.Keeps s := by
  simp only [fromState] at h
  split at h
  · next ht => simp [ht] at h
  · next ht =>
    refine ⟨by simpa using ht, fun holds => ?_⟩
    simp only [holds, ↓reduceDIte] at h
    have inner : ∀ m t, (p.contexts.foldl (init := t) fun t c => p.tryStep s holds t c m).over = false →
        t.over = false ∧ ∀ c ∈ p.contexts, ∃ t', (p.tryStep s holds t' c m).over = false :=
      fun m t h => foldl_over (fun _ _ h => (p.tryStep_over h).1) h
    obtain ⟨hm, hr⟩ := foldl_over (fun _ _ h => (p.tryRecover_over h).1) h
    obtain ⟨-, hs⟩ := foldl_over (fun _ m h => (inner m _ h).1) hm
    refine ⟨fun m hm c hc => ?_, fun moment hmo => ?_⟩
    · obtain ⟨t, ht⟩ := hs m hm
      obtain ⟨t, ht⟩ := (inner m t ht).2 c hc
      exact (p.tryStep_over ht).2
    · obtain ⟨t, ht⟩ := hr moment hmo
      exact (p.tryRecover_over ht).2

/-- **None among what was tried.** A search that found no counterexample and did not stop: the
clauses hold at `init`, and from every state of `states` they hold of, every step of a message of
`messages` at a context of `contexts`, and every restart at a moment of `moments`, keeps them. -/
theorem search_none (hfound : p.search.found = none) (hstop : p.search.stopped = false) :
    All p.clauses p.actor.init ∧ ∀ s ∈ p.states, p.Keeps s := by
  have h : p.search.over = false := by simp [Tally.over, hfound, hstop]
  simp only [search] at h
  split at h
  · next hinit =>
    refine ⟨hinit, fun s hs => ?_⟩
    obtain ⟨-, hall⟩ := foldl_over (fun _ _ h => (p.fromState_keeps h).1) h
    obtain ⟨t, ht⟩ := hall s hs
    exact (p.fromState_keeps ht).2
  · simp [Tally.over] at h

end Problem

end Lanes.Find.Actor
