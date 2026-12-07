/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Check.Fingerprint
public import Lanes.Check.SearchSound

/-!
# What a fingerprinted search reports is real

`Check.fingerprint` keeps hashes, not states, so a pass proves nothing about the states a
collision hid. What it reports does not depend on the hashes: a trace is replayed from the
recorded choices through `Model.next`, and the property, deadlock or witness is checked again on
the state the replay reaches.

- `fingerprint_violated`, `fingerprint_deadlock`, `fingerprint_witness`: the same statements as
  `search_violated`, `search_deadlock` and `search_witness`, for any hash.
- `fingerprint_ok_spec`: the combined soundness statement directly over `Model.constrainedSpec`.
-/

@[expose] public section

namespace Lanes.Check

variable {S L : Type} {m : Model S L} {constraint : S → Bool}

namespace Fingerprint

theorem replaySteps_valid : ∀ {s : S} {ks : List Nat} {steps : List (L × S)},
    replaySteps m constraint s ks = some steps → m.Reachable constraint s →
      m.Steps s steps ∧ m.Reachable constraint (Trace.mk s steps).last
  | s, [], steps, h, hs => by
    simp only [replaySteps, Option.some.injEq] at h
    subst h
    exact ⟨trivial, hs⟩
  | s, k :: ks, steps, h, hs => by
    simp only [replaySteps] at h
    split at h
    · rename_i l t hk
      split at h
      · rename_i ht
        obtain ⟨rest, hrest, rfl⟩ := Option.map_eq_some_iff.mp h
        have hmem : (l, t) ∈ m.next s := List.mem_of_getElem? hk
        obtain ⟨hsteps, hlast⟩ := replaySteps_valid hrest (.step hs hmem ht)
        exact ⟨⟨hmem, hsteps⟩, by rw [Trace.last_cons]; exact hlast⟩
      · simp at h
    · simp at h

/-- A replayed trace is a path of the model from an initial state, through states within the
constraint. -/
theorem replay_valid {ks : List Nat} {t : Trace S L} (h : replay m constraint ks = some t) :
    t.Valid m ∧ m.Reachable constraint t.last := by
  cases ks with
  | nil => simp [replay] at h
  | cons k ks =>
    simp only [replay] at h
    split at h
    · rename_i s hk
      split at h
      · rename_i hs
        obtain ⟨steps, hsteps, rfl⟩ := Option.map_eq_some_iff.mp h
        have hinit : s ∈ m.init := List.mem_of_getElem? hk
        obtain ⟨hvalid, hlast⟩ := replaySteps_valid hsteps (.init hinit hs)
        exact ⟨⟨hinit, hvalid⟩, hlast⟩
      · simp at h
    · simp at h

variable {props : List (Property S)} {opts : Options S}

theorem recheck_violated {f : Found} {t t' : Trace S L} {name : String}
    (h : recheck props opts m f t = some (.violated name t')) :
    t' = t ∧ ∃ p, .always name p ∈ props ∧ p t.last = false := by
  cases f with
  | deadlock _ =>
    simp only [recheck] at h
    split at h <;> simp at h
  | violated _ =>
    obtain ⟨prop, hprop, hsome⟩ := List.exists_of_findSome?_eq_some h
    cases prop with
    | sometimes _ _ => simp at hsome
    | always name' p =>
      simp only at hsome
      split at hsome
      · simp at hsome
      · rename_i hp
        simp only [Option.some.injEq, Failure.violated.injEq] at hsome
        obtain ⟨rfl, rfl⟩ := hsome
        exact ⟨rfl, p, hprop, by simpa using hp⟩

theorem recheck_deadlock {f : Found} {t t' : Trace S L}
    (h : recheck props opts m f t = some (.deadlock t')) :
    t' = t ∧ (∀ l s, (l, s) ∈ m.next t.last → opts.constraint s = false) ∧
      opts.terminal t.last = false := by
  cases f with
  | violated _ =>
    obtain ⟨prop, _, hsome⟩ := List.exists_of_findSome?_eq_some h
    cases prop with
    | sometimes _ _ => simp at hsome
    | always _ p =>
      simp only at hsome
      split at hsome <;> simp at hsome
  | deadlock _ =>
    simp only [recheck] at h
    split at h
    · rename_i hstuck
      simp only [Option.some.injEq, Failure.deadlock.injEq] at h
      subst h
      simp only [Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at hstuck
      exact ⟨rfl, fun l s hs => hstuck.1 (l, s) hs, hstuck.2⟩
    · simp at h

variable {st : Search S}

/-- A failure in the report, other than unreached properties, is one a replay showed. -/
theorem report_failure {fl : Failure S L} (h : (st.report m props opts).failure = some fl)
    (hfl : ∀ names, fl ≠ .unreached names) :
    ∃ f t, replay m opts.constraint (st.choicesTo st.parents.size f.record []) = some t ∧
      recheck props opts m f t = some fl := by
  simp only [Search.report] at h
  split at h
  · rename_i f' hf'
    obtain rfl := Option.some.inj h
    obtain ⟨f, _, hbind⟩ := Option.bind_eq_some_iff.mp hf'
    obtain ⟨t, ht, hre⟩ := Option.bind_eq_some_iff.mp hbind
    exact ⟨f, t, ht, hre⟩
  · split at h
    · simp at h
    · exact absurd (Option.some.inj h).symm (hfl _)

theorem report_violated {name : String} {t : Trace S L}
    (h : (st.report m props opts).failure = some (.violated name t)) :
    t.Valid m ∧ m.Reachable opts.constraint t.last ∧
      ∃ p, .always name p ∈ props ∧ p t.last = false := by
  obtain ⟨f, t', ht', hre⟩ := report_failure h (by simp)
  obtain ⟨rfl, hp⟩ := recheck_violated hre
  exact ⟨(replay_valid ht').1, (replay_valid ht').2, hp⟩

theorem report_deadlock {t : Trace S L}
    (h : (st.report m props opts).failure = some (.deadlock t)) :
    t.Valid m ∧ m.Reachable opts.constraint t.last ∧
      (∀ l s, (l, s) ∈ m.next t.last → opts.constraint s = false) ∧
      opts.terminal t.last = false := by
  obtain ⟨f, t', ht', hre⟩ := report_failure h (by simp)
  obtain ⟨rfl, hp⟩ := recheck_deadlock hre
  exact ⟨(replay_valid ht').1, (replay_valid ht').2, hp⟩

theorem report_witness {name : String} {t : Trace S L}
    (h : (name, t) ∈ (st.report m props opts).witnesses) :
    t.Valid m ∧ m.Reachable opts.constraint t.last ∧
      ∃ p, .sometimes name p ∈ props ∧ p t.last = true := by
  simp only [Search.report, List.mem_filterMap] at h
  obtain ⟨⟨prop, found⟩, hmem, hsome⟩ := h
  have hprop := List.of_mem_zip hmem |>.1
  cases prop with
  | always _ _ => simp at hsome
  | sometimes name' p =>
    cases found with
    | none => simp at hsome
    | some r =>
      obtain ⟨t', ht', hsome⟩ := Option.bind_eq_some_iff.mp hsome
      split at hsome
      · rename_i hp
        simp only [Option.some.injEq, Prod.mk.injEq] at hsome
        obtain ⟨rfl, rfl⟩ := hsome
        exact ⟨(replay_valid ht').1, (replay_valid ht').2, p, hprop, hp⟩
      · simp at hsome

end Fingerprint

variable [Hashable S] {props : List (Property S)} {opts : Options S} {labelName : L → String}
  {actions : List String}

/-- A violation a fingerprinted search reports is real, whatever the hash: its trace is a path
of the model through states that satisfy the constraint, and an `always` property of that name
is false in its last state. -/
theorem fingerprint_violated {name : String} {t : Trace S L}
    (h : (fingerprint m props opts labelName actions).failure = some (.violated name t)) :
    t.Valid m ∧ m.Reachable opts.constraint t.last ∧
      ∃ p, .always name p ∈ props ∧ p t.last = false :=
  Fingerprint.report_violated h

/-- A deadlock a fingerprinted search reports is real, whatever the hash. -/
theorem fingerprint_deadlock {t : Trace S L}
    (h : (fingerprint m props opts labelName actions).failure = some (.deadlock t)) :
    t.Valid m ∧ m.Reachable opts.constraint t.last ∧
      (∀ l s, (l, s) ∈ m.next t.last → opts.constraint s = false) ∧
      opts.terminal t.last = false :=
  Fingerprint.report_deadlock h

/-- A witness a fingerprinted search reports is real, whatever the hash. -/
theorem fingerprint_witness {name : String} {t : Trace S L}
    (h : (name, t) ∈ (fingerprint m props opts labelName actions).witnesses) :
    t.Valid m ∧ m.Reachable opts.constraint t.last ∧
      ∃ p, .sometimes name p ∈ props ∧ p t.last = true :=
  Fingerprint.report_witness h

/-- A fingerprinted report says so. -/
theorem fingerprint_fingerprinted :
    (fingerprint m props opts labelName actions).fingerprinted = true :=
  rfl

/-- A violation reported by `Check.fingerprint` reaches a violating state in
`m.constrainedSpec opts.constraint`. -/
theorem fingerprint_violated_spec {name : String} {t : Trace S L}
    (h : (fingerprint m props opts labelName actions).failure = some (.violated name t)) :
    t.Valid m ∧ (m.constrainedSpec opts.constraint).Reachable t.last ∧
      ∃ p, .always name p ∈ props ∧ p t.last = false := by
  obtain ⟨hval, hreach, hp⟩ := fingerprint_violated h
  exact ⟨hval, (m.reachable_iff_constrainedSpec opts.constraint t.last).mp hreach, hp⟩

/-- A deadlock reported by `Check.fingerprint` reaches a deadlocked state in
`m.constrainedSpec opts.constraint`. -/
theorem fingerprint_deadlock_spec {t : Trace S L}
    (h : (fingerprint m props opts labelName actions).failure = some (.deadlock t)) :
    t.Valid m ∧ (m.constrainedSpec opts.constraint).Reachable t.last ∧
      (∀ l s, ¬(m.constrainedSpec opts.constraint).Tr t.last l s) ∧
      opts.terminal t.last = false := by
  obtain ⟨hval, hreach, hstuck, hterm⟩ := fingerprint_deadlock h
  refine ⟨hval, (m.reachable_iff_constrainedSpec opts.constraint t.last).mp hreach, ?_, hterm⟩
  intro l s htr
  have := hstuck l s htr.1
  rw [htr.2] at this
  cases this

/-- A witness reported by `Check.fingerprint` reaches a witnessing state in
`m.constrainedSpec opts.constraint`. -/
theorem fingerprint_witness_spec {name : String} {t : Trace S L}
    (h : (name, t) ∈ (fingerprint m props opts labelName actions).witnesses) :
    t.Valid m ∧ (m.constrainedSpec opts.constraint).Reachable t.last ∧
      ∃ p, .sometimes name p ∈ props ∧ p t.last = true := by
  obtain ⟨hval, hreach, hp⟩ := fingerprint_witness h
  exact ⟨hval, (m.reachable_iff_constrainedSpec opts.constraint t.last).mp hreach, hp⟩

/-- Soundness of `Check.fingerprint` directly over `Model.constrainedSpec`: the report is always marked
`fingerprinted = true` (never claiming an exhaustive pass), and every reported violation, deadlock,
or witness is genuinely reachable in `m.constrainedSpec opts.constraint`. -/
theorem fingerprint_ok_spec :
    let r := fingerprint m props opts labelName actions
    r.fingerprinted = true ∧
    (∀ name t, r.failure = some (.violated name t) →
      t.Valid m ∧ (m.constrainedSpec opts.constraint).Reachable t.last ∧
        ∃ p, .always name p ∈ props ∧ p t.last = false) ∧
    (∀ t, r.failure = some (.deadlock t) →
      t.Valid m ∧ (m.constrainedSpec opts.constraint).Reachable t.last ∧
        (∀ l s, ¬(m.constrainedSpec opts.constraint).Tr t.last l s) ∧
        opts.terminal t.last = false) ∧
    (∀ name t, (name, t) ∈ r.witnesses →
      t.Valid m ∧ (m.constrainedSpec opts.constraint).Reachable t.last ∧
        ∃ p, .sometimes name p ∈ props ∧ p t.last = true) :=
  ⟨fingerprint_fingerprinted, fun _ _ h => fingerprint_violated_spec h,
   fun _ h => fingerprint_deadlock_spec h, fun _ _ h => fingerprint_witness_spec h⟩

end Lanes.Check
