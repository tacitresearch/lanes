/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Check.Lasso

/-!
# A lasso the search reports is a fair run that waits forever

- `Lasso.check_sound`: a lasso `Lasso.check` accepts, of a model whose `==` on states, labels
  and obligations is equality, unrolls into an infinite run of the model that is fair and in
  which `q` never holds after a state where `p` holds.
- `live_starved`: a lasso `Check.live` reports is one `Lasso.check` accepted, for one of the
  properties it was given, under the fairness it was given.

The run is the stem, then the loop forever; an empty loop stutters. `Model.Run.Fair` is
`System.Run.Fair` stated for any model: an obligation due at every position from some point on,
and never restarted, is taken.
-/

@[expose] public section

namespace Lanes.Check

variable {S L O : Type}

/-- An infinite run of a model: each position takes a transition of the model or stutters. -/
structure Model.Run (m : Model S L) where
  state : Nat → S
  label : Nat → Option L
  init : state 0 ∈ m.init
  step : ∀ n, (label n = none ∧ state (n + 1) = state n)
    ∨ ∃ l, label n = some l ∧ (l, state (n + 1)) ∈ m.next (state n)

/-- Weak fairness to each obligation: one due at every position from some point on, and
restarted by none of their steps, is taken at one of them. -/
def Model.Run.Fair {m : Model S L} (f : Fairness S L O) (r : m.Run) : Prop :=
  ∀ o n, (∀ k, n ≤ k → o ∈ f.due (r.state k)
      ∧ ∀ l, r.label k = some l → f.restarts (r.state k) l o = false) →
    ∃ k, n ≤ k ∧ ∃ l, r.label k = some l ∧ f.takes l o = true

/-- The run waits forever: a position where `p` holds, from which `q` never holds. -/
def LeadsTo.Violated {m : Model S L} (prop : LeadsTo S) (r : m.Run) : Prop :=
  ∃ n, prop.p (r.state n) = true ∧ ∀ k, n ≤ k → prop.q (r.state k) = false

theorem pathAt_zero (s : S) (steps : List (L × S)) : pathAt s steps 0 = s := rfl

theorem pathAt_cons_succ (s : S) (step : L × S) (steps : List (L × S)) {i : Nat}
    (h : i ≤ steps.length) : pathAt s (step :: steps) (i + 1) = pathAt step.2 steps i := by
  cases i with
  | zero => simp [pathAt]
  | succ i => simp [pathAt, List.getElem?_eq_getElem (show i < steps.length by omega)]

theorem pathAt_nil (s : S) (i : Nat) : pathAt s ([] : List (L × S)) i = s := by
  cases i <;> simp [pathAt]

theorem pathAt_succ {s : S} {steps : List (L × S)} {i : Nat} (h : i < steps.length) :
    pathAt s steps (i + 1) = steps[i].2 := by
  simp [pathAt, h]

/-- The position past the last step is the last state. -/
theorem pathAt_length (s : S) (steps : List (L × S)) :
    pathAt s steps steps.length = (steps.getLast?.map (·.2)).getD s := by
  induction steps generalizing s with
  | nil => rfl
  | cons step rest ih =>
    rw [List.length_cons, pathAt_cons_succ _ _ _ (Nat.le_refl _), ih]
    cases rest with
    | nil => rfl
    | cons _ _ => rw [List.getLast?_cons_cons]; simp [List.getLast?_cons]

theorem Trace.last_eq_pathAt (t : Trace S L) : t.last = pathAt t.init t.steps t.steps.length := by
  rw [pathAt_length]
  unfold Trace.last
  cases t.steps.getLast? <;> rfl

theorem Lasso.isPath_sound [BEq S] [LawfulBEq S] [BEq L] [LawfulBEq L] {m : Model S L} :
    ∀ {s : S} {steps : List (L × S)}, Lasso.isPath m s steps = true →
      ∀ i (h : i < steps.length), (steps[i].1, pathAt s steps (i + 1)) ∈ m.next (pathAt s steps i)
  | _, [], _, _, h => absurd h (by simp)
  | s, (l, s') :: rest, hpath, i, h => by
    simp only [Lasso.isPath, Bool.and_eq_true, List.any_eq_true, beq_iff_eq] at hpath
    obtain ⟨⟨x, hx, rfl, rfl⟩, hrest⟩ := hpath
    cases i with
    | zero => simpa [pathAt] using hx
    | succ i =>
      have h' : i < rest.length := by simpa using h
      rw [pathAt_cons_succ _ _ _ (by omega), pathAt_cons_succ _ _ _ (by omega)]
      exact Lasso.isPath_sound hrest i (by simpa using h)

/-- `(n + 1) % k` is one past `n % k`, or `0` where that is `k`. -/
theorem succ_mod_eq {n k : Nat} (hk : 0 < k) :
    (n + 1) % k = if n % k + 1 = k then 0 else n % k + 1 := by
  have hlt := Nat.mod_lt n hk
  have hdiv := Nat.mod_add_div n k
  split
  · next h =>
    have : n + 1 = k * (n / k + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
    rw [this, Nat.mul_mod_right]
  · next h =>
    have : n + 1 = (n % k + 1) + k * (n / k) := by omega
    rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]

namespace Lasso

variable (x : Lasso S L)

/-- The state at position `n` of the unrolled lasso. -/
def unrolledState (n : Nat) : S :=
  if n ≤ x.stem.steps.length then pathAt x.stem.init x.stem.steps n
  else pathAt x.stem.last x.loop ((n - x.stem.steps.length) % x.loop.length)

/-- The label taken at position `n` of the unrolled lasso. -/
def unrolledLabel (n : Nat) : Option L :=
  if n < x.stem.steps.length then x.stem.steps[n]?.map (·.1)
  else x.loop[(n - x.stem.steps.length) % x.loop.length]?.map (·.1)

variable {x}

/-- Past the stem the unrolled lasso goes round the loop. -/
theorem unrolledState_loop {n : Nat} (hn : x.stem.steps.length ≤ n) :
    x.unrolledState n = pathAt x.stem.last x.loop ((n - x.stem.steps.length) % x.loop.length) := by
  unfold unrolledState
  split
  · next h =>
    have : n = x.stem.steps.length := by omega
    subst this
    simp [Trace.last_eq_pathAt, pathAt_zero]
  · rfl

/-- Position `base + j` of the unrolled lasso, for a `base` a whole number of loops past the stem,
is the `j`th state of the loop. -/
theorem unrolled_at {q j : Nat} (hj : j < x.loop.length) :
    x.unrolledState (x.stem.steps.length + x.loop.length * q + j) = pathAt x.stem.last x.loop j
      ∧ x.unrolledLabel (x.stem.steps.length + x.loop.length * q + j) = some x.loop[j].1 := by
  have hmod : (x.stem.steps.length + x.loop.length * q + j - x.stem.steps.length) % x.loop.length
      = j := by
    rw [show x.stem.steps.length + x.loop.length * q + j - x.stem.steps.length
        = j + x.loop.length * q by omega, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj]
  refine ⟨by rw [unrolledState_loop (by omega), hmod], ?_⟩
  have hnot : ¬(x.stem.steps.length + x.loop.length * q + j < x.stem.steps.length) := by omega
  simp only [unrolledLabel, hnot, ite_false, hmod]
  simp [hj]

end Lasso

variable [BEq S] [LawfulBEq S] [BEq L] [LawfulBEq L]

/-- The steps of the unrolled lasso are transitions of the model, or stutters. -/
theorem Lasso.unrolled_step {m : Model S L} {x : Lasso S L}
    (hstem : Lasso.isPath m x.stem.init x.stem.steps = true)
    (hloop : Lasso.isPath m x.stem.last x.loop = true)
    (hclosed : x.loop.getLast?.all (fun step => step.2 == x.stem.last) = true) (n : Nat) :
    (x.unrolledLabel n = none ∧ x.unrolledState (n + 1) = x.unrolledState n)
      ∨ ∃ l, x.unrolledLabel n = some l ∧ (l, x.unrolledState (n + 1)) ∈ m.next (x.unrolledState n) := by
  by_cases hn : n < x.stem.steps.length
  · have h₁ : x.unrolledState n = pathAt x.stem.init x.stem.steps n := by
      simp [unrolledState, Nat.le_of_lt hn]
    have h₂ : x.unrolledState (n + 1) = pathAt x.stem.init x.stem.steps (n + 1) := by
      simp [unrolledState, Nat.succ_le_of_lt hn]
    refine .inr ⟨_, ?_, h₁ ▸ h₂ ▸ Lasso.isPath_sound hstem n hn⟩
    simp [unrolledLabel, hn]
  · have hn' : x.stem.steps.length ≤ n := by omega
    rw [Lasso.unrolledState_loop hn', Lasso.unrolledState_loop (by omega)]
    rcases Nat.eq_zero_or_pos x.loop.length with hk | hk
    · refine .inl ⟨?_, ?_⟩
      · simp [unrolledLabel, hn, List.eq_nil_of_length_eq_zero hk]
      · simp [List.eq_nil_of_length_eq_zero hk, pathAt_nil]
    · have hj := Nat.mod_lt (n - x.stem.steps.length) hk
      refine .inr ⟨x.loop[(n - x.stem.steps.length) % x.loop.length].1, ?_, ?_⟩
      · simp [unrolledLabel, hn, hj]
      · have hsucc : n + 1 - x.stem.steps.length = (n - x.stem.steps.length) + 1 := by omega
        rw [hsucc, succ_mod_eq hk]
        have hstep := Lasso.isPath_sound hloop _ hj
        split
        · next h =>
          rw [pathAt_zero]
          have hlast : pathAt x.stem.last x.loop x.loop.length = x.stem.last := by
            rw [pathAt_length]
            cases hget : x.loop.getLast? with
            | none => rfl
            | some step => simpa [hget] using hclosed
          have hend : pathAt x.stem.last x.loop
              ((n - x.stem.steps.length) % x.loop.length + 1) = x.stem.last := by
            rw [h, hlast]
          rw [hend] at hstep
          exact hstep
        · exact hstep

omit [BEq S] [LawfulBEq S] [BEq L] [LawfulBEq L] in
/-- The unrolled lasso is fair when its loop leaves no obligation unmet: an obligation due at
every position from some point on is due at each state of the loop, so a step of the loop takes
or restarts it. -/
theorem Lasso.unrolled_fair [BEq O] [LawfulBEq O] {x : Lasso S L} {f : Fairness S L O}
    (hunmet : f.unmet x.stem.last x.loop = []) (o : O) (n : Nat)
    (hdue : ∀ k, n ≤ k → o ∈ f.due (x.unrolledState k)
      ∧ ∀ l, x.unrolledLabel k = some l → f.restarts (x.unrolledState k) l o = false) :
    ∃ k, n ≤ k ∧ ∃ l, x.unrolledLabel k = some l ∧ f.takes l o = true := by
  have hnot : o ∉ f.unmet x.stem.last x.loop := by simp [hunmet]
  simp only [Fairness.unmet, List.mem_filter, not_and, Bool.and_eq_true, Bool.not_eq_true',
    List.all_eq_true, List.mem_range, List.contains_iff_mem, not_and] at hnot
  rcases Nat.eq_zero_or_pos x.loop.length with hK | hK
  · have hc := (hdue (x.stem.steps.length + n) (by omega)).1
    rw [Lasso.unrolledState_loop (by omega), List.eq_nil_of_length_eq_zero hK, pathAt_nil] at hc
    exact absurd (hnot hc (fun i hi => absurd hi (by simp [hK]))) (by simp [hK])
  · have hat := fun j (hj : j < x.loop.length) => Lasso.unrolled_at (x := x) (q := n) hj
    have hbase : n ≤ x.stem.steps.length + x.loop.length * n := by
      have := Nat.le_mul_of_pos_left n hK
      omega
    have hc : o ∈ f.due x.stem.last := by
      have := (hdue _ (Nat.le_add_right_of_le hbase (k := 0))).1
      rwa [(hat 0 hK).1, pathAt_zero] at this
    have hany := hnot hc fun j hj => by
      have := (hdue _ (Nat.le_add_right_of_le hbase (k := j))).1
      rwa [(hat j hj).1] at this
    simp only [Bool.not_eq_false, List.any_eq_true, List.mem_range, Option.any_eq_true,
      Bool.or_eq_true] at hany
    obtain ⟨j, hj, step, hstep, htakes⟩ := hany
    have hstep' : step = x.loop[j] := by simpa [hj] using hstep.symm
    subst hstep'
    have hk := hdue _ (Nat.le_add_right_of_le hbase (k := j))
    rw [(hat j hj).1, (hat j hj).2] at hk
    refine ⟨_, Nat.le_add_right_of_le hbase, _, (hat j hj).2, ?_⟩
    rcases htakes with h | h
    · exact h
    · exact absurd h (by simp [hk.2 _ rfl])

/-- A lasso `Lasso.check` accepts, of a model whose `==` is equality, is an infinite fair run of
the model in which `q` never holds after a state where `p` holds. -/
theorem Lasso.check_sound [BEq O] [LawfulBEq O] {m : Model S L} {f : Fairness S L O}
    {prop : LeadsTo S} {x : Lasso S L} (h : x.check m f prop = true) :
    ∃ r : m.Run, r.Fair f ∧ prop.Violated r := by
  simp only [check, Bool.and_eq_true, List.any_eq_true, beq_iff_eq, decide_eq_true_eq,
    List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    List.isEmpty_iff] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨s₀, hs₀, hinit⟩, hstem⟩, hloop⟩, hclosed⟩, hp⟩, htrigger⟩, hstemq⟩, hloopq⟩,
    hunmet⟩ := h
  let r : m.Run :=
    { state := x.unrolledState
      label := x.unrolledLabel
      init := by simpa [Lasso.unrolledState, pathAt_zero, ← hinit] using hs₀
      step := Lasso.unrolled_step hstem hloop hclosed }
  refine ⟨r, fun o n hdue => Lasso.unrolled_fair hunmet o n hdue, ⟨x.trigger, ?_, fun k hk => ?_⟩⟩
  · simpa [r, Lasso.unrolledState, htrigger] using hp
  · show prop.q (x.unrolledState k) = false
    by_cases hkN : k ≤ x.stem.steps.length
    · simp only [Lasso.unrolledState, hkN, ite_true]
      rcases hstemq k (by omega) with hlt | hq
      · omega
      · exact hq
    · rw [Lasso.unrolledState_loop (by omega)]
      rcases Nat.eq_zero_or_pos x.loop.length with hK | hK
      · rw [List.eq_nil_of_length_eq_zero hK, pathAt_nil, Trace.last_eq_pathAt]
        rcases hstemq x.stem.steps.length (by omega) with hlt | hq
        · omega
        · exact hq
      · exact hloopq _ (Nat.mod_lt _ hK)

omit [LawfulBEq S] [LawfulBEq L] in
/-- A lasso `Check.live` reports is one `Lasso.check` accepted, for one of its properties. -/
theorem live_starved [Hashable S] [BEq O] {m : Model S L} {f : Fairness S L O}
    {props : List (LeadsTo S)} {opts : Options S} {name : String} {x : Lasso S L}
    (h : (live m f props opts).failure = some (.starved name x)) :
    ∃ prop ∈ props, prop.name = name ∧ x.check m f prop = true := by
  simp only [live] at h
  split at h
  · next prop x' hfound =>
    obtain ⟨⟨prop', found, finished⟩, hmem, hsome⟩ := List.exists_of_findSome?_eq_some hfound
    simp only [Option.map_eq_some_iff, Prod.mk.injEq] at hsome
    obtain ⟨_, _, rfl, rfl⟩ := hsome
    obtain ⟨prop'', hprop, heq⟩ := List.mem_map.mp hmem
    simp only [Prod.mk.injEq] at heq
    obtain ⟨rfl, -⟩ := heq
    split at h
    · next hcheck =>
      simp only [Option.some.injEq, LiveFailure.starved.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨_, hprop, rfl, hcheck⟩
    · simp at h
  · split at h <;> simp at h

end Lanes.Check
