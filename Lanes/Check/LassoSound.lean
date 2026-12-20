/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Check.Lasso

/-! A lasso the search reports is a fair run that waits forever. -/

@[expose] public section

namespace Lanes.Check

variable {S L O : Type}

structure Machine.Run (m : Machine S L) where
  state : Nat → S
  label : Nat → Option L
  init : state 0 ∈ m.init
  step : ∀ n, (label n = none ∧ state (n + 1) = state n)
    ∨ ∃ l, label n = some l ∧ (l, state (n + 1)) ∈ m.next (state n)

/-- Weak fairness to each obligation: one due at every position from some point on, and
restarted by none of their steps, is taken at one of them. -/
def Machine.Run.Fair {m : Machine S L} (f : Fairness S L O) (r : m.Run) : Prop :=
  ∀ o n, (∀ k, n ≤ k → o ∈ f.due (r.state k)
      ∧ ∀ l, r.label k = some l → f.restarts (r.state k) l o = false) →
    ∃ k, n ≤ k ∧ ∃ l, r.label k = some l ∧ f.takes l o = true

/-- The run waits forever: a position where `p` holds, from which `q` never holds. -/
def LivenessProp.Violated {m : Machine S L} (prop : LivenessProp S) (r : m.Run) : Prop :=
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

theorem Lasso.isPath_sound [BEq S] [LawfulBEq S] [BEq L] [LawfulBEq L] {m : Machine S L} :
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

def unrolledState (n : Nat) : S :=
  if n ≤ x.stem.steps.length then pathAt x.stem.init x.stem.steps n
  else pathAt x.stem.last x.loop ((n - x.stem.steps.length) % x.loop.length)

def unrolledLabel (n : Nat) : Option L :=
  if n < x.stem.steps.length then x.stem.steps[n]?.map (·.1)
  else x.loop[(n - x.stem.steps.length) % x.loop.length]?.map (·.1)

variable {x}

theorem unrolledState_loop {n : Nat} (hn : x.stem.steps.length ≤ n) :
    x.unrolledState n = pathAt x.stem.last x.loop ((n - x.stem.steps.length) % x.loop.length) := by
  unfold unrolledState
  split
  · next h =>
    have : n = x.stem.steps.length := by omega
    subst this
    simp [Trace.last_eq_pathAt, pathAt_zero]
  · rfl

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

theorem Lasso.unrolled_step {m : Machine S L} {x : Lasso S L}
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
theorem Lasso.check_sound [BEq O] [LawfulBEq O] {m : Machine S L} {f : Fairness S L O}
    {prop : LivenessProp S} {x : Lasso S L} (h : x.check m f prop = true) :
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
theorem live_starved [Hashable S] [BEq O] {m : Machine S L} {f : Fairness S L O}
    {props : List (LivenessProp S)} {opts : Options S} {name : String} {x : Lasso S L}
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
  · simp at h
  · split at h <;> simp at h

section Equiv

omit [BEq S] [LawfulBEq S] [BEq L] [LawfulBEq L]

/-- Every state of `r` satisfies `constraint`. -/
def Machine.Run.Constrained {m : Machine S L} (constraint : S → Bool) (r : m.Run) : Prop :=
  ∀ n, constraint (r.state n) = true

/-- State equality is invisible to the liveness check: equal states have equal successors whose
labels agree on fairness, and the constraint, due obligations and properties do not tell them
apart. -/
structure Machine.LiveRespects [BEq S] (m : Machine S L) (f : Fairness S L O) (constraint : S → Bool)
    (props : List (LivenessProp S)) : Prop where
  next : ∀ a b, (a == b) = true → ∀ l a', (l, a') ∈ m.next a →
    ∃ l' b', (l', b') ∈ m.next b ∧ (a' == b') = true
      ∧ (∀ o, f.takes l o = f.takes l' o)
      ∧ (∀ o, f.restarts a l o = f.restarts b l' o)
  due : ∀ a b, (a == b) = true → ∀ o, o ∈ f.due a ↔ o ∈ f.due b
  constraint : ∀ a b, (a == b) = true → constraint a = constraint b
  prop : ∀ prop ∈ props, ∀ a b, (a == b) = true → prop.p a = prop.p b ∧ prop.q a = prop.q b

theorem Model.LiveRespects.of_lawful [BEq S] [LawfulBEq S] (m : Machine S L) (f : Fairness S L O)
    (constraint : S → Bool) (props : List (LivenessProp S)) : m.LiveRespects f constraint props where
  next a b hab l a' ha' := by
    have h := eq_of_beq hab; subst h
    exact ⟨l, a', ha', BEq.rfl, fun _ => rfl, fun _ => rfl⟩
  due _ _ hab _ := eq_of_beq hab ▸ Iff.rfl
  constraint _ _ hab := eq_of_beq hab ▸ rfl
  prop _ _ _ _ hab := eq_of_beq hab ▸ ⟨rfl, rfl⟩

theorem Lasso.isPath_sound_equiv [BEq S] [BEq L] [LawfulBEq L] {m : Machine S L} :
    ∀ {s : S} {steps : List (L × S)}, Lasso.isPath m s steps = true →
      ∀ i (h : i < steps.length),
        ∃ t', (steps[i].1, t') ∈ m.next (pathAt s steps i) ∧ (t' == pathAt s steps (i + 1)) = true
  | _, [], _, _, h => absurd h (by simp)
  | s, (l, s') :: rest, hpath, i, h => by
    simp only [Lasso.isPath, Bool.and_eq_true, List.any_eq_true, beq_iff_eq] at hpath
    obtain ⟨⟨⟨l', t'⟩, hx, hl, ht⟩, hrest⟩ := hpath
    cases i with
    | zero =>
      subst hl
      exact ⟨t', by simpa [pathAt] using hx, by simpa [pathAt] using ht⟩
    | succ i =>
      have h' : i < rest.length := by simpa using h
      rw [pathAt_cons_succ _ _ _ (by omega), pathAt_cons_succ _ _ _ (by omega)]
      exact Lasso.isPath_sound_equiv hrest i h'

theorem Lasso.unrolled_step_equiv [BEq S] [EquivBEq S] [BEq L] [LawfulBEq L] {m : Machine S L}
    {x : Lasso S L}
    (hstem : Lasso.isPath m x.stem.init x.stem.steps = true)
    (hloop : Lasso.isPath m x.stem.last x.loop = true)
    (hclosed : x.loop.getLast?.all (fun step => step.2 == x.stem.last) = true) (n : Nat) :
    (x.unrolledLabel n = none ∧ x.unrolledState (n + 1) = x.unrolledState n)
      ∨ ∃ l t', x.unrolledLabel n = some l ∧ (l, t') ∈ m.next (x.unrolledState n)
        ∧ (t' == x.unrolledState (n + 1)) = true := by
  by_cases hn : n < x.stem.steps.length
  · have h₁ : x.unrolledState n = pathAt x.stem.init x.stem.steps n := by
      simp [unrolledState, Nat.le_of_lt hn]
    have h₂ : x.unrolledState (n + 1) = pathAt x.stem.init x.stem.steps (n + 1) := by
      simp [unrolledState, Nat.succ_le_of_lt hn]
    obtain ⟨t', hmem, heq⟩ := Lasso.isPath_sound_equiv hstem n hn
    exact .inr ⟨_, t', by simp [unrolledLabel, hn], h₁ ▸ hmem, h₂ ▸ heq⟩
  · have hn' : x.stem.steps.length ≤ n := by omega
    rw [Lasso.unrolledState_loop hn', Lasso.unrolledState_loop (by omega)]
    rcases Nat.eq_zero_or_pos x.loop.length with hk | hk
    · refine .inl ⟨?_, ?_⟩
      · simp [unrolledLabel, hn, List.eq_nil_of_length_eq_zero hk]
      · simp [List.eq_nil_of_length_eq_zero hk, pathAt_nil]
    · have hj := Nat.mod_lt (n - x.stem.steps.length) hk
      obtain ⟨t', hmem, heq⟩ := Lasso.isPath_sound_equiv hloop _ hj
      refine .inr ⟨x.loop[(n - x.stem.steps.length) % x.loop.length].1, t',
        by simp [unrolledLabel, hn, hj], hmem, ?_⟩
      have hsucc : n + 1 - x.stem.steps.length = (n - x.stem.steps.length) + 1 := by omega
      rw [hsucc, succ_mod_eq hk]
      split
      · next h =>
        rw [pathAt_zero]
        rw [h, pathAt_length] at heq
        cases hget : x.loop.getLast? with
        | none => simpa [hget] using heq
        | some step =>
          simp only [hget, Option.map_some, Option.getD_some] at heq
          have hlast : (step.2 == x.stem.last) = true := by simpa [hget] using hclosed
          exact BEq.trans heq hlast
      · exact heq

/-- A lasso `Lasso.check` accepts, of a model whose `==` is an equivalence respected by transitions,
fairness and the property, witnesses an infinite fair run of the model that violates `prop`. -/
theorem Lasso.check_sound_of_respects [BEq S] [EquivBEq S] [BEq L] [LawfulBEq L]
    [BEq O] [LawfulBEq O] {m : Machine S L} {f : Fairness S L O} {constraint : S → Bool}
    {props : List (LivenessProp S)} {prop : LivenessProp S} {x : Lasso S L}
    (hresp : m.LiveRespects f constraint props) (hprop : prop ∈ props)
    (h : x.check m f prop = true) :
    ∃ r : m.Run, r.Fair f ∧ prop.Violated r := by
  simp only [check, Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq,
    List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    List.isEmpty_iff] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨s₀, hs₀, hinit⟩, hstem⟩, hloop⟩, hclosed⟩, hp⟩, htrigger⟩, hstemq⟩, hloopq⟩,
    hunmet⟩ := h
  have hstep_ex : ∀ n s, (s == x.unrolledState n) = true →
      ∃ p : Option L × S,
        (p.2 == x.unrolledState (n + 1)) = true
        ∧ ((p.1 = none ∧ p.2 = s ∧ x.unrolledLabel n = none)
          ∨ ∃ l₀ l₁, x.unrolledLabel n = some l₀ ∧ p.1 = some l₁
            ∧ (l₁, p.2) ∈ m.next s
            ∧ (∀ o, f.takes l₀ o = f.takes l₁ o)
            ∧ (∀ o, f.restarts (x.unrolledState n) l₀ o = f.restarts s l₁ o)) := by
    intro n s hs
    rcases Lasso.unrolled_step_equiv hstem hloop hclosed n with ⟨hln, hst⟩ | ⟨l₀, t', hls, hmem, ht⟩
    · exact ⟨(none, s), hst ▸ hs, .inl ⟨rfl, rfl, hln⟩⟩
    · obtain ⟨l₁, s', hmem', hs', htakes, hrest⟩ :=
        hresp.next (x.unrolledState n) s (BEq.symm hs) l₀ t' hmem
      exact ⟨(some l₁, s'), BEq.trans (BEq.symm hs') ht,
        .inr ⟨l₀, l₁, hls, rfl, hmem', htakes, hrest⟩⟩
  let seq : (n : Nat) → { s : S // (s == x.unrolledState n) = true } :=
    Nat.rec
      ⟨s₀, by simpa [Lasso.unrolledState, pathAt_zero] using hinit⟩
      (fun n cur => ⟨(Classical.choose (hstep_ex n cur.1 cur.2)).2,
        (Classical.choose_spec (hstep_ex n cur.1 cur.2)).1⟩)
  let lbl : Nat → Option L := fun n => (Classical.choose (hstep_ex n (seq n).1 (seq n).2)).1
  have hspec : ∀ n,
      ((lbl n = none ∧ (seq (n + 1)).1 = (seq n).1 ∧ x.unrolledLabel n = none)
        ∨ ∃ l₀ l₁, x.unrolledLabel n = some l₀ ∧ lbl n = some l₁
          ∧ (l₁, (seq (n + 1)).1) ∈ m.next (seq n).1
          ∧ (∀ o, f.takes l₀ o = f.takes l₁ o)
          ∧ (∀ o, f.restarts (x.unrolledState n) l₀ o = f.restarts (seq n).1 l₁ o)) :=
    fun n => (Classical.choose_spec (hstep_ex n (seq n).1 (seq n).2)).2
  let r : m.Run :=
    { state := fun n => (seq n).1
      label := lbl
      init := hs₀
      step := fun n => by
        rcases hspec n with ⟨h1, h2, _⟩ | ⟨_, l₁, _, h1, h2, _, _⟩
        · exact .inl ⟨h1, h2⟩
        · exact .inr ⟨l₁, h1, h2⟩ }
  refine ⟨r, ?_, ⟨x.trigger, ?_, fun k hk => ?_⟩⟩
  · intro o n hdue
    have hdue' : ∀ k, n ≤ k → o ∈ f.due (x.unrolledState k)
        ∧ ∀ l, x.unrolledLabel k = some l → f.restarts (x.unrolledState k) l o = false := by
      intro k hk
      obtain ⟨hd, hr⟩ := hdue k hk
      refine ⟨(hresp.due _ _ (seq k).2 o).mp hd, fun l hl => ?_⟩
      rcases hspec k with ⟨_, _, hnone⟩ | ⟨l₀, l₁, hls, hlbl, _, _, hrest⟩
      · rw [hl] at hnone; cases hnone
      · rw [hl] at hls; cases hls
        rw [hrest o]
        exact hr l₁ hlbl
    obtain ⟨k, hk, l, hl, ht⟩ := Lasso.unrolled_fair hunmet o n hdue'
    rcases hspec k with ⟨_, _, hnone⟩ | ⟨l₀, l₁, hls, hlbl, _, htakes, _⟩
    · rw [hl] at hnone; cases hnone
    · rw [hl] at hls; cases hls
      exact ⟨k, hk, l₁, hlbl, by rwa [← htakes o]⟩
  · rw [(hresp.prop prop hprop _ _ (seq x.trigger).2).1]
    simpa [Lasso.unrolledState, htrigger] using hp
  · rw [(hresp.prop prop hprop _ _ (seq k).2).2]
    show prop.q (x.unrolledState k) = false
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

theorem Graph.edgesMatch_sound [BEq S] [BEq L] [LawfulBEq L] {states : Array S} :
    ∀ {xs : List (L × S)} {ys : List (L × Nat)},
      Graph.edgesMatch states xs ys = true →
      ∀ l s', (l, s') ∈ xs →
        ∃ k' t', (l, k') ∈ ys ∧ states[k']? = some t' ∧ (s' == t') = true
  | [], _, _, _, _, hmem => absurd hmem (by simp)
  | (l₀, s₀) :: xs, [], hmatch, _, _, _ => by simp [Graph.edgesMatch] at hmatch
  | (l₀, s₀) :: xs, (l₁, k₁) :: ys, hmatch, l, s', hmem => by
    simp only [Graph.edgesMatch, Bool.and_eq_true, beq_iff_eq] at hmatch
    obtain ⟨⟨hl, ht⟩, hrest⟩ := hmatch
    subst hl
    cases hget : states[k₁]? with
    | none => simp [hget] at ht
    | some t₁ =>
      simp only [hget] at ht
      rcases List.mem_cons.mp hmem with heq | hmem'
      · cases heq
        exact ⟨k₁, t₁, List.mem_cons_self, hget, ht⟩
      · obtain ⟨k', t', hky, hst, hs'⟩ := Graph.edgesMatch_sound hrest l s' hmem'
        exact ⟨k', t', List.mem_cons_of_mem _ hky, hst, hs'⟩

theorem Graph.certifyGraph_sound [BEq S] [EquivBEq S] [Hashable S] [BEq L] [LawfulBEq L]
    {m : Machine S L} {f : Fairness S L O} {opts : Options S} {props : List (LivenessProp S)}
    {g : Graph S L} {index : Std.HashMap (Hashed S) Nat}
    (hresp : m.LiveRespects f opts.constraint props)
    (hcert : g.certifyGraph m opts index = true)
    {r : m.Run} (hcon : r.Constrained opts.constraint) :
    ∃ idx : Nat → Nat, ∀ n,
      (∃ t, g.states[idx n]? = some t ∧ (r.state n == t) = true)
      ∧ ((r.label n = none ∧ idx (n + 1) = idx n)
        ∨ ∃ l l' t, r.label n = some l ∧ g.states[idx n]? = some t
          ∧ (l', idx (n + 1)) ∈ g.edges[idx n]?.getD []
          ∧ (∀ o, f.takes l o = f.takes l' o)
          ∧ (∀ o, f.restarts (r.state n) l o = f.restarts t l' o)) := by
  simp only [Graph.certifyGraph, Bool.and_eq_true, List.all_eq_true, List.mem_range] at hcert
  obtain ⟨hinit, hedges⟩ := hcert
  have hbase : ∃ (k : Nat), ∃ t, g.states[k]? = some t ∧ (r.state 0 == t) = true := by
    have h0 := hinit (r.state 0) r.init
    simp only [hcon 0, Bool.not_true, Bool.false_or] at h0
    split at h0
    · next k _ =>
      cases hst : g.states[k]? with
      | none => simp [hst] at h0
      | some t =>
        exact ⟨k, t, hst, by simpa [hst] using h0⟩
    · simp at h0
  have hstep_ex : ∀ n (k : Nat), (∃ t, g.states[k]? = some t ∧ (r.state n == t) = true) →
      ∃ (k' : Nat), (∃ t', g.states[k']? = some t' ∧ (r.state (n + 1) == t') = true)
        ∧ ((r.label n = none ∧ k' = k)
          ∨ ∃ l l' t, r.label n = some l ∧ g.states[k]? = some t
            ∧ (l', k') ∈ g.edges[k]?.getD []
            ∧ (∀ o, f.takes l o = f.takes l' o)
            ∧ (∀ o, f.restarts (r.state n) l o = f.restarts t l' o)) := by
    intro n k ⟨t, htk, hrt⟩
    rcases r.step n with ⟨hln, hst⟩ | ⟨l, hls, hmem⟩
    · exact ⟨k, ⟨t, htk, hst ▸ hrt⟩, .inl ⟨hln, rfl⟩⟩
    · obtain ⟨l', b', hmem', hb', htakes, hrest⟩ :=
        hresp.next (r.state n) t hrt l (r.state (n + 1)) hmem
      have hcb' : opts.constraint b' = true := by
        rw [← hresp.constraint _ _ hb']
        exact hcon (n + 1)
      have hklt : k < g.states.size := (Array.getElem?_eq_some_iff.mp htk).1
      have hek := hedges k hklt
      simp only [htk] at hek
      cases hes : g.edges[k]? with
      | none => simp [hes] at hek
      | some es =>
        simp only [hes] at hek
        have hmem_filt : (l', b') ∈ (m.next t).filter (fun (_, s') => opts.constraint s') :=
          List.mem_filter.mpr ⟨hmem', hcb'⟩
        obtain ⟨k', t', hke, htk', hbt'⟩ := Graph.edgesMatch_sound hek l' b' hmem_filt
        refine ⟨k', ⟨t', htk', BEq.trans hb' hbt'⟩,
          .inr ⟨l, l', t, hls, htk, by simpa [hes] using hke, htakes, hrest⟩⟩
  let seq : (n : Nat) → { k : Nat // ∃ t, g.states[k]? = some t ∧ (r.state n == t) = true } :=
    Nat.rec
      ⟨Classical.choose hbase, Classical.choose_spec hbase⟩
      (fun n cur => ⟨Classical.choose (hstep_ex n cur.1 cur.2),
        (Classical.choose_spec (hstep_ex n cur.1 cur.2)).1⟩)
  exact ⟨fun n => (seq n).1, fun n =>
    ⟨(seq n).2, (Classical.choose_spec (hstep_ex n (seq n).1 (seq n).2)).2⟩⟩

private theorem nat_antitone_stabilizes (a : Nat → Nat) (h : ∀ n, a (n + 1) ≤ a n) :
    ∃ N, ∀ n, N ≤ n → a n = a N := by
  suffices ∀ m (a : Nat → Nat), a 0 ≤ m → (∀ n, a (n + 1) ≤ a n) →
      ∃ N, ∀ n, N ≤ n → a n = a N from this (a 0) a (Nat.le_refl _) h
  intro m
  induction m with
  | zero =>
    intro a h0 hdec
    refine ⟨0, fun n _ => ?_⟩
    have hzero : ∀ k, a k = 0 := by
      intro k
      induction k with
      | zero => omega
      | succ k ih => have := hdec k; omega
    rw [hzero n, hzero 0]
  | succ m ih =>
    intro a h0 hdec
    by_cases hconst : ∀ n, a n = a 0
    · exact ⟨0, fun n _ => hconst n⟩
    · obtain ⟨k, hk⟩ := Classical.not_forall.mp hconst
      have hle : ∀ j, a j ≤ a 0 := by
        intro j
        induction j with
        | zero => exact Nat.le_refl _
        | succ j ihj => exact Nat.le_trans (hdec j) ihj
      have hlt : a k ≤ m := by have := hle k; omega
      obtain ⟨N, hN⟩ := ih (fun j => a (k + j)) hlt
        (fun j => by simpa [Nat.add_assoc] using hdec (k + j))
      refine ⟨k + N, fun n hn => ?_⟩
      have heq : n = k + (n - k) := by omega
      rw [heq]
      exact hN (n - k) (by omega)

theorem Lasso.certifyPass_sound [BEq S] [EquivBEq S] [Hashable S] [BEq L] [LawfulBEq L]
    [BEq O] [LawfulBEq O] {m : Machine S L} {f : Fairness S L O} {opts : Options S}
    {props : List (LivenessProp S)} {prop : LivenessProp S}
    {g : Graph S L} {index : Std.HashMap (Hashed S) Nat}
    {waiting : Array Bool} {compOf : Array Nat} {witness : Array (Option O)}
    (hresp : m.LiveRespects f opts.constraint props) (hprop : prop ∈ props)
    (hgraph : g.certifyGraph m opts index = true)
    (hpass : Lasso.certifyPass g f prop waiting compOf witness = true)
    {r : m.Run} (hcon : r.Constrained opts.constraint) (hfair : r.Fair f) :
    ¬ prop.Violated r := by
  intro ⟨t₀, hp, hq⟩
  obtain ⟨idx, hidx⟩ := Graph.certifyGraph_sound hresp hgraph hcon
  simp only [Lasso.certifyPass, List.all_eq_true, List.mem_range] at hpass
  have hvertex : ∀ (k : Nat) s, g.states[k]? = some s →
      (prop.p s = true → prop.q s = false → waiting[k]?.getD false = true)
      ∧ (waiting[k]?.getD false = true →
          ∃ (c : Nat), ∃ o, compOf[k]? = some c ∧ witness[c]? = some (some o) ∧ o ∈ f.due s
            ∧ ∀ l' (k' : Nat), (l', k') ∈ g.edges[k]?.getD [] →
                ∃ s', g.states[k']? = some s'
                  ∧ (prop.q s' = true ∨ (waiting[k']?.getD false = true
                      ∧ ∃ (c' : Nat), compOf[k']? = some c' ∧ c' ≤ c
                        ∧ (c' = c → f.takes l' o = false ∧ f.restarts s l' o = false)))) := by
    intro k s hks
    have hklt : k < g.states.size := (Array.getElem?_eq_some_iff.mp hks).1
    have hk := hpass k hklt
    simp only [hks, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hk
    obtain ⟨hstart, hwait⟩ := hk
    refine ⟨fun hps hqs => ?_, fun hw => ?_⟩
    · rcases hstart with h1 | h2
      · simp [hps, hqs] at h1
      · exact h2
    · rcases hwait with h1 | h2
      · rw [hw] at h1; cases h1
      · obtain ⟨_, hcomp⟩ := h2
        cases hc : compOf[k]? with
        | none => simp [hc] at hcomp
        | some c =>
          simp only [hc] at hcomp
          cases hwit : witness[c]? with
          | none => simp [hwit] at hcomp
          | some wo =>
            cases wo with
            | none => simp [hwit] at hcomp
            | some o =>
              simp only [hwit, Bool.and_eq_true, List.contains_iff_mem, List.all_eq_true] at hcomp
              obtain ⟨hdue, hedge⟩ := hcomp
              refine ⟨c, o, rfl, hwit, hdue, fun l' k' hmem => ?_⟩
              have he := hedge (l', k') hmem
              cases hks' : g.states[k']? with
              | none => simp [hks'] at he
              | some s' =>
                simp only [hks', Bool.or_eq_true] at he
                refine ⟨s', rfl, ?_⟩
                rcases he with hqs' | he'
                · exact .inl hqs'
                · right
                  simp only [Bool.and_eq_true] at he'
                  obtain ⟨hw', hc'⟩ := he'
                  refine ⟨hw', ?_⟩
                  cases hcomp' : compOf[k']? with
                  | none => simp [hcomp'] at hc'
                  | some c' =>
                    simp only [hcomp', Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true,
                      bne_iff_ne, ne_eq, Bool.not_eq_true'] at hc'
                    obtain ⟨hle, hsame⟩ := hc'
                    refine ⟨c', rfl, hle, fun heq => ?_⟩
                    rcases hsame with hne | ⟨ht, hr⟩
                    · exact absurd heq hne
                    · exact ⟨ht, hr⟩
  have hwaiting : ∀ d, waiting[idx (t₀ + d)]?.getD false = true := by
    intro d
    induction d with
    | zero =>
      obtain ⟨s₀, hs₀, heq₀⟩ := (hidx t₀).1
      have hps₀ : prop.p s₀ = true := by
        rw [← (hresp.prop prop hprop _ _ heq₀).1]; exact hp
      have hqs₀ : prop.q s₀ = false := by
        rw [← (hresp.prop prop hprop _ _ heq₀).2]; exact hq t₀ (Nat.le_refl _)
      exact (hvertex _ s₀ hs₀).1 hps₀ hqs₀
    | succ d ih =>
      obtain ⟨s, hs, _⟩ := (hidx (t₀ + d)).1
      rcases (hidx (t₀ + d)).2 with ⟨_, hsame⟩ | ⟨_, l', t, _, hst, hedge, _, _⟩
      · simpa only [← Nat.add_assoc, hsame] using ih
      · rw [hs] at hst; cases hst
        obtain ⟨_, _, _, _, _, hnext⟩ := (hvertex _ s hs).2 ih
        obtain ⟨s', hs', hcases⟩ := hnext l' (idx (t₀ + d + 1)) hedge
        obtain ⟨t', ht', heq'⟩ := (hidx (t₀ + d + 1)).1
        rw [hs'] at ht'; cases ht'
        rcases hcases with hqs' | ⟨hw', _⟩
        · have hqfalse : prop.q s' = false := by
            rw [← (hresp.prop prop hprop _ _ heq').2]
            exact hq (t₀ + d + 1) (by omega)
          rw [hqs'] at hqfalse; cases hqfalse
        · simpa only [← Nat.add_assoc] using hw'
  let compAt : Nat → Nat := fun d => compOf[idx (t₀ + d)]?.getD 0
  have hanti : ∀ d, compAt (d + 1) ≤ compAt d := by
    intro d
    obtain ⟨s, hs, _⟩ := (hidx (t₀ + d)).1
    obtain ⟨c, o, hc, _, _, hnext⟩ := (hvertex _ s hs).2 (hwaiting d)
    have hcd : compAt d = c := by simp [compAt, hc]
    rcases (hidx (t₀ + d)).2 with ⟨_, hsame⟩ | ⟨_, l', t, _, hst, hedge, _, _⟩
    · simp only [compAt, ← Nat.add_assoc, hsame]
      exact Nat.le_refl _
    · rw [hs] at hst; cases hst
      obtain ⟨s', hs', hcases⟩ := hnext l' (idx (t₀ + d + 1)) hedge
      obtain ⟨t', ht', heq'⟩ := (hidx (t₀ + d + 1)).1
      rw [hs'] at ht'; cases ht'
      rcases hcases with hqs' | ⟨_, c', hc', hle, _⟩
      · have hqfalse : prop.q s' = false := by
          rw [← (hresp.prop prop hprop _ _ heq').2]
          exact hq (t₀ + d + 1) (by omega)
        rw [hqs'] at hqfalse; cases hqfalse
      · have hcd' : compAt (d + 1) = c' := by
          simp only [compAt, ← Nat.add_assoc, hc', Option.getD_some]
        rw [hcd', hcd]; exact hle
  obtain ⟨D, hD⟩ := nat_antitone_stabilizes compAt hanti
  obtain ⟨sD, hsD, _⟩ := (hidx (t₀ + D)).1
  obtain ⟨cD, o, hcD, hwitD, _, _⟩ := (hvertex _ sD hsD).2 (hwaiting D)
  have hcompD : compAt D = cD := by simp [compAt, hcD]
  have hstuck : ∀ k, t₀ + D ≤ k →
      o ∈ f.due (r.state k)
      ∧ ∀ l, r.label k = some l → f.restarts (r.state k) l o = false ∧ f.takes l o = false := by
    intro k hk
    let d := k - t₀
    have hk_eq : k = t₀ + d := by omega
    have hdD : D ≤ d := by omega
    rw [hk_eq]
    obtain ⟨s, hs, heqs⟩ := (hidx (t₀ + d)).1
    obtain ⟨c, o', hc, hwit, hdue, hnext⟩ := (hvertex _ s hs).2 (hwaiting d)
    have hccD : c = cD := by
      have := hD d hdD
      simp only [compAt, hc, Option.getD_some, hcompD] at this
      exact this
    subst hccD
    have hoo' : o' = o := by
      rw [hwitD] at hwit
      simpa using hwit.symm
    rw [hoo'] at hdue hnext
    refine ⟨(hresp.due _ _ heqs o).mpr hdue, fun l hl => ?_⟩
    rcases (hidx (t₀ + d)).2 with ⟨hnone, _⟩ | ⟨l₁, l', t, hl₁, hst, hedge, htakes, hrest⟩
    · rw [hl] at hnone; cases hnone
    · rw [hl] at hl₁; cases hl₁
      rw [hs] at hst; cases hst
      obtain ⟨s', hs', hcases⟩ := hnext l' (idx (t₀ + d + 1)) hedge
      obtain ⟨t', ht', heq'⟩ := (hidx (t₀ + d + 1)).1
      rw [hs'] at ht'; cases ht'
      rcases hcases with hqs' | ⟨_, c', hc', _, hsame⟩
      · have hqfalse : prop.q s' = false := by
          rw [← (hresp.prop prop hprop _ _ heq').2]
          exact hq (t₀ + d + 1) (by omega)
        rw [hqs'] at hqfalse; cases hqfalse
      · have hc'eq : c' = c := by
          have := hD (d + 1) (by omega)
          simp only [compAt, ← Nat.add_assoc, hc', Option.getD_some, hcompD] at this
          exact this
        obtain ⟨htf, hrf⟩ := hsame hc'eq
        exact ⟨by rw [hrest o]; exact hrf, by rw [htakes o]; exact htf⟩
  obtain ⟨k, hk, l, hl, ht⟩ := hfair o (t₀ + D) fun k hk =>
    ⟨(hstuck k hk).1, fun l hl => ((hstuck k hk).2 l hl).1⟩
  have htf := ((hstuck k hk).2 l hl).2
  rw [ht] at htf
  cases htf

/-- A complete PASS of `Check.live` means no constrained fair run of the model violates any
checked leads-to property, for any equivalence relation `==` respected by the model, fairness,
constraint and properties. -/
theorem live_sound [BEq S] [EquivBEq S] [Hashable S] [BEq L] [LawfulBEq L]
    [BEq O] [LawfulBEq O] {m : Machine S L} {f : Fairness S L O}
    {props : List (LivenessProp S)} {opts : Options S}
    (hresp : m.LiveRespects f opts.constraint props)
    (hok : (live m f props opts).ok = true)
    {r : m.Run} (hcon : r.Constrained opts.constraint) (hfair : r.Fair f) :
    ∀ prop ∈ props, ¬ prop.Violated r := by
  intro prop hprop
  have ⟨hfail, hcomp⟩ : (live m f props opts).failure = none ∧ (live m f props opts).complete = true := by
    simp only [LiveReport.ok, LiveReport.verdict, beq_iff_eq] at hok
    cases hf : (live m f props opts).failure with
    | some failure =>
      cases failure <;> cases hc : (live m f props opts).complete <;> simp [hf, hc] at hok
    | none =>
      cases hc : (live m f props opts).complete with
      | false => simp [hf, hc] at hok
      | true => exact ⟨rfl, rfl⟩
  simp only [live] at hfail hcomp
  rw [Bool.and_eq_true, List.all_eq_true] at hcomp
  obtain ⟨hgcomp, hfound⟩ := hcomp
  have hcertg : (Graph.exploreRaw m opts).1.certifyGraph m opts (Graph.exploreRaw m opts).2 = true := by
    simp only [Graph.explore, Bool.and_eq_true] at hgcomp
    exact hgcomp.2
  have hcertg' : (Graph.explore m opts).certifyGraph m opts (Graph.exploreRaw m opts).2 = true := by
    simpa [Graph.explore, Graph.certifyGraph] using hcertg
  have hmem : (prop, findLasso (Graph.explore m opts) f prop) ∈
      props.map (fun prop => (prop, findLasso (Graph.explore m opts) f prop)) :=
    List.mem_map.mpr ⟨prop, hprop, rfl⟩
  have hfin : (findLasso (Graph.explore m opts) f prop).2 = true := hfound _ hmem
  have hnone : (findLasso (Graph.explore m opts) f prop).1 = none := by
    cases hfs : (props.map fun prop => (prop, findLasso (Graph.explore m opts) f prop)).findSome?
        (fun (prop, x, _) => x.map (prop, ·)) with
    | some pair =>
      cases pair with
      | mk p mx =>
        cases mx <;> simp [hfs] at hfail
    | none =>
      cases hx : (findLasso (Graph.explore m opts) f prop).1 with
      | none => rfl
      | some x =>
        have hsome := List.findSome?_eq_none_iff.mp hfs _ hmem
        simp [hx] at hsome
  simp only [findLasso] at hnone hfin
  cases hres : (findLassoRaw (Graph.explore m opts) f prop).1 with
  | some _ => simp [hres] at hnone
  | none =>
    simp only [hres, Bool.and_eq_true] at hfin
    exact Lasso.certifyPass_sound hresp hprop hcertg' hfin.2 hcon hfair

/-- A complete PASS of `Check.live`, for a model whose `==` is equality, means no constrained
fair run violates any checked leads-to property. -/
theorem live_sound_of_lawful [BEq S] [LawfulBEq S] [Hashable S] [BEq L] [LawfulBEq L]
    [BEq O] [LawfulBEq O] {m : Machine S L} {f : Fairness S L O}
    {props : List (LivenessProp S)} {opts : Options S}
    (hok : (live m f props opts).ok = true)
    {r : m.Run} (hcon : r.Constrained opts.constraint) (hfair : r.Fair f) :
    ∀ prop ∈ props, ¬ prop.Violated r :=
  live_sound (Model.LiveRespects.of_lawful m f opts.constraint props) hok hcon hfair

/-- A lasso `Check.live` reports witnesses an infinite fair run violating the named property,
for any equivalence relation `==` respected by the model, fairness, constraint and properties. -/
theorem live_starved_sound [BEq S] [EquivBEq S] [Hashable S] [BEq L] [LawfulBEq L]
    [BEq O] [LawfulBEq O] {m : Machine S L} {f : Fairness S L O}
    {props : List (LivenessProp S)} {opts : Options S} {name : String} {x : Lasso S L}
    (hresp : m.LiveRespects f opts.constraint props)
    (h : (live m f props opts).failure = some (.starved name x)) :
    ∃ prop ∈ props, prop.name = name ∧ ∃ r : m.Run, r.Fair f ∧ prop.Violated r := by
  obtain ⟨prop, hprop, hname, hcheck⟩ := live_starved h
  exact ⟨prop, hprop, hname, Lasso.check_sound_of_respects hresp hprop hcheck⟩

end Equiv

/-! ## Soundness directly over `Lanes.Model.Spec` and `Lanes.Model.FairRun` -/

section SpecBridge

omit [BEq S] [LawfulBEq S] [BEq L] [LawfulBEq L]

/-- Convert a `Check.Machine.Run` to a `Machine.Run` of `m.toSpec`. -/
def Machine.Run.toSpecRun {m : Machine S L} (r : m.Run) : Lanes.Model.Run m.toSpec where
  state := r.state
  label := r.label
  init := r.init
  step := r.step

/-- Convert a `Machine.Run` of `m.toSpec` back to a `Check.Machine.Run`. -/
def Machine.Run.ofSpecRun {m : Machine S L} (r : Lanes.Model.Run m.toSpec) : m.Run where
  state := r.state
  label := r.label
  init := r.init
  step := r.step

/-- Without restarts, `Check.Machine.Run.Fair` coincides with `Lanes.Model.FairRun` on `toSpec`. -/
theorem Machine.Run.fair_iff_toSpec {m : Machine S L} {f : Fairness S L O}
    (hno : ∀ s l o, f.restarts s l o = false) (r : m.Run) :
    r.Fair f ↔
      Lanes.Model.FairRun m.toSpec (fun s o => o ∈ f.due s) (fun l o => f.takes l o = true)
        r.toSpecRun := by
  simp only [Machine.Run.Fair, Lanes.Model.FairRun, Machine.Run.toSpecRun, hno, implies_true, and_true]

/-- A complete PASS of `Check.live` (with lawful `BEq`) proves every checked property directly as
a `Lanes.Model.LeadsTo` over `m.constrainedSpec opts.constraint` and `Lanes.Model.FairRun`. -/
theorem live_ok_spec_fair [BEq S] [LawfulBEq S] [Hashable S] [BEq L] [LawfulBEq L]
    [BEq O] [LawfulBEq O] {m : Machine S L} {f : Fairness S L O}
    {props : List (LivenessProp S)} {opts : Options S}
    (hok : (live m f props opts).ok = true)
    {prop : LivenessProp S} (hprop : prop ∈ props) :
    Lanes.Model.LeadsTo (m.constrainedSpec opts.constraint)
      (fun s o => o ∈ f.due s) (fun l o => f.takes l o = true)
      (fun s => prop.p s = true) (fun s => prop.q s = true) := by
  intro r hfair n hp
  let r' : m.Run :=
    { state := r.state
      label := r.label
      init := r.init.1
      step := fun k => match r.step k with
        | .inl h => .inl h
        | .inr ⟨l, hl, htr⟩ => .inr ⟨l, hl, htr.1⟩ }
  have hcon : r'.Constrained opts.constraint := fun k => by
    induction k with
    | zero => exact r.init.2
    | succ k ih =>
      rcases r.step k with ⟨_, heq⟩ | ⟨_, _, htr⟩
      · show opts.constraint (r.state (k + 1)) = true
        rw [heq]
        exact ih
      · exact htr.2
  have hfair' : r'.Fair f := fun o m hdue =>
    hfair o m (fun k hk => (hdue k hk).1)
  have hnot := live_sound_of_lawful hok hcon hfair' prop hprop
  refine Classical.byContradiction fun hnever => hnot ⟨n, hp, fun k hk => ?_⟩
  cases hq : prop.q (r.state k) with
  | false => rfl
  | true => exact absurd ⟨k, hk, hq⟩ hnever

/-- A lasso reported by `Check.live` (with lawful `BEq` and no restarts) witnesses a
`Lanes.Model.FairRun` of `m.toSpec` that violates the named leads-to property. -/
theorem live_starved_spec_fair [BEq S] [LawfulBEq S] [Hashable S] [BEq L] [LawfulBEq L]
    [BEq O] [LawfulBEq O] {m : Machine S L} {f : Fairness S L O}
    {props : List (LivenessProp S)} {opts : Options S} {name : String} {x : Lasso S L}
    (hno : ∀ s l o, f.restarts s l o = false)
    (h : (live m f props opts).failure = some (.starved name x)) :
    ∃ prop ∈ props, prop.name = name ∧
      ∃ r : Lanes.Model.Run m.toSpec,
        Lanes.Model.FairRun m.toSpec (fun s o => o ∈ f.due s) (fun l o => f.takes l o = true) r ∧
        ∃ n, prop.p (r.state n) = true ∧ ∀ k, n ≤ k → prop.q (r.state k) = false := by
  obtain ⟨prop, hprop, hname, r, hfair, hviol⟩ :=
    live_starved_sound (Model.LiveRespects.of_lawful m f opts.constraint props) h
  exact ⟨prop, hprop, hname, r.toSpecRun, (Machine.Run.fair_iff_toSpec hno r).mp hfair, hviol⟩

end SpecBridge

end Lanes.Check
