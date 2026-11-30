/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Db.HotRows
public import Lanes.Db.Sound

/-! What the hot-row machine keeps, and what a committed batch is. -/

@[expose] public section

namespace Lanes.Db.HotRows

variable {C A : Type}

/-- The calls the acts answer, in order. -/
def answered : List (Act C A) → List C
  | [] => []
  | .answer c _ :: acts => c :: answered acts
  | .run _ :: acts => answered acts

def heldOf : Option (Busy C) → List C
  | some k => k.held
  | none => []

@[simp] theorem answered_nil : answered ([] : List (Act C A)) = [] := rfl

@[simp] theorem answered_append (a b : List (Act C A)) :
    answered (a ++ b) = answered a ++ answered b := by
  induction a with
  | nil => rfl
  | cons x a ih => cases x <;> simp [answered, ih]

theorem committedEach_answered : ∀ (cs : List C) (as : List A),
    answered (committedEach cs as) = cs
  | [], [] => rfl
  | [], _ :: _ => rfl
  | c :: cs, a :: as => by simp [committedEach, answered, committedEach_answered cs as]
  | c :: cs, [] => by simp [committedEach, answered, committedEach_answered cs []]

@[simp] theorem answer_answered (r : Result (List A)) (cs : List C) :
    answered (answer r cs) = cs := by
  unfold answer
  cases r with
  | committed as => exact committedEach_answered cs as
  | failed why => induction cs <;> simp_all [answered]
  | unknown => induction cs <;> simp_all [answered]

/-- A committed batch whose transaction answered each call answers each call its own answer. -/
theorem committedEach_zip : ∀ (cs : List C) (as : List A), as.length = cs.length →
    committedEach cs as = (cs.zip as).map fun (c, a) => .answer c (.committed a)
  | [], [] , _ => rfl
  | c :: cs, a :: as, h => by
    simp only [committedEach, List.zip_cons_cons, List.map_cons, List.cons.injEq, true_and]
    exact committedEach_zip cs as (by simpa using h)

theorem start_held (b : Bounds) (w : List C) :
    heldOf (start (A := A) b w).1 = w ∧ answered (start (A := A) b w).2 = [] := by
  cases w with
  | nil => exact ⟨rfl, rfl⟩
  | cons c cs =>
    simp only [start, heldOf, Busy.held, answered, and_true]
    simp [List.take_append_drop]

/-! ## What each call is answered -/

/-- **A merged batch runs again alone exactly when it aborted or the store refused a
statement**: never after a conflict, an unavailability or a lost `COMMIT`. -/
theorem classify_alone_iff (r : Result (List A)) :
    classify r = .alone ↔ (∃ why, r = .failed (.aborted why)) ∨ (∃ code, r = .failed (.error code)) := by
  cases r with
  | committed as => simp [classify]
  | failed why => cases why <;> simp [classify]
  | unknown => simp [classify]

theorem answer_failed (why : Failure) (cs : List C) :
    answer (.failed why) cs = cs.map fun c => (.answer c (.failed why) : Act C A) := rfl

theorem answer_unknown (cs : List C) :
    answer (.unknown : Result (List A)) cs = cs.map fun c => .answer c .unknown := rfl

/-- A merged batch that ended so it is answered answers its calls with its result, and starts
the queue. -/
theorem finish_merged_answer (b : Bounds) (r : Result (List A)) (first : C) (rest waiting : List C)
    (h : classify r = .answer) :
    finish b r { running := { mode := .merged, first, rest }, waiting }
      = ((start (A := A) b waiting).1, answer r (first :: rest) ++ (start b waiting).2) := by
  simp only [finish, h]

/-- A merged batch of several that aborted or was refused answers none yet and runs its first
call alone. -/
theorem finish_merged_alone (b : Bounds) (r : Result (List A)) (first c : C) (cs waiting : List C)
    (h : classify r = .alone) :
    finish b r { running := { mode := .merged, first, rest := c :: cs }, waiting }
      = (some { running := { mode := .alone, first, rest := c :: cs }, waiting }, [.run [first]]) := by
  simp only [finish, h]

/-- A batch of one answers its call with its result, whatever it is, and starts the queue. -/
theorem finish_merged_single (b : Bounds) (r : Result (List A)) (first : C) (waiting : List C) :
    finish b r { running := { mode := .merged, first, rest := [] }, waiting }
      = ((start (A := A) b waiting).1, answer r [first] ++ (start b waiting).2) := by
  simp only [finish]
  cases classify r <;> rfl

/-- A call run alone is answered with its own result, and the next runs alone. -/
theorem finish_alone_next (b : Bounds) (r : Result (List A)) (first c : C) (cs waiting : List C) :
    finish b r { running := { mode := .alone, first, rest := c :: cs }, waiting }
      = (some { running := { mode := .alone, first := c, rest := cs }, waiting },
          answer r [first] ++ [.run [c]]) := rfl

theorem finish_alone_last (b : Bounds) (r : Result (List A)) (first : C) (waiting : List C) :
    finish b r { running := { mode := .alone, first, rest := [] }, waiting }
      = ((start (A := A) b waiting).1, answer r [first] ++ (start b waiting).2) := rfl

/-- A restart answers every call held unknown, in order. -/
theorem restart_unknown (k : Busy C) :
    restart (A := A) k = k.held.map fun c => .answer c .unknown := rfl

/-! ## Each call is answered exactly once -/

/-- An arriving call is held or answered, and every call held before is still held. -/
theorem arrive_conserves (b : Bounds) (c : C) (k : Option (Busy C)) :
    heldOf (arrive (A := A) b c k).1 ++ answered (arrive (A := A) b c k).2 = heldOf k ++ [c] := by
  cases k with
  | none =>
    have := start_held (A := A) b [c]
    simp only [arrive, heldOf] at this ⊢
    rw [this.1, this.2]
    rfl
  | some k =>
    simp only [arrive]
    split
    · simp [heldOf, Busy.held, answered]
    · simp [heldOf, answered]

/-- The answers of a transaction's end, then the calls still held, are the calls held before,
in order: none is lost, none answered twice, and calls are answered in the order they came. -/
theorem finish_conserves (b : Bounds) (r : Result (List A)) (k : Busy C) :
    answered (finish b r k).2 ++ heldOf (finish b r k).1 = k.held := by
  obtain ⟨⟨mode, first, rest⟩, waiting⟩ := k
  have hs := start_held (A := A) b waiting
  cases mode with
  | merged =>
    simp only [finish]
    split
    · simp [heldOf, Busy.held, answered]
    · simp_all [Busy.held]
    · simp_all [Busy.held]
  | alone =>
    simp only [finish]
    split
    · simp [heldOf, Busy.held, answered]
    · simp_all [Busy.held]

theorem restart_answered (k : Busy C) : answered (restart (A := A) k) = k.held := by
  unfold restart
  induction k.held <;> simp_all [answered]

/-- What can happen to a key: a call arrives, its running transaction ends, or the process
restarts. -/
inductive Event (C A : Type) where
  | arrive (c : C)
  | finish (r : Result (List A))
  | restart

/-- A transaction's end with none running, or a restart with none held, does nothing. -/
def step (b : Bounds) : Option (Busy C) → Event C A → Option (Busy C) × List (Act C A)
  | k, .arrive c => arrive b c k
  | some k, .finish r => finish b r k
  | none, .finish _ => (none, [])
  | some k, .restart => (none, restart k)
  | none, .restart => (none, [])

def steps (b : Bounds) : Option (Busy C) → List (Event C A) → Option (Busy C) × List (Act C A)
  | k, [] => (k, [])
  | k, e :: es =>
    let (k₁, acts₁) := step b k e
    let (k₂, acts₂) := steps b k₁ es
    (k₂, acts₁ ++ acts₂)

def arrivals : List (Event C A) → List C
  | [] => []
  | .arrive c :: es => c :: arrivals es
  | .finish _ :: es => arrivals es
  | .restart :: es => arrivals es

theorem step_conserves (b : Bounds) (k : Option (Busy C)) (e : Event C A) :
    (answered (step b k e).2 ++ heldOf (step b k e).1).Perm (heldOf k ++ arrivals [e]) := by
  cases e with
  | arrive c =>
    have := arrive_conserves (A := A) b c k
    simp only [step, arrivals]
    rw [← this]
    exact List.perm_append_comm
  | finish r =>
    cases k with
    | none => simp [step, heldOf, arrivals]
    | some k => simp only [step, arrivals, List.append_nil, finish_conserves]; exact .refl _
  | restart =>
    cases k with
    | none => simp [step, heldOf, arrivals]
    | some k => simp [step, heldOf, arrivals, restart_answered]

open List in
/-- **Over any run, the calls answered and the calls still held are the calls held at the start
and the calls that arrived.** -/
theorem steps_conserves (b : Bounds) : ∀ (es : List (Event C A)) (k : Option (Busy C)),
    (answered (steps b k es).2 ++ heldOf (steps b k es).1).Perm (heldOf k ++ arrivals es)
  | [], k => by simp [steps, arrivals]
  | e :: es, k => by
    have h₁ := step_conserves b k e
    have h₂ := steps_conserves b es (step b k e).1
    have harr : arrivals (e :: es) = arrivals [e] ++ arrivals es := by
      cases e <;> simp [arrivals]
    simp only [steps, answered_append, harr]
    calc answered (step b k e).2 ++ answered (steps b (step b k e).1 es).2
          ++ heldOf (steps b (step b k e).1 es).1
        _ = answered (step b k e).2 ++ (answered (steps b (step b k e).1 es).2
          ++ heldOf (steps b (step b k e).1 es).1) := by simp
        _ ~ answered (step b k e).2 ++ (heldOf (step b k e).1 ++ arrivals es) :=
          List.Perm.append_left _ h₂
        _ = (answered (step b k e).2 ++ heldOf (step b k e).1) ++ arrivals es := by simp
        _ ~ (heldOf k ++ arrivals [e]) ++ arrivals es := List.Perm.append_right _ h₁
        _ = heldOf k ++ (arrivals [e] ++ arrivals es) := by simp

/-- **No call is answered twice**: when the calls held at the start and the calls that arrive
are distinct, so are the answers. -/
theorem steps_answered_nodup (b : Bounds) (es : List (Event C A)) (k : Option (Busy C))
    (h : (heldOf k ++ arrivals es).Nodup) : (answered (steps b k es).2).Nodup :=
  ((steps_conserves b es k).nodup_iff.mpr h).sublist (List.sublist_append_left _ _)

/-- **A key that is idle has answered every call**, each once. -/
theorem steps_idle_answered (b : Bounds) (es : List (Event C A)) (k : Option (Busy C))
    (h : (steps b k es).1 = none) : (answered (steps b k es).2).Perm (heldOf k ++ arrivals es) := by
  have := steps_conserves b es k
  rw [h] at this
  simpa [heldOf] using this

/-! ## Bounds -/

/-- The queue holds at most `waiting_max`, and the calls running at most `batch_max`. -/
def Bounded (b : Bounds) : Option (Busy C) → Prop
  | some k => k.waiting.length ≤ b.waiting_max ∧ k.running.rest.length < b.batch_max
  | none => True

theorem start_bounded (b : Bounds) (w : List C) (hw : w.length ≤ b.waiting_max + 1) :
    Bounded b (start (A := A) b w).1 := by
  cases w with
  | nil => trivial
  | cons c cs =>
    simp only [start, Bounded, List.length_drop, List.length_take]
    have := b.batch_pos
    simp at hw
    omega

theorem arrive_bounded (b : Bounds) (c : C) (k : Option (Busy C)) (h : Bounded b k) :
    Bounded b (arrive (A := A) b c k).1 := by
  cases k with
  | none =>
    exact start_bounded b [c] (by simp)
  | some k =>
    simp only [arrive]
    split
    · simp only [Bounded, List.length_append, List.length_singleton]
      exact ⟨by omega, h.2⟩
    · exact h

theorem finish_bounded (b : Bounds) (r : Result (List A)) (k : Busy C) (h : Bounded b (some k)) :
    Bounded b (finish b r k).1 := by
  obtain ⟨⟨mode, first, rest⟩, waiting⟩ := k
  obtain ⟨hw, hr⟩ := h
  cases mode with
  | merged =>
    simp only [finish]
    split
    · exact ⟨hw, hr⟩
    · exact start_bounded b waiting (Nat.le_succ_of_le hw)
    · exact start_bounded b waiting (Nat.le_succ_of_le hw)
  | alone =>
    simp only [finish]
    split
    · simp only at hr
      simp only [Bounded]
      exact ⟨hw, by simp at hr ⊢; omega⟩
    · exact start_bounded b waiting (Nat.le_succ_of_le hw)

theorem step_bounded (b : Bounds) (k : Option (Busy C)) (e : Event C A) (h : Bounded b k) :
    Bounded b (step b k e).1 := by
  cases e with
  | arrive c => exact arrive_bounded b c k h
  | finish r => cases k with
    | none => trivial
    | some k => exact finish_bounded b r k h
  | restart => cases k <;> trivial

/-- **The queue never holds more than `waiting_max`, nor a transaction more than
`batch_max`**, from an idle key, over any run. -/
theorem steps_bounded (b : Bounds) : ∀ (es : List (Event C A)) (k : Option (Busy C)),
    Bounded b k → Bounded b (steps b k es).1
  | [], _, h => h
  | e :: es, k, h => steps_bounded b es _ (step_bounded b k e h)

/-- A call is refused only at a full queue, and then nothing else changes. -/
theorem arrive_refused (b : Bounds) (c : C) (k : Busy C) (h : b.waiting_max ≤ k.waiting.length) :
    arrive (A := A) b c (some k) = (some k, [.answer c (.failed .unavailable)]) := by
  simp only [arrive]
  rw [ite_eq_right_iff.mpr (fun h' => absurd h' (by omega))]

/-- A call that arrives at a key whose queue is not full is held, and nothing is answered. -/
theorem arrive_held (b : Bounds) (c : C) (k : Option (Busy C))
    (h : ∀ k', k = some k' → k'.waiting.length < b.waiting_max) :
    c ∈ heldOf (arrive (A := A) b c k).1 ∧ answered (arrive (A := A) b c k).2 = [] := by
  cases k with
  | none => simp [arrive, start, heldOf, Busy.held, answered]
  | some k =>
    simp only [arrive, h k rfl, ↓reduceIte]
    simp [heldOf, Busy.held, answered]

/-- Every transaction the machine runs has at least one call and at most `batch_max`. -/
theorem runs_fit (b : Bounds) (k : Option (Busy C)) (e : Event C A) (cs : List C)
    (h : Bounded b k) (hrun : Act.run cs ∈ (step b k e).2) : 0 < cs.length ∧ cs.length ≤ b.batch_max := by
  have hb := b.batch_pos
  have hstart : ∀ w : List C, Act.run cs ∈ (start (A := A) b w).2 → 0 < cs.length ∧ cs.length ≤ b.batch_max := by
    intro w hw
    cases w with
    | nil => simp [start] at hw
    | cons c rest =>
      simp only [start, List.mem_singleton, Act.run.injEq] at hw
      subst hw
      simp only [List.length_cons, List.length_take]
      omega
  have hanswer : ∀ (r : Result (List A)) (xs : List C), Act.run cs ∉ answer r xs := by
    intro r xs hx
    have : ∀ (ys : List C) (as : List A), Act.run cs ∉ committedEach ys as := by
      intro ys as
      induction ys generalizing as with
      | nil => cases as <;> simp [committedEach]
      | cons y ys ih => cases as <;> simp [committedEach, ih]
    unfold answer at hx
    cases r with
    | committed as => exact this xs as hx
    | failed why => simp at hx
    | unknown => simp at hx
  cases e with
  | arrive c =>
    cases k with
    | none => exact hstart [c] hrun
    | some k =>
      simp only [step, arrive] at hrun
      split at hrun <;> simp at hrun
  | finish r =>
    cases k with
    | none => simp [step] at hrun
    | some k =>
      obtain ⟨⟨mode, first, rest⟩, waiting⟩ := k
      cases mode with
      | merged =>
        simp only [step, finish] at hrun
        split at hrun
        · simp only [List.mem_singleton, Act.run.injEq] at hrun; subst hrun; simp; omega
        · simp only [List.mem_append] at hrun
          rcases hrun with hx | hx
          · exact absurd hx (hanswer _ _)
          · exact hstart _ hx
        · simp only [List.mem_append] at hrun
          rcases hrun with hx | hx
          · exact absurd hx (hanswer _ _)
          · exact hstart _ hx
      | alone =>
        simp only [step, finish] at hrun
        split at hrun
        · simp only [List.mem_append, List.mem_singleton, Act.run.injEq] at hrun
          rcases hrun with hx | hx
          · exact absurd hx (hanswer _ _)
          · subst hx; simp; omega
        · simp only [List.mem_append] at hrun
          rcases hrun with hx | hx
          · exact absurd hx (hanswer _ _)
          · exact hstart _ hx
  | restart =>
    cases k with
    | none => simp [step] at hrun
    | some k =>
      simp only [step, restart, List.mem_map] at hrun
      obtain ⟨_, _, hx⟩ := hrun
      cases hx

/-! ## Every call held is answered, given every running transaction ends -/

/-- One while a merged batch of more than one call runs: an abort of it answers nothing and
runs its calls alone. -/
def bonus (k : Busy C) : Nat :=
  match k.running.mode, k.running.rest with
  | .merged, _ :: _ => 1
  | .merged, [] => 0
  | .alone, _ => 0

/-- The measure of call `c` at a key: twice the calls held before it, and one while a merged
batch of more than one runs. Less than `2 × (batch_max + waiting_max)`. -/
def measure [DecidableEq C] (c : C) (k : Busy C) : Nat :=
  2 * k.held.idxOf c + bonus k

def measureOf [DecidableEq C] (c : C) : Option (Busy C) → Nat
  | some k => measure c k
  | none => 0

theorem bonus_le (k : Busy C) : bonus k ≤ 1 := by
  unfold bonus; split <;> simp

/-- An end of a transaction answers a call, or it answers none and turns a merged batch of more
than one into its calls alone. -/
theorem finish_answers_or_splits (b : Bounds) (r : Result (List A)) (k : Busy C) :
    answered (finish b r k).2 ≠ [] ∨ (bonus k = 1 ∧ ∀ k', (finish b r k).1 = some k' → bonus k' = 0) := by
  obtain ⟨⟨mode, first, rest⟩, waiting⟩ := k
  cases mode with
  | merged =>
    simp only [finish]
    split
    · right
      rename_i c cs _
      refine ⟨by simp [bonus], ?_⟩
      intro k' hk'
      simp only [Option.some.injEq] at hk'
      subst hk'
      simp [bonus]
    · left; simp
    · left; simp
  | alone =>
    simp only [finish]
    split <;> (left; simp)

theorem finish_progress [DecidableEq C] (b : Bounds) (r : Result (List A)) (k : Busy C) (c : C)
    (h : c ∈ k.held) :
    c ∈ answered (finish b r k).2
      ∨ ∃ k', (finish b r k).1 = some k' ∧ c ∈ k'.held ∧ measure c k' < measure c k := by
  have hc := finish_conserves b r k
  by_cases ha : c ∈ answered (finish b r k).2
  · exact .inl ha
  · right
    have hmem : c ∈ heldOf (finish b r k).1 := by
      rw [← hc] at h
      simpa [ha] using h
    cases hk : (finish b r k).1 with
    | none => rw [hk] at hmem; simp [heldOf] at hmem
    | some k' =>
      rw [hk] at hmem hc
      refine ⟨k', rfl, hmem, ?_⟩
      have hidx : k.held.idxOf c = (answered (finish b r k).2).length + k'.held.idxOf c := by
        rw [← hc, List.idxOf_append]; simp only [ha, ↓reduceIte, heldOf]; omega
      have h1 := bonus_le k'
      unfold measure
      rcases finish_answers_or_splits b r k with hne | ⟨hb, hb'⟩
      · have : 0 < (answered (finish b r k).2).length := List.length_pos_iff.mpr hne
        omega
      · have := hb' k' hk
        omega

theorem arrive_keeps [DecidableEq C] (b : Bounds) (c c' : C) (k : Busy C) (h : c ∈ k.held) :
    ∃ k', (arrive (A := A) b c' (some k)).1 = some k' ∧ c ∈ k'.held ∧ measure c k' = measure c k := by
  simp only [arrive]
  split
  · have heq : k.running.first :: k.running.rest ++ (k.waiting ++ [c'])
        = k.held ++ [c'] := by simp [Busy.held]
    refine ⟨_, rfl, ?_, ?_⟩
    · show c ∈ k.running.first :: k.running.rest ++ (k.waiting ++ [c'])
      rw [heq]; exact List.mem_append_left _ h
    · show 2 * (k.running.first :: k.running.rest ++ (k.waiting ++ [c'])).idxOf c + _ = _
      rw [heq, List.idxOf_append]
      simp only [h, ↓reduceIte]
      rfl
  · exact ⟨k, rfl, h, rfl⟩

def finishes : List (Event C A) → Nat
  | [] => 0
  | .finish _ :: es => finishes es + 1
  | .arrive _ :: es => finishes es
  | .restart :: es => finishes es

/-- **Every call held is answered once more transactions end than its measure**, whatever
arrives meanwhile, whatever each ends with, and with or without a restart (rule 5.7: the
fairness is that every running transaction ends; the measure is `measure`). -/
theorem steps_answers [DecidableEq C] (b : Bounds) (c : C) :
    ∀ (es : List (Event C A)) (k : Option (Busy C)), c ∈ heldOf k → measureOf c k < finishes es →
      c ∈ answered (steps b k es).2
  | [], _, _, hlt => by simp [finishes] at hlt
  | e :: es, k, hk, hlt => by
    simp only [steps, answered_append, List.mem_append]
    cases k with
    | none => simp [heldOf] at hk
    | some k =>
      cases e with
      | arrive c' =>
        obtain ⟨k', hk', hmem, hm⟩ := arrive_keeps (A := A) b c c' k hk
        right
        have hs : (step b (some k) (.arrive c')).1 = some k' := hk'
        exact steps_answers b c es _ (by rw [hs]; exact hmem)
          (by rw [hs]; simp only [measureOf, finishes] at hlt ⊢; omega)
      | finish r =>
        rcases finish_progress b r k c hk with ha | ⟨k', hk', hmem, hm⟩
        · left; exact ha
        · right
          have hs : (step b (some k) (.finish r)).1 = some k' := hk'
          exact steps_answers b c es _ (by rw [hs]; exact hmem)
            (by rw [hs]; simp only [measureOf, finishes] at hlt ⊢; omega)
      | restart =>
        left
        simp only [step, restart_answered]
        exact hk

/-! ## Every key of a process -/

namespace State

variable {K : Type} [BEq K] [Hashable K] [LawfulBEq K] [LawfulHashable K]

theorem set_get (s : State K C) (key : K) (o : Option (Busy C)) : (s.set key o).keys[key]? = o := by
  cases o <;> simp [set]

theorem set_other (s : State K C) {key key' : K} (o : Option (Busy C)) (h : key' ≠ key) :
    (s.set key o).keys[key']? = s.keys[key']? := by
  have : (key == key') = false := by simpa using Ne.symm h
  cases o <;> simp [set, Std.HashMap.getElem?_insert, Std.HashMap.getElem?_erase, this]

/-- A call arriving at a process is its key's `arrive`, and leaves every other key as it was. -/
theorem arrive_key (b : Bounds) (key : K) (c : C) (s : State K C) :
    (s.arrive (A := A) b key c).1.keys[key]? = (HotRows.arrive (A := A) b c s.keys[key]?).1
      ∧ (s.arrive (A := A) b key c).2 = (HotRows.arrive (A := A) b c s.keys[key]?).2 :=
  ⟨set_get _ _ _, rfl⟩

theorem arrive_other (b : Bounds) {key key' : K} (c : C) (s : State K C) (h : key' ≠ key) :
    (s.arrive (A := A) b key c).1.keys[key']? = s.keys[key']? :=
  set_other _ _ h

theorem finish_key (b : Bounds) (key : K) (r : Result (List A)) (s : State K C) :
    (s.finish b key r).1.keys[key]? = (step b s.keys[key]? (.finish r)).1
      ∧ (s.finish b key r).2 = (step b s.keys[key]? (.finish r)).2 := by
  unfold finish
  cases hk : s.keys[key]? with
  | none => simp [step, hk]
  | some k => exact ⟨set_get _ _ _, rfl⟩

theorem finish_other (b : Bounds) {key key' : K} (r : Result (List A)) (s : State K C)
    (h : key' ≠ key) : (s.finish b key r).1.keys[key']? = s.keys[key']? := by
  unfold finish
  cases s.keys[key]? with
  | none => rfl
  | some k => exact set_other _ _ h

omit [LawfulBEq K] [LawfulHashable K] in
/-- A restart of a process answers every call of every key unknown, and leaves no key busy. -/
theorem restart_answers (s : State K C) :
    (s.restart (A := A)).2 = (s.keys.toList.flatMap (fun (_, k) => k.held)).map
        (fun c => .answer c .unknown)
      ∧ (s.restart (A := A)).1.keys.isEmpty := by
  refine ⟨?_, by simp [restart]⟩
  simp only [restart]
  induction s.keys.toList with
  | nil => rfl
  | cons x xs ih => simp only [List.flatMap_cons, List.map_append, ← ih]; rfl

/-- There are no more busy keys than calls held. -/
theorem size_le_held (s : State K C) :
    s.keys.size ≤ (s.keys.toList.flatMap (fun (_, k) => k.held)).length := by
  rw [← Std.HashMap.length_toList]
  induction s.keys.toList with
  | nil => simp
  | cons x xs ih => simp [Busy.held] at ih ⊢; omega

end State

/-! ## A committed batch is its calls in turn -/

variable {Q : Type}

/-- The default merge, each call in turn, is sound. -/
theorem Merge.default_sound {Q : Type} (h : Handler Q A) : ({} : Merge h).Sound := fun _ _ => rfl

theorem contexts_length {ids n : Nat} (c : Handler.Ctx (n * ids)) :
    ∀ (i : Nat) (qs : List Q), i + qs.length ≤ n → (contexts c i qs).length = qs.length
  | _, [], _ => rfl
  | i, q :: qs, h => by
    simp only [List.length_cons] at h
    simp only [contexts, show i < n by omega, ↓reduceDIte, List.length_cons]
    rw [contexts_length c (i + 1) qs (by omega)]

/-- The batch's transaction, where it commits, runs to what its calls' transactions run to in
turn, each at its own context, in the batch's order. -/
theorem batchTxn_run (p : Program Q A) (m : Merge p.handler) (hm : m.Sound) (b : Bounds)
    (c : Handler.Ctx (b.batch_max * p.handler.ids)) (qs : List Q) (db : Db) (as : List A) (db' : Db)
    (h : (batchTxn p m b c qs).run db = .ok (as, db')) :
    ((contexts c 0 qs).mapM fun (x, q) => p.handler.txnAt x q).run db = .ok (as, db')
      ∧ (contexts c 0 qs).length = qs.length := by
  match qs, h with
  | [q], h =>
    simp only [batchTxn] at h
    refine ⟨?_, contexts_length c 0 [q] (by simp; exact b.batch_pos)⟩
    simp only [contexts, b.batch_pos, ↓reduceDIte, List.mapM_cons, List.mapM_nil, Txn.bind_eq,
      Txn.pure_eq]
    obtain ⟨a, db₁, ha, h⟩ := Txn.run_bind_ok_inv (f := fun a => Txn.pure [a]) h
    simp only [Txn.run_pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rw [Txn.run_bind, ha]
    rfl
  | [], h =>
    simp only [batchTxn, List.length_nil, Nat.zero_le, ↓reduceIte] at h
    rw [hm] at h
    exact ⟨h, rfl⟩
  | q₁ :: q₂ :: qs, h =>
    simp only [batchTxn] at h
    split at h
    · rw [hm] at h
      exact ⟨h, contexts_length c 0 _ (by omega)⟩
    · simp at h

/-- **A batch that committed after attempts that conflicted or lost their connection is its
calls' transactions run in turn, in the batch's order, against the state it committed
against**, given the application's merge is sound (`Merge.Sound`); and it answered every call
of the batch (`committedEach_zip`). -/
theorem batch_committed (p : Program Q A) (m : Merge p.handler) (hm : m.Sound) (b : Bounds)
    (c : Handler.Ctx (b.batch_max * p.handler.ids)) (qs : List Q) (attempts_max : Nat)
    (served : List Served) (n : Nat) (as : List A) (db' : Db)
    (h : Retry.loop attempts_max n
      (served.map (Served.attempt ((program p m b).handler.txnAt c qs))) = .committed (as, db')) :
    ∃ (k : Nat) (db : Db), (∀ i, i < k → ∀ s, served[i]? = some s → Retry.Served.retryable s = true)
      ∧ served[k]? = some (Served.against db)
      ∧ ((contexts c 0 qs).mapM fun (x, q) => p.handler.txnAt x q).run db = .ok (as, db')
      ∧ as.length = qs.length := by
  obtain ⟨k, db, hk, hs, hrun⟩ := Retry.loop_committed _ attempts_max served n as db' h
  obtain ⟨hmap, hlen⟩ := batchTxn_run p m hm b c qs db as db' hrun
  exact ⟨k, db, hk, hs, hmap, by rw [Txn.run_mapM_length _ _ hmap, hlen]⟩

end Lanes.Db.HotRows
