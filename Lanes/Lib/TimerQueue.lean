/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Std

/-!
# Binary min-heap timer queue

A pure, total binary min-heap keyed by deadline `due : Nat` (`TimerQueue α`) for tick and deadline
queues: O(1) `peek?` / `nextDue?`, O(log n) `push` and `pop?`, and O(k log n) `popDue` yielding all
entries with `due ≤ now` in non-decreasing deadline order.

`WellFormed` states the min-heap invariant; `WellFormed.empty`, `WellFormed.push`, `WellFormed.pop?`,
`WellFormed.min_le`, `pop?_min`, `popDue_spec`, and the `List.Perm` preservation theorems prove
heap order, exact element conservation, and earliest-first draining.
-/

@[expose] public section

namespace Lanes

namespace TimerQueue

structure Entry (α : Type) where
  due : Nat
  value : α
  deriving DecidableEq, Repr

end TimerQueue

/-- A binary min-heap of `(due, value)` timer entries ordered by `due`. -/
structure TimerQueue (α : Type) where
  heap : Array (TimerQueue.Entry α) := #[]
  deriving Repr

namespace TimerQueue

variable {α : Type}

def empty : TimerQueue α := ⟨#[]⟩

def size (q : TimerQueue α) : Nat := q.heap.size

def isEmpty (q : TimerQueue α) : Bool := q.heap.isEmpty

def peek? (q : TimerQueue α) : Option (Entry α) := q.heap[0]?

def nextDue? (q : TimerQueue α) : Option Nat := q.peek?.map (·.due)

def toList (q : TimerQueue α) : List (Entry α) := q.heap.toList

/-- Sift the element at `i` up towards the root while it has a smaller `due` than its parent. -/
private def siftUp (a : Array (Entry α)) (i : Nat) (hi : i < a.size) : Array (Entry α) :=
  if h0 : 0 < i then
    let p := (i - 1) / 2
    have hp : p < a.size := by omega
    if a[i].due < a[p].due then
      let a' := a.swap i p hi hp
      have hp' : p < a'.size := by simp [a', hp]
      siftUp a' p hp'
    else a
  else a
termination_by i

/-- Index of the smaller child of `i` (given its left child exists). -/
private def bestChild (a : Array (Entry α)) (i : Nat) (hl : 2 * i + 1 < a.size) : Nat :=
  if hr : 2 * i + 2 < a.size then
    if a[2 * i + 2].due < a[2 * i + 1].due then 2 * i + 2 else 2 * i + 1
  else 2 * i + 1

private theorem bestChild_lt (a : Array (Entry α)) (i : Nat) (hl : 2 * i + 1 < a.size) :
    bestChild a i hl < a.size := by
  unfold bestChild; split <;> (try split) <;> omega

private theorem lt_bestChild (a : Array (Entry α)) (i : Nat) (hl : 2 * i + 1 < a.size) :
    i < bestChild a i hl := by
  unfold bestChild; split <;> (try split) <;> omega

private theorem parent_bestChild (a : Array (Entry α)) (i : Nat) (hl : 2 * i + 1 < a.size) :
    (bestChild a i hl - 1) / 2 = i := by
  unfold bestChild; split <;> (try split) <;> omega

private theorem bestChild_le (a : Array (Entry α)) (i : Nat) (hl : 2 * i + 1 < a.size) :
    ∀ c (hc : c < a.size), 0 < c → (c - 1) / 2 = i →
      (a[bestChild a i hl]'(bestChild_lt a i hl)).due ≤ a[c].due := by
  intro c hc hc0 hci
  have hcases : c = 2 * i + 1 ∨ c = 2 * i + 2 := by omega
  unfold bestChild
  split
  · rename_i hr
    split
    · rename_i hrl
      rcases hcases with rfl | rfl
      · exact Nat.le_of_lt hrl
      · exact Nat.le_refl _
    · rename_i hrl
      rcases hcases with rfl | rfl
      · exact Nat.le_refl _
      · omega
  · rename_i hr
    rcases hcases with rfl | rfl
    · exact Nat.le_refl _
    · omega

/-- Sift the element at `i` down while either child has a smaller `due`. -/
private def siftDown (a : Array (Entry α)) (i : Nat) (hi : i < a.size) : Array (Entry α) :=
  if hl : 2 * i + 1 < a.size then
    let best := bestChild a i hl
    have hbest : best < a.size := bestChild_lt a i hl
    if a[best].due < a[i].due then
      siftDown (a.swap i best hi hbest) best (by simp [hbest])
    else a
  else a
termination_by a.size - i
decreasing_by
  simp only [Array.size_swap]
  have := lt_bestChild a i hl
  omega

/-- Insert `(due, value)` in O(log n) time. -/
@[no_expose] def push (q : TimerQueue α) (due : Nat) (value : α) : TimerQueue α :=
  -- The size is read before the push: reading `q.heap` after it would keep the old array
  -- alive, and the push would copy the whole heap.
  let n := q.heap.size
  let a := q.heap.push ⟨due, value⟩
  ⟨siftUp a n (by simp [a, n])⟩

/-- Remove and return a minimum-deadline entry in O(log n) time, or `none` if empty. -/
@[no_expose] def pop? (q : TimerQueue α) : Option (Entry α × TimerQueue α) :=
  if h0 : 0 < q.heap.size then
    let top := q.heap[0]
    let last := q.heap.size - 1
    if h1 : last = 0 then
      some (top, empty)
    else
      let swapped := q.heap.swap 0 last h0 (by omega)
      let popped := swapped.pop
      have hpos : 0 < popped.size := by simp [popped, swapped]; omega
      some (top, ⟨siftDown popped 0 hpos⟩)
  else none

private theorem size_siftUp (a : Array (Entry α)) (i : Nat) (hi : i < a.size) :
    (siftUp a i hi).size = a.size := by
  induction i using Nat.strongRecOn generalizing a with
  | ind i ih =>
    rw [siftUp]
    split
    · dsimp only
      split
      · rw [ih ((i - 1) / 2) (by omega)]; simp
      · rfl
    · rfl

private theorem size_siftDown (a : Array (Entry α)) (i : Nat) (hi : i < a.size) :
    (siftDown a i hi).size = a.size := by
  suffices ∀ k (a : Array (Entry α)) (i : Nat) (hi : i < a.size),
      a.size - i = k → (siftDown a i hi).size = a.size from this (a.size - i) a i hi rfl
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro a i hi hk
    rw [siftDown]
    split
    · rename_i hl
      dsimp only
      split
      · have hlt : a.size - bestChild a i hl < k := by
          have := lt_bestChild a i hl; omega
        rw [ih _ hlt _ _ _ (by simp)]
        simp
      · rfl
    · rfl

theorem size_pop? {q q' : TimerQueue α} {e : Entry α} (h : q.pop? = some (e, q')) :
    q'.size + 1 = q.size := by
  unfold TimerQueue.pop? at h
  split at h
  · dsimp only at h
    split at h
    · cases h; simp [size, empty]; omega
    · cases h; simp [size, size_siftDown]; omega
  · cases h

/-- Looks at the earliest entry before popping it, so `q` is not held across `pop?`: the heap
stays unshared and `pop?` updates it in place rather than copying it each call. -/
private def popDueAux (now : Nat) (q : TimerQueue α) (acc : List (Entry α)) :
    List (Entry α) × TimerQueue α :=
  if q.peek?.any (·.due ≤ now) then
    match h : q.pop? with
    | none => (acc.reverse, empty)
    | some (e, q') =>
      have : q'.size < q.size := by have := size_pop? h; omega
      popDueAux now q' (e :: acc)
  else
    (acc.reverse, q)
termination_by q.size

/-- Drain all entries with `due ≤ now` in non-decreasing `due` order. -/
@[no_expose] def popDue (q : TimerQueue α) (now : Nat) : List (Entry α) × TimerQueue α :=
  popDueAux now q []

/-! ### Heap invariant and proofs -/

/-- Min-heap property: every non-root node has `due` at least its parent's. -/
private def HeapProp (a : Array (Entry α)) : Prop :=
  ∀ i (hi : i < a.size), 0 < i → (a[(i - 1) / 2]'(by omega)).due ≤ a[i].due

@[no_expose] def WellFormed (q : TimerQueue α) : Prop := HeapProp q.heap

/-- Heap invariant holding everywhere except possibly between `k` and its parent `(k - 1) / 2`. -/
private def AlmostUp (a : Array (Entry α)) (k : Nat) : Prop :=
  (∀ i (hi : i < a.size), 0 < i → i ≠ k → (a[(i - 1) / 2]'(by omega)).due ≤ a[i].due) ∧
  (∀ c (hc : c < a.size) (hk0 : 0 < k) (hck : (c - 1) / 2 = k),
    (a[(k - 1) / 2]'(by omega)).due ≤ a[c].due)

/-- Heap invariant holding everywhere except possibly between `k` and its children. -/
private def AlmostDown (a : Array (Entry α)) (k : Nat) : Prop :=
  (∀ i (hi : i < a.size), 0 < i → (i - 1) / 2 ≠ k → (a[(i - 1) / 2]'(by omega)).due ≤ a[i].due) ∧
  (∀ c (hc : c < a.size) (hk0 : 0 < k) (hck : (c - 1) / 2 = k),
    (a[(k - 1) / 2]'(by omega)).due ≤ a[c].due)

private theorem list_eq_take_cons_drop {β : Type} :
    ∀ (xs : List β) (k : Nat) (hk : k < xs.length),
      xs = xs.take k ++ xs[k] :: xs.drop (k + 1)
  | [], _, hk => by simp at hk
  | x :: xs, 0, _ => rfl
  | x :: xs, k + 1, hk => by
    simp only [List.take_succ_cons, List.getElem_cons_succ, List.drop_succ_cons, List.cons_append]
    exact congrArg (x :: ·) (list_eq_take_cons_drop xs k (by simp at hk; omega))

private theorem list_perm_set_swap {β : Type} :
    ∀ (l : List β) (i j : Nat) (hi : i < l.length) (hj : j < l.length),
      ((l.set i l[j]).set j l[i]).Perm l := by
  intro l i j hi hj
  induction l generalizing i j with
  | nil => simp at hi
  | cons x xs ih =>
    match i, j with
    | 0, 0 => simp [List.Perm.refl]
    | 0, j' + 1 =>
      simp only [List.set_cons_zero, List.set_cons_succ, List.getElem_cons_zero,
        List.getElem_cons_succ]
      have hj' : j' < xs.length := by simp at hj; omega
      have hsplit : xs = xs.take j' ++ xs[j'] :: xs.drop (j' + 1) :=
        list_eq_take_cons_drop xs j' hj'
      have hset : xs.set j' x = xs.take j' ++ x :: xs.drop (j' + 1) := by
        simp [List.set_eq_take_append_cons_drop, hj']
      rw [hset]
      conv => rhs; rw [hsplit]
      have p1 : (xs[j'] :: (xs.take j' ++ x :: xs.drop (j' + 1))).Perm
          (xs.take j' ++ xs[j'] :: x :: xs.drop (j' + 1)) :=
        List.perm_middle.symm
      have p2 : (xs.take j' ++ xs[j'] :: x :: xs.drop (j' + 1)).Perm
          (xs.take j' ++ x :: xs[j'] :: xs.drop (j' + 1)) :=
        (List.Perm.swap x xs[j'] _).append_left _
      have p3 : (xs.take j' ++ x :: xs[j'] :: xs.drop (j' + 1)).Perm
          (x :: (xs.take j' ++ xs[j'] :: xs.drop (j' + 1))) :=
        List.perm_middle
      exact p1.trans (p2.trans p3)
    | i' + 1, 0 =>
      simp only [List.set_cons_zero, List.set_cons_succ, List.getElem_cons_zero,
        List.getElem_cons_succ]
      have hi' : i' < xs.length := by simp at hi; omega
      have hsplit : xs = xs.take i' ++ xs[i'] :: xs.drop (i' + 1) :=
        list_eq_take_cons_drop xs i' hi'
      have hset : xs.set i' x = xs.take i' ++ x :: xs.drop (i' + 1) := by
        simp [List.set_eq_take_append_cons_drop, hi']
      rw [hset]
      conv => rhs; rw [hsplit]
      have p1 : (xs[i'] :: (xs.take i' ++ x :: xs.drop (i' + 1))).Perm
          (xs.take i' ++ xs[i'] :: x :: xs.drop (i' + 1)) :=
        List.perm_middle.symm
      have p2 : (xs.take i' ++ xs[i'] :: x :: xs.drop (i' + 1)).Perm
          (xs.take i' ++ x :: xs[i'] :: xs.drop (i' + 1)) :=
        (List.Perm.swap x xs[i'] _).append_left _
      have p3 : (xs.take i' ++ x :: xs[i'] :: xs.drop (i' + 1)).Perm
          (x :: (xs.take i' ++ xs[i'] :: xs.drop (i' + 1))) :=
        List.perm_middle
      exact p1.trans (p2.trans p3)
    | i' + 1, j' + 1 =>
      simp only [List.set_cons_succ, List.getElem_cons_succ]
      exact (ih i' j' (by simp at hi; omega) (by simp at hj; omega)).cons x

private theorem perm_swap {β : Type} (a : Array β) (i j : Nat) (hi : i < a.size) (hj : j < a.size) :
    (a.swap i j hi hj).toList.Perm a.toList := by
  rw [Array.toList_swap]
  have h := list_perm_set_swap a.toList i j (by simpa using hi) (by simpa using hj)
  simp only [Array.getElem_toList] at h
  exact h

private theorem perm_siftUp (a : Array (Entry α)) (i : Nat) (hi : i < a.size) :
    (siftUp a i hi).toList.Perm a.toList := by
  induction i using Nat.strongRecOn generalizing a with
  | ind i ih =>
    rw [siftUp]
    split
    · dsimp only
      split
      · exact (ih ((i - 1) / 2) (by omega) _ _).trans (perm_swap a i ((i - 1) / 2) hi _)
      · exact List.Perm.refl _
    · exact List.Perm.refl _

private theorem perm_siftDown (a : Array (Entry α)) (i : Nat) (hi : i < a.size) :
    (siftDown a i hi).toList.Perm a.toList := by
  suffices ∀ k (a : Array (Entry α)) (i : Nat) (hi : i < a.size),
      a.size - i = k → (siftDown a i hi).toList.Perm a.toList from
    this (a.size - i) a i hi rfl
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro a i hi hk
    rw [siftDown]
    split
    · rename_i hl
      dsimp only
      split
      · have hlt : a.size - bestChild a i hl < k := by
          have := lt_bestChild a i hl; omega
        exact (ih _ hlt _ (bestChild a i hl) _ (by simp)).trans
          (perm_swap a i (bestChild a i hl) hi _)
      · exact List.Perm.refl _
    · exact List.Perm.refl _

private theorem getElem_swap_cases {β : Type} (a : Array β) (i j k : Nat)
    (hi : i < a.size) (hj : j < a.size) (hk : k < a.size) :
    (a.swap i j hi hj)[k]'(by simp [hk]) =
      if k = i then a[j] else if k = j then a[i] else a[k] :=
  Array.getElem_swap hi hj (by simp [hk])

private theorem heapProp_siftUp (a : Array (Entry α)) (i : Nat) (hi : i < a.size)
    (h : AlmostUp a i) : HeapProp (siftUp a i hi) := by
  induction i using Nat.strongRecOn generalizing a with
  | ind i ih =>
    rw [siftUp]
    split
    · rename_i h0
      dsimp only
      split
      · rename_i hlt
        let p := (i - 1) / 2
        have hp : p < a.size := by omega
        have hltp : a[i].due < a[p].due := hlt
        apply ih p (by omega)
        obtain ⟨hmain, hgrand⟩ := h
        have hpi : p ≠ i := by omega
        refine ⟨fun j hj hj0 hjp => ?_, fun c hc hp0 hcp => ?_⟩
        · have hjsz : j < a.size := by simpa using hj
          rw [getElem_swap_cases a i p ((j - 1) / 2) hi hp (by omega),
              getElem_swap_cases a i p j hi hp hjsz]
          by_cases h1 : (j - 1) / 2 = i
          · by_cases h2 : j = i
            · omega
            · by_cases h3 : j = p
              · omega
              · simp only [h1, h2, h3, ↓reduceIte]
                have := hgrand j hjsz h0 h1
                omega
          · by_cases h1p : (j - 1) / 2 = p
            · by_cases h2 : j = i
              · simp only [h1p, hpi, ↓reduceIte]
                simp only [h2, ↓reduceIte]
                exact Nat.le_of_lt hltp
              · by_cases h3 : j = p
                · omega
                · simp only [h1p, hpi, ↓reduceIte]
                  simp only [h2, h3, ↓reduceIte]
                  have hm := hmain j hjsz hj0 h2
                  have hidx : a[(j - 1) / 2]'(by omega) = a[p]'hp := by congr 1
                  rw [hidx] at hm
                  omega
            · by_cases h2 : j = i
              · omega
              · by_cases h3 : j = p
                · exact absurd h3 hjp
                · simp only [h1, h1p, h2, h3, ↓reduceIte]
                  exact hmain j hjsz hj0 h2
        · have hcsz : c < a.size := by simpa using hc
          have hgp : (p - 1) / 2 < a.size := by omega
          rw [getElem_swap_cases a i p ((p - 1) / 2) hi hp hgp,
              getElem_swap_cases a i p c hi hp hcsz]
          have hgp_ne_i : (p - 1) / 2 ≠ i := by omega
          have hgp_ne_p : (p - 1) / 2 ≠ p := by omega
          have hc_ne_p : c ≠ p := by omega
          by_cases hci : c = i
          · simp only [hgp_ne_i, hgp_ne_p, hci, ↓reduceIte]
            exact hmain p hp hp0 hpi
          · simp only [hgp_ne_i, hgp_ne_p, hci, hc_ne_p, ↓reduceIte]
            have h1 := hmain p hp hp0 hpi
            have h2 := hmain c hcsz (by omega) hci
            have hidx : a[(c - 1) / 2]'(by omega) = a[p]'hp := by congr 1
            rw [hidx] at h2
            omega
      · rename_i hge
        obtain ⟨hmain, _⟩ := h
        intro j hj hj0
        by_cases hji : j = i
        · subst hji; omega
        · exact hmain j hj hj0 hji
    · rename_i h0
      obtain ⟨hmain, _⟩ := h
      intro j hj hj0
      exact hmain j hj hj0 (by omega)

private theorem heapProp_siftDown (a : Array (Entry α)) (i : Nat) (hi : i < a.size)
    (h : AlmostDown a i) : HeapProp (siftDown a i hi) := by
  suffices ∀ k (a : Array (Entry α)) (i : Nat) (hi : i < a.size),
      AlmostDown a i → a.size - i = k → HeapProp (siftDown a i hi) from
    this (a.size - i) a i hi h rfl
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro a i hi h hk
    rw [siftDown]
    split
    · rename_i hl
      dsimp only
      let best := bestChild a i hl
      have hbest : best < a.size := bestChild_lt a i hl
      have hparent_best : (best - 1) / 2 = i := parent_bestChild a i hl
      have hibest : i < best := lt_bestChild a i hl
      have hbest_le_other := bestChild_le a i hl
      split
      · rename_i hlt
        obtain ⟨hmain, hgrand⟩ := h
        apply ih (a.size - best) (by omega) (a.swap i best hi hbest) best (by simp [hbest]) ?_ (by simp)
        refine ⟨fun j hj hj0 hjnb => ?_, fun c hc hbest0 hcb => ?_⟩
        · have hjsz : j < a.size := by simpa using hj
          rw [getElem_swap_cases a i best ((j - 1) / 2) hi hbest (by omega),
              getElem_swap_cases a i best j hi hbest hjsz]
          by_cases h1 : (j - 1) / 2 = i
          · by_cases h2 : j = i
            · omega
            · by_cases h3 : j = best
              · have hbi : best ≠ i := by omega
                simp only [h1, ↓reduceIte]
                simp only [h3, hbi, ↓reduceIte]
                exact Nat.le_of_lt hlt
              · simp only [h1, h2, h3, ↓reduceIte]
                exact hbest_le_other j hjsz hj0 h1
          · by_cases h1b : (j - 1) / 2 = best
            · exact absurd h1b hjnb
            · by_cases h2 : j = i
              · simp only [h1, h1b, ↓reduceIte]
                simp only [h2, ↓reduceIte]
                exact hgrand best hbest (by omega) hparent_best
              · by_cases h3 : j = best
                · omega
                · simp only [h1, h1b, h2, h3, ↓reduceIte]
                  exact hmain j hjsz hj0 h1
        · have hcsz : c < a.size := by simpa using hc
          rw [getElem_swap_cases a i best ((best - 1) / 2) hi hbest (by omega),
              getElem_swap_cases a i best c hi hbest hcsz]
          have hc_ne_i : c ≠ i := by omega
          have hc_ne_best : c ≠ best := by omega
          simp only [hparent_best, hc_ne_i, hc_ne_best, ↓reduceIte]
          have hm := hmain c hcsz (by omega) (by omega)
          have hidx : a[(c - 1) / 2]'(by omega) = a[best]'hbest := by congr 1
          rw [hidx] at hm
          exact hm
      · rename_i hge
        obtain ⟨hmain, _⟩ := h
        intro j hj hj0
        by_cases hji : (j - 1) / 2 = i
        · have := hbest_le_other j hj hj0 hji
          have hidx : a[(j - 1) / 2]'(by omega) = a[i]'hi := by congr 1
          rw [hidx]
          omega
        · exact hmain j hj hj0 hji
    · rename_i hl
      obtain ⟨hmain, _⟩ := h
      intro j hj hj0
      exact hmain j hj hj0 (by omega)

theorem WellFormed.empty : (TimerQueue.empty (α := α)).WellFormed := by
  intro i hi; simp [TimerQueue.empty] at hi

theorem size_push (q : TimerQueue α) (due : Nat) (value : α) :
    (q.push due value).size = q.size + 1 := by
  simp [push, size, size_siftUp]

theorem perm_push (q : TimerQueue α) (due : Nat) (value : α) :
    (q.push due value).toList.Perm (⟨due, value⟩ :: q.toList) := by
  unfold push toList
  have h1 := perm_siftUp (q.heap.push ⟨due, value⟩) q.heap.size (by simp)
  rw [Array.toList_push] at h1
  exact h1.trans (List.perm_append_singleton _ _)

theorem WellFormed.push {q : TimerQueue α} (hwf : q.WellFormed) (due : Nat) (value : α) :
    (q.push due value).WellFormed := by
  apply heapProp_siftUp
  refine ⟨fun i hi hi0 hne => ?_, fun c hc _ hcp => ?_⟩
  · have hilt : i < q.heap.size := by simp at hi; omega
    have hplt : (i - 1) / 2 < q.heap.size := by omega
    simp only [Array.getElem_push_lt hilt, Array.getElem_push_lt hplt]
    exact hwf i hilt hi0
  · simp at hc; omega

private theorem heapProp_root_le {a : Array (Entry α)} (h : HeapProp a) (h0 : 0 < a.size) :
    ∀ i (hi : i < a.size), a[0].due ≤ a[i].due := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro hi
    by_cases hi0 : i = 0
    · subst hi0; exact Nat.le_refl _
    · have hp := h i hi (by omega)
      have hroot := ih ((i - 1) / 2) (by omega) (by omega)
      exact Nat.le_trans hroot hp

theorem WellFormed.min_le {q : TimerQueue α} (hwf : q.WellFormed) {e : Entry α}
    (hpeek : q.peek? = some e) : ∀ x ∈ q.toList, e.due ≤ x.due := by
  intro x hx
  have h0 : 0 < q.heap.size := by
    unfold peek? at hpeek
    rw [Array.getElem?_eq_some_iff] at hpeek
    exact hpeek.1
  have he : e = q.heap[0] := by
    unfold peek? at hpeek
    rw [Array.getElem?_eq_some_iff] at hpeek
    exact hpeek.2.symm
  subst he
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  exact heapProp_root_le hwf h0 i (by simpa [toList] using hi)

theorem perm_pop? {q q' : TimerQueue α} {e : Entry α} (h : q.pop? = some (e, q')) :
    q.toList.Perm (e :: q'.toList) := by
  unfold TimerQueue.pop? at h
  split at h
  · rename_i h0
    dsimp only at h
    split at h
    · rename_i h1
      cases h
      have hsz : q.heap.size = 1 := by omega
      have hlen : q.toList.length = 1 := by simpa [toList] using hsz
      rcases hlist : q.toList with _ | ⟨x, _ | _⟩
      · simp [hlist] at hlen
      · have hx : q.heap[0] = x := by
          have : q.toList[0]'(by omega) = x := by simp [hlist]
          simpa [toList] using this
        rw [hx]
        simp [empty, toList]
      · simp [hlist] at hlen
    · rename_i h1
      cases h
      let last := q.heap.size - 1
      have hlast : last < q.heap.size := by omega
      have hswap := perm_swap q.heap 0 last h0 hlast
      have hdown := perm_siftDown (q.heap.swap 0 last h0 hlast).pop 0 (by simp; omega)
      have hpop : (q.heap.swap 0 last h0 hlast).toList =
          (q.heap.swap 0 last h0 hlast).pop.toList ++ [q.heap[0]] := by
        let s := q.heap.swap 0 last h0 hlast
        have hlast_eq : s[last]'(by simp [s, last]; omega) = q.heap[0] := by
          simp only [s]; rw [Array.getElem_swap_right]
        have hlen : s.toList.length = last + 1 := by
          simp [s, last]; omega
        rw [Array.toList_pop, List.dropLast_eq_take]
        have htake := List.take_append_drop last s.toList
        have hdrop : s.toList.drop last = [q.heap[0]] := by
          have hdrop_len : (s.toList.drop last).length = 1 := by
            rw [List.length_drop, hlen]; omega
          rcases hd : s.toList.drop last with _ | ⟨y, _ | _⟩
          · rw [hd] at hdrop_len; simp at hdrop_len
          · have hy : y = s[last]'(by simp [s, last]; omega) := by
              have h0get : (s.toList.drop last)[0]'(by rw [hd]; simp) = y := by simp [hd]
              simp only [List.getElem_drop, Nat.add_zero, Array.getElem_toList] at h0get
              exact h0get.symm
            rw [hy, hlast_eq]
          · rw [hd] at hdrop_len; simp at hdrop_len
        have hsub : s.toList.length - 1 = last := by omega
        change s.toList = s.toList.take (s.toList.length - 1) ++ [q.heap[0]]
        rw [hsub, ← hdrop, htake]
      have hperm1 : (q.heap.swap 0 last h0 hlast).toList.Perm
          (q.heap[0] :: (q.heap.swap 0 last h0 hlast).pop.toList) := by
        rw [hpop]
        exact List.perm_append_singleton _ _
      exact hswap.symm.trans (hperm1.trans (hdown.symm.cons _))
  · cases h

theorem WellFormed.pop? {q q' : TimerQueue α} {e : Entry α} (hwf : q.WellFormed)
    (h : q.pop? = some (e, q')) : q'.WellFormed := by
  unfold TimerQueue.pop? at h
  split at h
  · rename_i h0
    dsimp only at h
    split at h
    · cases h; exact WellFormed.empty
    · rename_i h1
      cases h
      apply heapProp_siftDown
      refine ⟨fun i hi hi0 hpne => ?_, fun c hc h0' _ => by omega⟩
      have hilt : i < q.heap.size - 1 := by simp at hi; omega
      have hplt : (i - 1) / 2 < q.heap.size - 1 := by omega
      simp only [Array.getElem_pop]
      rw [getElem_swap_cases q.heap 0 (q.heap.size - 1) ((i - 1) / 2) h0 (by omega) (by omega),
          getElem_swap_cases q.heap 0 (q.heap.size - 1) i h0 (by omega) (by omega)]
      have hi_ne_0 : i ≠ 0 := by omega
      have hi_ne_last : i ≠ q.heap.size - 1 := by omega
      have hp_ne_last : (i - 1) / 2 ≠ q.heap.size - 1 := by omega
      simp only [hpne, hp_ne_last, hi_ne_0, hi_ne_last, ↓reduceIte]
      exact hwf i (by omega) hi0
  · cases h

theorem peek?_of_pop? {q q' : TimerQueue α} {e : Entry α} (h : q.pop? = some (e, q')) :
    q.peek? = some e := by
  unfold TimerQueue.pop? at h
  split at h
  · rename_i h0
    dsimp only at h
    split at h <;> cases h <;> simp [peek?, h0]
  · cases h

theorem pop?_min {q q' : TimerQueue α} {e : Entry α} (hwf : q.WellFormed)
    (h : q.pop? = some (e, q')) : ∀ x ∈ q.toList, e.due ≤ x.due :=
  hwf.min_le (peek?_of_pop? h)

private theorem popDueAux_spec (now : Nat) (q : TimerQueue α) (acc : List (Entry α))
    (hwf : q.WellFormed)
    (hacc_le : ∀ e ∈ acc, e.due ≤ now)
    (hacc_sorted : (acc.reverse.map (·.due)).Pairwise (· ≤ ·))
    (hacc_q : ∀ a ∈ acc, ∀ x ∈ q.toList, a.due ≤ x.due) :
    let (out, rem) := popDueAux now q acc
    rem.WellFormed ∧
    (∀ e ∈ out, e.due ≤ now) ∧
    (∀ e ∈ rem.toList, now < e.due) ∧
    (acc.reverse ++ q.toList).Perm (out ++ rem.toList) ∧
    (out.map (·.due)).Pairwise (· ≤ ·) := by
  suffices ∀ k (q : TimerQueue α) (acc : List (Entry α)),
      q.size = k →
      q.WellFormed →
      (∀ e ∈ acc, e.due ≤ now) →
      (acc.reverse.map (·.due)).Pairwise (· ≤ ·) →
      (∀ a ∈ acc, ∀ x ∈ q.toList, a.due ≤ x.due) →
      let (out, rem) := popDueAux now q acc
      rem.WellFormed ∧
      (∀ e ∈ out, e.due ≤ now) ∧
      (∀ e ∈ rem.toList, now < e.due) ∧
      (acc.reverse ++ q.toList).Perm (out ++ rem.toList) ∧
      (out.map (·.due)).Pairwise (· ≤ ·) from
    this q.size q acc rfl hwf hacc_le hacc_sorted hacc_q
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro q acc hk hwf hacc_le hacc_sorted hacc_q
    rw [popDueAux]
    cases hpop : q.pop? with
    | none =>
      have hzero : q.heap.size = 0 := by
        unfold TimerQueue.pop? at hpop
        split at hpop
        · dsimp only at hpop; split at hpop <;> cases hpop
        · omega
      have hpeek : q.peek? = none := by simp [peek?, hzero]
      have hnil : q.toList = [] := List.eq_nil_of_length_eq_zero (by simpa [toList] using hzero)
      simp only [hpeek, Option.any_none, Bool.false_eq_true, ↓reduceIte]
      refine ⟨hwf, fun e he => hacc_le e (List.mem_reverse.mp he), ?_, List.Perm.refl _, hacc_sorted⟩
      intro e he
      rw [hnil] at he; cases he
    | some pair =>
      obtain ⟨e, q'⟩ := pair
      have hpeek := peek?_of_pop? hpop
      have hmin := pop?_min hwf hpop
      by_cases hdue : e.due ≤ now
      · simp only [hpeek, Option.any_some, decide_eq_true hdue, ↓reduceIte]
        have hsz : q'.size < k := by have := size_pop? hpop; omega
        have hwf' := hwf.pop? hpop
        have hperm := perm_pop? hpop
        have he_mem : e ∈ q.toList := hperm.symm.subset List.mem_cons_self
        have hacc_le' : ∀ x ∈ e :: acc, x.due ≤ now := by
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · exact hdue
          · exact hacc_le x hx
        have hacc_sorted' : ((e :: acc).reverse.map (·.due)).Pairwise (· ≤ ·) := by
          simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil]
          rw [List.pairwise_append]
          refine ⟨hacc_sorted, List.pairwise_singleton _ _, fun a ha b hb => ?_⟩
          simp only [List.mem_singleton] at hb; subst hb
          simp only [List.mem_map, List.mem_reverse] at ha
          obtain ⟨x, hx, rfl⟩ := ha
          exact hacc_q x hx e he_mem
        have hacc_q' : ∀ a ∈ e :: acc, ∀ x ∈ q'.toList, a.due ≤ x.due := by
          intro a ha x hx
          have hx' : x ∈ q.toList := hperm.symm.subset (List.mem_cons_of_mem _ hx)
          rcases List.mem_cons.mp ha with rfl | ha
          · exact hmin x hx'
          · exact hacc_q a ha x hx'
        obtain ⟨h1, h2, h3, h4, h5⟩ := ih q'.size hsz q' (e :: acc) rfl hwf' hacc_le' hacc_sorted' hacc_q'
        refine ⟨h1, h2, h3, ?_, h5⟩
        have hstep : (acc.reverse ++ q.toList).Perm ((e :: acc).reverse ++ q'.toList) := by
          simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
          exact hperm.append_left _
        exact hstep.trans h4
      · simp only [hpeek, Option.any_some, decide_eq_false hdue, Bool.false_eq_true, ↓reduceIte]
        refine ⟨hwf, fun x hx => hacc_le x (List.mem_reverse.mp hx), fun x hx => ?_,
          List.Perm.refl _, hacc_sorted⟩
        have := hmin x hx
        omega

/-- Draining at `now` preserves heap well-formedness, yields every entry with `due ≤ now` in
non-decreasing deadline order, leaves only entries with `now < due`, and conserves all entries. -/
theorem popDue_spec {q : TimerQueue α} (hwf : q.WellFormed) (now : Nat) :
    (q.popDue now).2.WellFormed ∧
    (∀ e ∈ (q.popDue now).1, e.due ≤ now) ∧
    (∀ e ∈ (q.popDue now).2.toList, now < e.due) ∧
    q.toList.Perm ((q.popDue now).1 ++ (q.popDue now).2.toList) ∧
    ((q.popDue now).1.map (·.due)).Pairwise (· ≤ ·) := by
  simpa [popDue] using popDueAux_spec now q [] hwf (by simp) (by simp) (by simp)

/-! ### Dropping stale entries -/

/-- The entries `keep` holds, rebuilt into a fresh heap in O(n log n). `q` is only read: the new
heap is built in an array of its own, so neither is copied. -/
@[no_expose] def filter (q : TimerQueue α) (keep : Entry α → Bool) : TimerQueue α :=
  q.heap.foldl (fun acc e => if keep e then acc.push e.due e.value else acc) empty

/-- How many entries a queue may hold beyond twice its `live` ones before `prune` rebuilds it. -/
def pruneSlack : Nat := 64

/-- Rebuild `q` from the entries `keep` holds once it holds more than `2 * live + pruneSlack`
entries. With `live` the number `keep` holds, the result holds at most `2 * live + pruneSlack`
(`size_prune_le`), and a rebuild leaves at most `live`, so at least `live + pruneSlack` pushes
come before the next: amortised O(log n) a push. -/
@[no_expose] def prune (q : TimerQueue α) (live : Nat) (keep : Entry α → Bool) : TimerQueue α :=
  if q.size ≤ 2 * live + pruneSlack then q else q.filter keep

private theorem filterList_spec (keep : Entry α → Bool) :
    ∀ (l : List (Entry α)) (acc : TimerQueue α), acc.WellFormed →
      let r := l.foldl (fun acc e => if keep e then acc.push e.due e.value else acc) acc
      r.WellFormed ∧ r.toList.Perm (acc.toList ++ l.filter keep)
  | [], acc, hwf => by simpa using hwf
  | e :: l, acc, hwf => by
    simp only [List.foldl_cons]
    by_cases hk : keep e
    · simp only [hk, ↓reduceIte, List.filter_cons_of_pos hk]
      obtain ⟨h1, h2⟩ := filterList_spec keep l (acc.push e.due e.value) (hwf.push _ _)
      refine ⟨h1, h2.trans ?_⟩
      have := (perm_push acc e.due e.value).append_right (l.filter keep)
      refine this.trans ?_
      simp only [List.cons_append]
      exact List.perm_middle.symm
    · simp only [hk, Bool.false_eq_true, ↓reduceIte, List.filter_cons_of_neg hk]
      exact filterList_spec keep l acc hwf

theorem WellFormed.filter (q : TimerQueue α) (keep : Entry α → Bool) :
    (q.filter keep).WellFormed := by
  unfold TimerQueue.filter
  rw [← Array.foldl_toList]
  exact (filterList_spec keep q.heap.toList TimerQueue.empty WellFormed.empty).1

/-- Filtering keeps exactly the entries `keep` holds. -/
theorem perm_filter (q : TimerQueue α) (keep : Entry α → Bool) :
    (q.filter keep).toList.Perm (q.toList.filter keep) := by
  unfold TimerQueue.filter
  rw [← Array.foldl_toList]
  simpa [toList, empty] using (filterList_spec keep q.heap.toList TimerQueue.empty WellFormed.empty).2

theorem WellFormed.prune {q : TimerQueue α} (hwf : q.WellFormed) (live : Nat)
    (keep : Entry α → Bool) : (q.prune live keep).WellFormed := by
  unfold TimerQueue.prune
  split
  · exact hwf
  · exact WellFormed.filter q keep

/-- Pruning drops no entry `keep` holds, and adds none: it is `q` itself, or the entries `keep`
holds. -/
theorem prune_eq_or_perm (q : TimerQueue α) (live : Nat) (keep : Entry α → Bool) :
    q.prune live keep = q ∨ (q.prune live keep).toList.Perm (q.toList.filter keep) := by
  unfold TimerQueue.prune
  split
  · exact .inl rfl
  · exact .inr (perm_filter q keep)

/-- The entries `keep` holds are the same before and after pruning, as a multiset. -/
theorem perm_prune_filter (q : TimerQueue α) (live : Nat) (keep : Entry α → Bool) :
    ((q.prune live keep).toList.filter keep).Perm (q.toList.filter keep) := by
  rcases prune_eq_or_perm q live keep with h | h
  · rw [h]
  · refine (h.filter keep).trans ?_
    rw [List.filter_filter]
    simp

/-- Every entry left after pruning was in `q`. -/
theorem mem_prune {q : TimerQueue α} {live : Nat} {keep : Entry α → Bool} {e : Entry α}
    (h : e ∈ (q.prune live keep).toList) : e ∈ q.toList := by
  rcases prune_eq_or_perm q live keep with heq | hp
  · rwa [heq] at h
  · exact (List.mem_filter.mp (hp.subset h)).1

/-- With at most `live` entries that `keep` holds, a pruned queue holds at most
`2 * live + pruneSlack`, whatever `q` held. -/
theorem size_prune_le (q : TimerQueue α) (live : Nat) (keep : Entry α → Bool)
    (hlive : (q.toList.filter keep).length ≤ live) :
    (q.prune live keep).size ≤ 2 * live + pruneSlack := by
  unfold TimerQueue.prune
  split
  · assumption
  · have h := (perm_filter q keep).length_eq
    simp only [toList, Array.length_toList] at h
    simp only [size, toList] at hlive ⊢
    omega

end TimerQueue

end Lanes
