/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/-!
A property of code points as runs: each a length and a value, from code point 0 up. `runsGet`
reads the list; `RunTable` is its index for binary search, and `RunTable.get_ofRuns` says the two
agree for every list of runs.
-/

@[expose] public section

namespace Lanes.Unicode

/-- The value at `n` in runs that start at 0; `default` past the last. -/
def runsGet {α : Type} (default : α) : List (Nat × α) → Nat → α
  | [], _ => default
  | (length, value) :: rest, n => if n < length then value else runsGet default rest (n - length)

/-- A line per run: its length in decimal, a space, its value. -/
def readRuns {α : Type} (value : String → α) (text : String) : List (Nat × α) :=
  (text.splitOn "\n").map fun line =>
    let fields := line.splitOn " "
    ((fields.headD "").toNat?.getD 0, value (fields.getD 1 ""))

structure RunTable (α : Type) where
  /-- Where each run ends, exclusive. -/
  ends : Array Nat
  values : Array α

namespace RunTable

variable {α : Type}

def endsFrom (start : Nat) : List (Nat × α) → List Nat
  | [] => []
  | (length, _) :: rest => (start + length) :: endsFrom (start + length) rest

def ofRuns (runs : List (Nat × α)) : RunTable α :=
  ⟨(endsFrom 0 runs).toArray, (runs.map (·.2)).toArray⟩

/-- The first index of `[lo, hi)` whose run ends above `n`, or `hi`: at most `log₂ (hi - lo) + 1`
steps. -/
def search (ends : Array Nat) (n lo hi : Nat) (h : hi ≤ ends.size) : Nat :=
  if _ : lo < hi then
    if n < ends[(lo + hi) / 2] then search ends n lo ((lo + hi) / 2) (by omega)
    else search ends n ((lo + hi) / 2 + 1) hi h
  else lo
termination_by hi - lo

def get (t : RunTable α) (default : α) (n : Nat) : α :=
  t.values.getD (search t.ends n 0 t.ends.size (Nat.le_refl _)) default

/-- `r` is where `n` falls in `ends`: every run before it ends at or below `n`, every run from it
on ends above. -/
def Splits (ends : List Nat) (n r : Nat) : Prop :=
  (∀ i (_ : i < r) (h : i < ends.length), ends[i] ≤ n) ∧
    ∀ i (_ : r ≤ i) (h : i < ends.length), n < ends[i]

theorem search_le (ends : Array Nat) (n lo hi : Nat) (h : hi ≤ ends.size) (hle : lo ≤ hi) :
    search ends n lo hi h ≤ hi := by
  rw [search]
  split
  · split
    · exact Nat.le_trans (search_le ends n lo _ _ (by omega)) (by omega)
    · exact search_le ends n _ hi h (by omega)
  · exact hle
termination_by hi - lo

theorem search_splits {ends : Array Nat} {n : Nat}
    (sorted : ∀ i j (_ : i ≤ j) (h : j < ends.size), ends[i] ≤ ends[j])
    (lo hi : Nat) (h : hi ≤ ends.size) (hle : lo ≤ hi)
    (below : ∀ i (_ : i < lo) (hs : i < ends.size), ends[i] ≤ n)
    (above : ∀ i (_ : hi ≤ i) (hs : i < ends.size), n < ends[i]) :
    Splits ends.toList n (search ends n lo hi h) := by
  rw [search]
  split
  · split
    · next hlt =>
      exact search_splits sorted lo _ _ (by omega) below
        fun i hmi hs => Nat.lt_of_lt_of_le hlt (sorted _ i hmi hs)
    · next hge =>
      exact search_splits sorted _ hi h (by omega)
        (fun i hi' _ => Nat.le_trans (sorted i _ (by omega) (by omega)) (Nat.le_of_not_lt hge))
        above
  · exact ⟨fun i hi' hs => below i hi' hs, fun i hi' hs => above i (by omega) hs⟩
termination_by hi - lo

theorem le_of_mem_endsFrom {start e : Nat} {runs : List (Nat × α)}
    (h : e ∈ endsFrom start runs) : start ≤ e := by
  induction runs generalizing start with
  | nil => simp [endsFrom] at h
  | cons run rest ih =>
    rcases List.mem_cons.mp h with rfl | h
    · omega
    · have := ih h; omega

theorem endsFrom_sorted (start : Nat) (runs : List (Nat × α)) :
    (endsFrom start runs).Pairwise (· ≤ ·) := by
  induction runs generalizing start with
  | nil => simp [endsFrom]
  | cons run rest ih => exact List.pairwise_cons.mpr ⟨fun e he => le_of_mem_endsFrom he, ih _⟩

theorem length_endsFrom (start : Nat) (runs : List (Nat × α)) :
    (endsFrom start runs).length = runs.length := by
  induction runs generalizing start with
  | nil => rfl
  | cons run rest ih => simp [endsFrom, ih]

theorem getD_of_splits (default : α) {start n r : Nat} {runs : List (Nat × α)}
    (hr : r ≤ runs.length) (h : Splits (endsFrom start runs) (start + n) r) :
    (runs.map (·.2)).getD r default = runsGet default runs n := by
  induction runs generalizing start n r with
  | nil => simp [runsGet]
  | cons run rest ih =>
    obtain ⟨length, value⟩ := run
    cases r with
    | zero =>
      have := h.2 0 (Nat.le_refl _) (by simp [endsFrom])
      simp only [endsFrom, List.getElem_cons_zero] at this
      simp [runsGet, show n < length by omega]
    | succ r =>
      have h0 := h.1 0 (by omega) (by simp [endsFrom])
      simp only [endsFrom, List.getElem_cons_zero] at h0
      have hn : start + length + (n - length) = start + n := by omega
      simp only [runsGet, show ¬ n < length by omega, ite_false, List.map_cons,
        List.getD_cons_succ]
      refine ih (start := start + length) (Nat.le_of_succ_le_succ hr) ⟨fun i hi hs => ?_, fun i hi hs => ?_⟩
      · have := h.1 (i + 1) (by omega) (by simpa [endsFrom] using hs)
        simpa [endsFrom, hn] using this
      · have := h.2 (i + 1) (by omega) (by simpa [endsFrom] using hs)
        simpa [endsFrom, hn] using this

/-- The index answers as the runs it was made from. -/
theorem get_ofRuns (default : α) (runs : List (Nat × α)) (n : Nat) :
    (ofRuns runs).get default n = runsGet default runs n := by
  have sorted := List.pairwise_iff_getElem.mp (endsFrom_sorted (α := α) 0 runs)
  have splits : Splits (endsFrom 0 runs) n
      (search (endsFrom 0 runs).toArray n 0 (endsFrom 0 runs).length (Nat.le_refl _)) :=
    search_splits (ends := (endsFrom 0 runs).toArray)
      (fun i j hij hj => by
        rcases Nat.lt_or_eq_of_le hij with hlt | rfl
        · exact sorted i j (by simp at hj; omega) (by simpa using hj) hlt
        · exact Nat.le_refl _)
      0 _ _ (Nat.zero_le _) (fun _ h => absurd h (Nat.not_lt_zero _))
      (fun i hi hs => absurd hs (by simp at hi ⊢; omega))
  have bound : search (endsFrom 0 runs).toArray n 0 (endsFrom 0 runs).length (Nat.le_refl _)
      ≤ runs.length := by
    simpa [length_endsFrom] using
      search_le (endsFrom 0 runs).toArray n 0 (endsFrom 0 runs).length (Nat.le_refl _) (Nat.zero_le _)
  have := getD_of_splits default (start := 0) (n := n) bound (by simpa using splits)
  simpa [get, ofRuns, List.getD_eq_getElem?_getD] using this

end RunTable

end Lanes.Unicode
