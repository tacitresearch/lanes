/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Db.Txn

/-!
# The supply of ids

What a process holds of the latest block of ids a sequence gave it, and every decision about it
(rule 3.9): the driver (`Lanes/Services/Postgres/IO/Db.lean`) only performs. No id is given
twice (`Supply.given_nodup`).
-/

@[expose] public section

namespace Lanes.Db.Ids

/-- The ids held: from `next` up to `limit`, not included. -/
structure Supply where
  next : Nat := 0
  limit : Nat := 0
  deriving DecidableEq, Repr

namespace Supply

/-- The first of the `n` ids taken. -/
def take (s : Supply) (n : Nat) : Option Nat × Supply :=
  if s.next + n ≤ s.limit then (some s.next, { s with next := s.next + n }) else (none, s)

/-- After a call took the first `n` ids of a block fetched at `first`. What was held is dropped. -/
def refill (first block n : Nat) : Supply := { next := first + n, limit := first + block }

end Supply

def context (moment : Moment) (first n : Nat) : Handler.Ctx n :=
  { moment with block := .ofFn fun i => Int64.ofNat (first + i.val) }

/-! ## No id twice -/

/-- What the driver does for one call that needs `n` ids: it takes them of those held, or of a
block it fetched at `first`. -/
inductive Move where
  | held (n : Nat)
  | fetched (first n : Nat)

def Supply.move (block : Nat) (s : Supply) : Move → List Nat × Supply
  | .held n =>
    match s.take n with
    | (some first, s') => (List.range' first n, s')
    | (none, s') => ([], s')
  | .fetched first n => (List.range' first n, Supply.refill first block n)

def Supply.given (block : Nat) (s : Supply) : List Move → List Nat
  | [] => []
  | m :: ms => (s.move block m).1 ++ (s.move block m).2.given block ms

def fetches : List Move → List Nat
  | [] => []
  | .held _ :: ms => fetches ms
  | .fetched first _ :: ms => first :: fetches ms

/-- The blocks at `a` and at `b` share no id. -/
def Apart (block a b : Nat) : Prop := a + block ≤ b ∨ b + block ≤ a

/-- No move takes more than a block. -/
def Fits (block : Nat) : List Move → Prop
  | [] => True
  | .held _ :: ms => Fits block ms
  | .fetched _ n :: ms => n ≤ block ∧ Fits block ms

/-- What is held is part of one block, at `c`, apart from every block still to be fetched. -/
def Supply.Within (block : Nat) (s : Supply) (ms : List Move) : Prop :=
  s.limit ≤ s.next ∨ ∃ c, c ≤ s.next ∧ s.limit ≤ c + block ∧ ∀ f ∈ fetches ms, Apart block c f

/-- The ids `out` are given once each, and each was held by `s` or is of a block the moves
`ms` fetch. -/
def Supply.Gives (block : Nat) (s : Supply) (ms : List Move) (out : List Nat) : Prop :=
  out.Nodup ∧ ∀ x ∈ out, (s.next ≤ x ∧ x < s.limit) ∨ ∃ f ∈ fetches ms, f ≤ x ∧ x < f + block

theorem nodup_range'_append {a n : Nat} {rest : List Nat} (hnd : rest.Nodup)
    (hout : ∀ x ∈ rest, x < a ∨ a + n ≤ x) : (List.range' a n ++ rest).Nodup :=
  List.nodup_append.mpr ⟨List.nodup_range', hnd, fun x hx y hy hxy => by
    have := List.mem_range'_1.mp hx
    have := hout y hy
    omega⟩

theorem Supply.gives_held {block n : Nat} {s : Supply} {ms : List Move} {rest : List Nat}
    (hn : s.next + n ≤ s.limit) (hwithin : s.Within block ms)
    (hrest : Supply.Gives block { s with next := s.next + n } ms rest) :
    Supply.Gives block s ms (List.range' s.next n ++ rest) := by
  obtain ⟨hnd, hmem⟩ := hrest
  refine ⟨nodup_range'_append hnd fun x hx => ?_, fun x hx => ?_⟩
  · rcases hmem x hx with h | ⟨f, hf, h⟩
    · exact .inr h.1
    · rcases hwithin with he | ⟨c, hc, hl, ha⟩
      · omega
      · rcases ha f hf with h' | h' <;> omega
  · rcases List.mem_append.mp hx with hx | hx
    · have := List.mem_range'_1.mp hx
      exact .inl (by omega)
    · rcases hmem x hx with h | h
      · exact .inl ⟨by have := h.1; simp only at this; omega, h.2⟩
      · exact .inr h

theorem Supply.gives_fetched {block first n : Nat} {s : Supply} {ms : List Move} {rest : List Nat}
    (hn : n ≤ block) (hapart : ∀ f ∈ fetches ms, Apart block first f)
    (hrest : Supply.Gives block (Supply.refill first block n) ms rest) :
    Supply.Gives block s (.fetched first n :: ms) (List.range' first n ++ rest) := by
  obtain ⟨hnd, hmem⟩ := hrest
  simp only [Supply.refill] at hmem
  refine ⟨nodup_range'_append hnd fun x hx => ?_, fun x hx => ?_⟩
  · rcases hmem x hx with h | ⟨f, hf, h⟩
    · exact .inr h.1
    · rcases hapart f hf with h' | h' <;> omega
  · rcases List.mem_append.mp hx with hx | hx
    · have := List.mem_range'_1.mp hx
      exact .inr ⟨first, List.mem_cons_self, by omega⟩
    · rcases hmem x hx with h | ⟨f, hf, h⟩
      · exact .inr ⟨first, List.mem_cons_self, by omega⟩
      · exact .inr ⟨f, List.mem_cons_of_mem _ hf, h⟩

theorem Supply.given_spec (block : Nat) : ∀ (ms : List Move) (s : Supply), Fits block ms →
    (fetches ms).Pairwise (Apart block) → s.Within block ms →
    Supply.Gives block s ms (s.given block ms) := by
  intro ms
  induction ms with
  | nil => intro s _ _ _; simp [Supply.given, Supply.Gives]
  | cons m ms ih =>
    intro s hfit hpair hwithin
    cases m with
    | held n =>
      simp only [fetches] at hpair hwithin
      simp only [Supply.given, Supply.move, Supply.take]
      by_cases hn : s.next + n ≤ s.limit
      · simp only [hn, ↓reduceIte]
        refine Supply.gives_held hn hwithin (ih _ hfit hpair ?_)
        rcases hwithin with he | ⟨c, hc, hl, ha⟩
        · exact .inl (by simp only; omega)
        · exact .inr ⟨c, by simp only; omega, hl, ha⟩
      · simp only [hn, ↓reduceIte, List.nil_append]
        exact ih s hfit hpair hwithin
    | fetched first n =>
      simp only [fetches, List.pairwise_cons] at hpair
      simp only [Supply.given, Supply.move]
      exact Supply.gives_fetched hfit.1 hpair.1 (ih _ hfit.2 hpair.2
        (.inr ⟨first, by simp only [Supply.refill]; omega, Nat.le_refl _, hpair.1⟩))

/-- **No id twice.** A process that starts with nothing held gives no id to two calls, whatever
its moves, when no call takes more than a block and the blocks it fetches are disjoint. -/
theorem Supply.given_nodup (block : Nat) (ms : List Move) (hfit : Fits block ms)
    (hblocks : (fetches ms).Pairwise (Apart block)) : (({} : Supply).given block ms).Nodup :=
  (Supply.given_spec block ms {} hfit hblocks (.inl (Nat.le_refl _))).1

end Lanes.Db.Ids
