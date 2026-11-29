/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Db.Txn

/-!
# The supply of ids

A handler's context holds fresh ids (`Handler.Ctx.block`). A process draws them from a sequence
of the database whose increment is `block`: one round trip gives it the `block` ids from the
value the sequence answers, and no other caller of the sequence is given any of them. `Supply`
is what the process holds of the latest block, and this file is every decision about it (rule
3.9); the driver (`Lanes/Services/Postgres/IO/Db.lean`) only performs.

- A call that needs `n` ids takes the next `n` held (`Supply.take`).
- When fewer are held, the driver fetches a block, and the call takes its first `n`
  (`Supply.refill`). What was held before is dropped: tasks that fetch at once each bring a
  block, and the supply keeps the latest.
- A call needs at most `block` ids, which the type of the driver's source says.

`Supply.given_nodup`: whatever the moves of one process, no id is given twice, when the blocks
fetched are disjoint, which is what the sequence promises. The ids are natural numbers here; a
context holds them as `Int64` (`context`), which is the same number below `2 ^ 63`, the
sequence's largest value.
-/

@[expose] public section

namespace Lanes.Db.Ids

/-- The ids a process holds and has not given: from `next` up to `limit`, not included. -/
structure Supply where
  next : Nat := 0
  limit : Nat := 0
  deriving DecidableEq, Repr

namespace Supply

/-- The first of the next `n` ids held, which are taken; `none`, and nothing taken, when fewer
are held. -/
def take (s : Supply) (n : Nat) : Option Nat × Supply :=
  if s.next + n ≤ s.limit then (some s.next, { s with next := s.next + n }) else (none, s)

/-- The supply after a call took the first `n` ids of a block fetched at `first`. -/
def refill (first block n : Nat) : Supply := { next := first + n, limit := first + block }

end Supply

/-- The context of a call that began at `moment` and was given the `n` ids from `first`. -/
def context (moment : Moment) (first n : Nat) : Handler.Ctx n :=
  { moment with block := .ofFn fun i => Int64.ofNat (first + i.val) }

/-! ## No id twice -/

/-- What the driver does for one call that needs `n` ids. -/
inductive Move where
  /-- Take from what is held, if that many are. -/
  | held (n : Nat)
  /-- Take from a block fetched at `first`. -/
  | fetched (first n : Nat)

/-- The ids a move gives its call, and the supply after it. -/
def Supply.move (block : Nat) (s : Supply) : Move → List Nat × Supply
  | .held n =>
    match s.take n with
    | (some first, s') => (List.range' first n, s')
    | (none, s') => ([], s')
  | .fetched first n => (List.range' first n, Supply.refill first block n)

/-- Every id the moves give, from the supply `s`. -/
def Supply.given (block : Nat) (s : Supply) : List Move → List Nat
  | [] => []
  | m :: ms => (s.move block m).1 ++ (s.move block m).2.given block ms

/-- Where the moves fetched a block. -/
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

/-- Every id given is one that was held, or of a block fetched since; and none is given
twice. -/
theorem Supply.given_spec (block : Nat) : ∀ (ms : List Move) (s : Supply), Fits block ms →
    (fetches ms).Pairwise (Apart block) → s.Within block ms →
    (s.given block ms).Nodup ∧ ∀ x ∈ s.given block ms,
      (s.next ≤ x ∧ x < s.limit) ∨ ∃ f ∈ fetches ms, f ≤ x ∧ x < f + block := by
  intro ms
  induction ms with
  | nil => intro s _ _ _; simp [Supply.given]
  | cons m ms ih =>
    intro s hfit hpair hwithin
    cases m with
    | held n =>
      simp only [fetches] at hpair hwithin ⊢
      simp only [Supply.given, Supply.move, Supply.take]
      by_cases hn : s.next + n ≤ s.limit
      · simp only [hn, ↓reduceIte]
        have hwithin' : Supply.Within block { s with next := s.next + n } ms := by
          rcases hwithin with he | ⟨c, hc, hl, ha⟩
          · exact .inl (by simp only; omega)
          · exact .inr ⟨c, by simp only; omega, hl, ha⟩
        obtain ⟨hnd, hmem⟩ := ih { s with next := s.next + n } hfit hpair hwithin'
        refine ⟨List.nodup_append.mpr ⟨List.nodup_range', hnd, fun x hx y hy hxy => ?_⟩,
          fun x hx => ?_⟩
        · subst hxy
          have hx := List.mem_range'_1.mp hx
          rcases hmem x hy with h | ⟨f, hf, h⟩
          · simp only at h; omega
          · rcases hwithin with he | ⟨c, hc, hl, ha⟩
            · omega
            · rcases ha f hf with h' | h' <;> omega
        · rcases List.mem_append.mp hx with hx | hx
          · have hx := List.mem_range'_1.mp hx
            exact .inl (by omega)
          · rcases hmem x hx with h | h
            · exact .inl (by simp only at h; omega)
            · exact .inr h
      · simp only [hn, ↓reduceIte, List.nil_append]
        exact ih s hfit hpair hwithin
    | fetched first n =>
      simp only [fetches, List.pairwise_cons] at hpair
      simp only [Fits] at hfit
      simp only [Supply.given, Supply.move, Supply.refill, fetches]
      have hwithin' : Supply.Within block { next := first + n, limit := first + block } ms :=
        .inr ⟨first, by simp only; omega, Nat.le_refl _, hpair.1⟩
      obtain ⟨hnd, hmem⟩ := ih _ hfit.2 hpair.2 hwithin'
      refine ⟨List.nodup_append.mpr ⟨List.nodup_range', hnd, fun x hx y hy hxy => ?_⟩,
        fun x hx => ?_⟩
      · subst hxy
        have hx := List.mem_range'_1.mp hx
        rcases hmem x hy with h | ⟨f, hf, h⟩
        · simp only at h; omega
        · rcases hpair.1 f hf with h' | h' <;> omega
      · rcases List.mem_append.mp hx with hx | hx
        · have hx := List.mem_range'_1.mp hx
          exact .inr ⟨first, List.mem_cons_self, by omega⟩
        · rcases hmem x hx with h | ⟨f, hf, h⟩
          · exact .inr ⟨first, List.mem_cons_self, by simp only at h; omega⟩
          · exact .inr ⟨f, List.mem_cons_of_mem _ hf, h⟩

/-- **No id twice.** A process that starts with nothing held gives no id to two calls, whatever
its moves, when no call takes more than a block and the blocks it fetches are disjoint. -/
theorem Supply.given_nodup (block : Nat) (ms : List Move) (hfit : Fits block ms)
    (hblocks : (fetches ms).Pairwise (Apart block)) : (({} : Supply).given block ms).Nodup :=
  (Supply.given_spec block ms {} hfit hblocks (.inl (Nat.le_refl _))).1

end Lanes.Db.Ids
