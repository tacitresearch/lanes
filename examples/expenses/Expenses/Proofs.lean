/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Lanes.Semantics
public import Expenses
public import Expenses.Proofs.Bridge

/-!
# What a group owes adds up, and the plan settles it

`Check.lean` checks these on small groups. Here they are proved for every finite set of members,
with Mathlib: sums over `Finset.univ` (`Finset.sum_add_distrib`, `Finset.sum_ite_eq`,
`Finset.sum_const`), cards of filtered `Finset`s, and arithmetic in the field `ℚ` (`field_simp`,
`linarith`). Lanes' own lemmas are moved into those terms by `Expenses.Proofs.Bridge`.

- `sum_share`: the shares of an expense add up to the amount, whatever the number of sharers.
- `balanced`: in every reachable state of every group, under every environment model, the
  balances add up to zero.
- `settle_plan`: when the balances add up to zero, paying as `plan` says leaves every balance
  at zero; `settles` puts the two together, and `length_plan_le` bounds the payments.
-/

@[expose] public section

namespace Expenses

open Lanes

variable {M : Type} [DecidableEq M] [Enum M] [Fintype M]

/-! ### The members, and sums over them -/

omit [Enum M] [Fintype M] in
theorem dedup_eq_nub (l : List M) : dedup l = nub l := by
  induction l with
  | nil => rfl
  | cons m l ih => simp only [dedup, nub, ih]

omit [Fintype M] in
/-- The members are Lanes' `Enum.values`: every value, each once. -/
theorem members_eq : members M = Enum.values M := dedup_eq_nub _

/-- A sum over the members is a sum over `Finset.univ`. -/
theorem sum_members {β : Type} [AddCommMonoid β] (f : M → β) :
    ((members M).map f).sum = ∑ m, f m := by
  rw [members_eq, ← Enum.sum_eq_sum]; rfl

omit [Fintype M] in
/-- A table is the function it was made from. -/
theorem tabulate_eq (f : M → Rat) : tabulate f = f := by
  funext m
  have lookup : ∀ l : List M, m ∈ l → (l.map fun a => (a, f a)).lookup m = some (f m) := by
    intro l hl
    induction l with
    | nil => simp at hl
    | cons a l ih =>
      by_cases h : m = a
      · subst h; simp
      · simp only [List.mem_cons, h, false_or] at hl
        have hne : (m == a) = false := by simp [h]
        simp [List.lookup, hne, ih hl]
  simp [tabulate, lookup (members M) (by simp [members_eq])]

/-- The number of sharers is the card of a `Finset`. -/
theorem sharers_eq (among : List M) : sharers among = (Finset.univ.filter (· ∈ among)).card := by
  simp only [sharers, members_eq]
  exact Enum.countP_values _

/-! ### Expenses and payments keep the sum at zero -/

/-- The shares of an expense add up to what was paid. -/
theorem sum_share (amount : Rat) (among : List M) (h : sharers among ≠ 0) :
    ∑ m, share amount among m = amount := by
  rw [sharers_eq] at h
  simp only [share, sharers_eq]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  field_simp

/-- What a payment does to one balance. -/
def delta (p : Payment M) (m : M) : Rat :=
  (if m = p.src then p.amount else 0) - (if m = p.dst then p.amount else 0)

omit [Enum M] [Fintype M] in
theorem paid_eq (owed : M → Rat) (p : Payment M) (m : M) :
    Group.paid owed p m = owed m + delta p m := by
  simp only [Group.paid, delta]; ring

omit [Enum M] in
/-- A payment moves money between two members and leaves the sum as it was. -/
theorem sum_delta (p : Payment M) : ∑ m, delta p m = 0 := by
  simp [delta, Finset.sum_sub_distrib]

/-- The balances add up to zero: what some are owed, the others owe. -/
def Balanced (g : Group M) : Prop := ∑ m, g.owed m = 0

/-- Every group stays balanced, whatever it is sent. -/
theorem Group.balanced (G : Type) [DecidableEq G] (self : G) :
    (group (M := M) G self).Invariant Balanced := by
  apply Actor.Inductive.invariant
  refine ⟨by simp [Balanced, group], ?_, fun _ g h => by simpa [group] using h⟩
  intro _ g msg h
  cases msg with
  | expense req payer amount among =>
    simp only [group]
    split_ifs with _ hsharers
    · exact h
    · exact h
    · simp only [Balanced, Group.expense, tabulate_eq, Finset.sum_sub_distrib,
        Finset.sum_add_distrib, sum_share amount among hsharers, Finset.sum_ite_eq',
        Finset.mem_univ, ite_true]
      unfold Balanced at h
      linarith
  | payment req p =>
    simp only [group]
    split_ifs
    · exact h
    · exact h
    · simp only [Balanced, Group.pay, tabulate_eq, paid_eq, Finset.sum_add_distrib, sum_delta]
      simpa [Balanced] using h
  | balances req => simpa [group] using h
  | settleUp req hub => simpa [group] using h

/-- In every reachable state of the system, under every environment model, restarts included,
each group's balances add up to zero. -/
theorem balanced (G : Type) [DecidableEq G] (env : EnvModel (sig G M)) (g : G) :
    (expenses G M).Invariant env fun c => ∑ m, (c.state g).owed m = 0 :=
  System.invariant_of_actor (expenses G M) g (Group.balanced G g) env

/-! ### Settling up -/

omit [Enum M] [Fintype M] in
/-- Payments add their deltas. -/
theorem settle_eq (owed : M → Rat) (payments : List (Payment M)) (m : M) :
    settle owed payments m = owed m + (payments.map (delta · m)).sum := by
  induction payments generalizing owed with
  | nil => simp [settle]
  | cons p ps ih =>
    change settle (Group.paid owed p) ps m = _
    rw [ih, paid_eq, List.map_cons, List.sum_cons]; ring

omit [DecidableEq M] [Enum M] [Fintype M] in
theorem sum_map_filterMap {α β : Type} (f : α → Option β) (g : β → Rat) (l : List α) :
    ((l.filterMap f).map g).sum = (l.map fun a => ((f a).map g).getD 0).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => cases h : f a <;> simp [h, ih]

omit [Enum M] [Fintype M] in
/-- What the plan's payment for `q`, if any, does to `m`'s balance: `q` is square, and `hub`
takes over what `q` was owed. -/
theorem delta_planFor (owed : M → Rat) (hub q m : M) :
    ((planFor owed hub q).map (delta · m)).getD 0
      = if q = hub then 0 else (if m = hub then owed q else 0) - (if m = q then owed q else 0) := by
  unfold planFor
  by_cases hq : q = hub
  · simp [hq]
  · simp only [hq, ite_false]
    split_ifs <;> simp_all [delta] <;> linarith

/-- When the balances add up to zero, paying as the plan through `hub` says leaves every
balance at zero. -/
theorem settle_plan (owed : M → Rat) (hub : M) (h : ∑ m, owed m = 0) :
    settle owed (plan owed hub) = fun _ => 0 := by
  funext m
  rw [settle_eq, plan, sum_map_filterMap, sum_members]
  simp only [delta_planFor]
  by_cases hm : m = hub
  · subst hm
    have : ∀ q, (if q = m then (0 : Rat) else (owed q - if m = q then owed q else 0))
        = owed q - (if q = m then owed q else 0) := by
      intro q; by_cases hq : q = m <;> simp [hq, Ne.symm]
    simp only [ite_true, this, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, h]
    ring
  · have : ∀ q, (if q = hub then (0 : Rat) else ((if m = hub then owed q else 0)
        - if m = q then owed q else 0)) = -(if m = q then owed q else 0) := by
      intro q; by_cases hq : q = hub
      · subst hq; simp [hm]
      · simp [hq, hm]
    simp only [this, Finset.sum_neg_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    ring

/-- The plan has a payment for each member but `hub` at most. -/
theorem length_plan_le (owed : M → Rat) (hub : M) :
    (plan owed hub).length ≤ Fintype.card M - 1 := by
  rw [plan, List.length_filterMap_eq_countP]
  calc (members M).countP (fun q => (planFor owed hub q).isSome)
      ≤ (members M).countP (fun q => q ≠ hub) :=
        List.countP_mono_left fun q _ hq => by
          simp only [decide_eq_true_eq]
          rintro rfl
          simp [planFor] at hq
    _ = (Finset.univ.filter (· ≠ hub)).card := by rw [members_eq]; exact Enum.countP_values _
    _ = Fintype.card M - 1 := by
        rw [Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]

/-- In every reachable state, under every environment model, the plan the group gives settles
it: paying as it says leaves every member square. -/
theorem settles (G : Type) [DecidableEq G] (env : EnvModel (sig G M)) (g : G) (hub : M) :
    (expenses G M).Invariant env fun c =>
      settle (c.state g).owed (plan (c.state g).owed hub) = fun _ => 0 :=
  fun c hc => settle_plan _ hub (balanced G env g c hc)

end Expenses
