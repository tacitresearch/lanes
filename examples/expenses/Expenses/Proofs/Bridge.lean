/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Lanes.Semantics.Bag
public import Lanes.Semantics.Sums

/-!
# From Lanes' sums and bags to Mathlib's

Lanes uses no Mathlib (D112), so it states what it proves over its own replacements: a sum over
every value of a type is `Lanes.Enum.sum`, and a bag is `Lanes.Bag`. An application whose proofs
use Mathlib moves a Lanes statement into Mathlib's terms with these lemmas, and then has all of
Mathlib's lemmas about it.

- `Lanes.Enum.sum_eq_sum`: `Enum.sum g` is `∑ a, g a`, for a type that is also a `Fintype`.
- `Lanes.Enum.countP_values`: how many values a predicate holds of is the card of its `Finset`.
- `Lanes.Bag.equivMultiset`: a bag is a multiset (both are lists up to order), and the
  `toMultiset_*` lemmas say that it maps `0`, `+`, `::ₘ`, `map`, `erase`, `count`, `card`,
  `∈` and `≤` to Mathlib's.

A proof file imports this; a module that runs never does (Lanes rule 1.6).
-/

@[expose] public section

namespace Lanes

namespace Enum

variable {α : Type} [Enum α] [DecidableEq α] [Fintype α]

/-- The values of `α` that `Enum` lists, each once, are all of them. -/
theorem toFinset_values : (values α).toFinset = Finset.univ := by
  ext a; simp

/-- A sum over every value, in Lanes' terms, is one in Mathlib's. -/
theorem sum_eq_sum {M : Type} [AddCommMonoid M] (g : α → M) : Enum.sum g = ∑ a, g a := by
  rw [Enum.sum, ← List.sum_toFinset g nodup_values, toFinset_values]

/-- How many values `p` holds of. -/
theorem countP_values (p : α → Bool) :
    (values α).countP p = (Finset.univ.filter fun a => p a).card := by
  rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (nodup_values.filter _),
    List.toFinset_filter, toFinset_values]

end Enum

namespace Bag

universe u

variable {α : Type u} {β : Type u}

/-- The multiset of a bag's elements. -/
def toMultiset : Bag α → Multiset α :=
  Bag.lift (fun l => (l : Multiset α)) fun _ _ h => Multiset.coe_eq_coe.mpr h

/-- The bag of a multiset's elements. -/
def ofMultiset : Multiset α → Bag α :=
  Quotient.lift (fun l => (l : Bag α)) fun _ _ h => Bag.coe_eq_coe.mpr h

@[simp] theorem toMultiset_coe (l : List α) : toMultiset (l : Bag α) = (l : Multiset α) := rfl

@[simp] theorem ofMultiset_coe (l : List α) : ofMultiset (l : Multiset α) = (l : Bag α) := rfl

/-- A bag is a multiset. -/
def equivMultiset : Bag α ≃ Multiset α where
  toFun := toMultiset
  invFun := ofMultiset
  left_inv s := by induction s using Bag.ind; rfl
  right_inv s := Quotient.inductionOn s fun _ => rfl

@[simp] theorem toMultiset_zero : toMultiset (0 : Bag α) = 0 := rfl

@[simp] theorem toMultiset_add (s t : Bag α) :
    toMultiset (s + t) = toMultiset s + toMultiset t := by
  induction s using Bag.ind; induction t using Bag.ind; rfl

/-- Lanes' `::ₘ` and Mathlib's are both open here, so each is written out. -/
@[simp] theorem toMultiset_cons (a : α) (s : Bag α) :
    toMultiset (Bag.cons a s) = Multiset.cons a (toMultiset s) := by
  induction s using Bag.ind; rfl

@[simp] theorem toMultiset_singleton (a : α) : toMultiset ({a} : Bag α) = {a} := rfl

@[simp] theorem toMultiset_map (f : α → β) (s : Bag α) :
    toMultiset (s.map f) = (toMultiset s).map f := by
  induction s using Bag.ind; rfl

@[simp] theorem mem_toMultiset {a : α} {s : Bag α} : a ∈ toMultiset s ↔ a ∈ s := by
  induction s using Bag.ind; simp

@[simp] theorem card_toMultiset (s : Bag α) : Multiset.card (toMultiset s) = s.card := by
  induction s using Bag.ind; simp

theorem toMultiset_injective : Function.Injective (toMultiset : Bag α → Multiset α) :=
  equivMultiset.injective

section Count

variable [DecidableEq α]

@[simp] theorem toMultiset_erase (s : Bag α) (a : α) :
    toMultiset (s.erase a) = (toMultiset s).erase a := by
  induction s using Bag.ind; rfl

@[simp] theorem count_toMultiset (a : α) (s : Bag α) :
    (toMultiset s).count a = s.count a := by
  induction s using Bag.ind; simp

/-- `≤` on bags is `≤` on multisets: both say that one has no element more often. -/
@[simp] theorem toMultiset_le {s t : Bag α} : toMultiset s ≤ toMultiset t ↔ s ≤ t := by
  rw [Multiset.le_iff_count, le_iff_count]
  simp

end Count

end Bag

end Lanes
