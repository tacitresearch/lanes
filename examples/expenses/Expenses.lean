/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes

/-!
# Shared expenses

Groups of people who share costs: a flat, a trip, a team lunch. Each group is an actor that keeps
what each member is owed, in exact rationals (Lean core's `Rat`), never rounded. A member records
an expense they paid, split equally among some members; a member records a payment to another;
anyone asks for the balances, and for a plan of payments that settles the group up.

Properties, proved in `Expenses.Proofs` with Mathlib:

- the balances of a group add up to zero in every reachable state (`Expenses.balanced`): what
  some are owed, the others owe;
- the shares of an expense add up to the amount paid (`Expenses.sum_share`);
- paying as the settle-up plan says leaves every balance at zero (`Expenses.settle_plan`), in
  every reachable state (`Expenses.settles`), with at most one payment fewer than there are
  members (`Expenses.length_plan_le`).

This module imports Lanes and Lean core only: the program that runs links no Mathlib (Lanes
rule 1.6). The proofs import it.
-/

@[expose] public section

namespace Expenses

open Lanes

/-- Identifies a client request, so a response can be matched to it (rule 1.5). -/
abbrev ReqId := Nat

/-- `src` pays `dst` `amount`. -/
structure Payment (M : Type) where
  src : M
  dst : M
  amount : Rat
  deriving DecidableEq, Repr, Hashable

inductive Request (G M : Type) where
  /-- `payer` paid `amount` for `among`, who share it equally. -/
  | expense (req : ReqId) (group : G) (payer : M) (amount : Rat) (among : List M)
  | payment (req : ReqId) (group : G) (payment : Payment M)
  | balances (req : ReqId) (group : G)
  /-- The payments that settle the group up, each to or from `hub`. -/
  | settleUp (req : ReqId) (group : G) (hub : M)
  deriving DecidableEq, Repr, Hashable

inductive Outcome (M : Type) where
  | recorded
  | refused (reason : String)
  /-- What each member is owed: a negative balance is a debt. -/
  | balances (owed : List (M × Rat))
  | plan (payments : List (Payment M))
  deriving DecidableEq, Repr, Hashable

structure Response (M : Type) where
  req : ReqId
  outcome : Outcome M
  deriving DecidableEq, Repr, Hashable

inductive Msg (M : Type) where
  | expense (req : ReqId) (payer : M) (amount : Rat) (among : List M)
  | payment (req : ReqId) (payment : Payment M)
  | balances (req : ReqId)
  | settleUp (req : ReqId) (hub : M)
  deriving DecidableEq, Repr, Hashable

abbrev sig (G M : Type) [DecidableEq G] [DecidableEq M] : Signature where
  Id := G
  Msg _ := Msg M
  In := Request G M
  Out := Response M

variable {M : Type} [DecidableEq M] [Enum M]

/-- A list without its repeats: of each element, the last. -/
def dedup : List M → List M
  | [] => []
  | m :: l => if m ∈ l then dedup l else m :: dedup l

/-- Every member, each once. `Enum` lists every value but may repeat one. -/
def members (M : Type) [DecidableEq M] [Enum M] : List M := dedup (Enum.all (α := M))

/-- `f` kept as a table of its values, so that a balance is looked up, not recomputed through
every expense ever recorded. -/
def tabulate (f : M → Rat) : M → Rat :=
  let table := (members M).map fun m => (m, f m)
  fun m => (table.lookup m).getD 0

/-- How many members share an expense split among `among`: those it names, each once. -/
def sharers (among : List M) : Nat := (members M).countP (· ∈ among)

/-- What member `m` owes of an expense of `amount` split equally among `among`. -/
def share (amount : Rat) (among : List M) (m : M) : Rat :=
  if m ∈ among then amount / sharers among else 0

/-- What each member is owed. -/
structure Group (M : Type) where
  owed : M → Rat

namespace Group

/-- `payer` paid `amount` for `among`. -/
def expense (g : Group M) (payer : M) (amount : Rat) (among : List M) : Group M :=
  ⟨tabulate fun m => g.owed m + (if m = payer then amount else 0) - share amount among m⟩

/-- Balances after a payment: the payer is owed more (or owes less), the payee less. -/
def paid (owed : M → Rat) (p : Payment M) : M → Rat :=
  fun m => owed m + (if m = p.src then p.amount else 0) - (if m = p.dst then p.amount else 0)

def pay (g : Group M) (p : Payment M) : Group M := ⟨tabulate (paid g.owed p)⟩

instance : BEq (Group M) := ⟨fun g h => (members M).all fun m => g.owed m == h.owed m⟩
instance [Hashable M] : Hashable (Group M) :=
  ⟨fun g => hash ((members M).map fun m => (m, g.owed m))⟩
instance [Repr M] : Repr (Group M) :=
  ⟨fun g _ => repr ((members M).map fun m => (m, g.owed m))⟩

end Group

/-- The payment that settles member `m` with `hub`: `m` pays what it owes, or is paid what it is
owed. -/
def planFor (owed : M → Rat) (hub m : M) : Option (Payment M) :=
  if m = hub then none
  else if owed m < 0 then some ⟨m, hub, -owed m⟩
  else if 0 < owed m then some ⟨hub, m, owed m⟩
  else none

/-- The payments that settle a group up through `hub`, one for each other member not square. -/
def plan (owed : M → Rat) (hub : M) : List (Payment M) := (members M).filterMap (planFor owed hub)

/-- Balances after the payments, in order. -/
def settle (owed : M → Rat) (payments : List (Payment M)) : M → Rat :=
  payments.foldl Group.paid owed

/-- A group's actor. A crash keeps the balances; a restart of the process starts every group
again from nothing owed. -/
def group (G : Type) [DecidableEq G] (self : G) : (sig G M).Actor self (Group M) where
  init := ⟨fun _ => 0⟩
  step g
    | .expense req payer amount among =>
      if amount ≤ 0 then (g, [.emit ⟨req, .refused "the amount must be positive"⟩])
      else if sharers among = 0 then (g, [.emit ⟨req, .refused "no member shares it"⟩])
      else (g.expense payer amount among, [.emit ⟨req, .recorded⟩])
    | .payment req p =>
      if p.amount ≤ 0 then (g, [.emit ⟨req, .refused "the amount must be positive"⟩])
      else if p.src = p.dst then (g, [.emit ⟨req, .refused "a member cannot pay themselves"⟩])
      else (g.pay p, [.emit ⟨req, .recorded⟩])
    | .balances req => (g, [.emit ⟨req, .balances ((members M).map fun m => (m, g.owed m))⟩])
    | .settleUp req hub => (g, [.emit ⟨req, .plan (plan g.owed hub)⟩])
  recover g := (g, [])

abbrev expenses (G M : Type) [DecidableEq G] [DecidableEq M] [Enum M] : System (sig G M) where
  State _ := Group M
  actor := group G
  accept
    | .expense req g payer amount among => ⟨g, .expense req payer amount among⟩
    | .payment req g p => ⟨g, .payment req p⟩
    | .balances req g => ⟨g, .balances req⟩
    | .settleUp req g hub => ⟨g, .settleUp req hub⟩

section Check

/-- The balances add up to zero: computed, for the checker. -/
def balancedB (g : Group M) : Bool := ((members M).map g.owed).sum == 0

/-- Paying as the plan through `hub` says leaves no one owed anything: computed, for the
checker. -/
def settlesB (g : Group M) (hub : M) : Bool :=
  let after := settle g.owed (plan g.owed hub)
  (members M).all fun m => after m == 0

end Check

end Expenses
