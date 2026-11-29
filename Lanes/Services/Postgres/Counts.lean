/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Db.Retry
public import Lanes.Lib.Metrics

/-!
# What the typed store's driver counts

The calls of the typed store, counted by kind of request, pure, so that the driver
(`Lanes/Services/Postgres/IO/Db.lean`) only applies these functions to a reference (rule 3.9).

A `Tally` is the counts of one kind: calls begun, attempts ended, the attempts among them that a
conflict rolled back, and calls ended, by outcome. The driver tells it three things: a call began
(`Tally.called`), an attempt ended (`Tally.attempted`), a call ended (`Tally.ended`).

`Tallies kinds_max` holds a tally for each of at most `kinds_max` kinds, the bound in its type
(rule 2.6), and one more, `other`, for every call of a kind past them. A kind is a name the
application gives a request, never the request. What the driver tells of a call changes the tally
its kind is counted in and no other (`Tallies.get_count`).

`Tallies.families` is the counts as metrics, for the server's metrics page.
-/

@[expose] public section

namespace Lanes.Postgres.Typed

open Lanes.Db

/-- The counts of one kind of request. -/
structure Tally where
  /-- Calls begun. -/
  calls : Nat := 0
  /-- Attempts ended, each a transaction of its own. -/
  attempts : Nat := 0
  /-- Attempts a conflict rolled back. -/
  conflicts : Nat := 0
  committed : Nat := 0
  /-- Calls failed at `attempts_max`, the last attempt rolled back by a conflict. -/
  conflicted : Nat := 0
  /-- Calls failed at `attempts_max`, the last attempt dropped. -/
  unavailable : Nat := 0
  /-- Calls whose transaction aborted. -/
  aborted : Nat := 0
  /-- Calls a statement of which the server refused, or passed the connection's bounds. -/
  errors : Nat := 0
  /-- Calls whose `COMMIT` was lost. -/
  unknown : Nat := 0
  deriving DecidableEq, Repr

namespace Tally

def called (t : Tally) : Tally :=
  { t with calls := t.calls + 1 }

def attempted {A : Type} (a : Attempt A) (t : Tally) : Tally :=
  { t with attempts := t.attempts + 1
           conflicts := if a matches .conflict then t.conflicts + 1 else t.conflicts }

def ended {A : Type} (r : Result A) (t : Tally) : Tally :=
  match r with
  | .committed _ => { t with committed := t.committed + 1 }
  | .failed .conflict => { t with conflicted := t.conflicted + 1 }
  | .failed .unavailable => { t with unavailable := t.unavailable + 1 }
  | .failed (.aborted _) => { t with aborted := t.aborted + 1 }
  | .failed (.error _) => { t with errors := t.errors + 1 }
  | .unknown => { t with unknown := t.unknown + 1 }

/-- The counts of both. -/
def add (a b : Tally) : Tally where
  calls := a.calls + b.calls
  attempts := a.attempts + b.attempts
  conflicts := a.conflicts + b.conflicts
  committed := a.committed + b.committed
  conflicted := a.conflicted + b.conflicted
  unavailable := a.unavailable + b.unavailable
  aborted := a.aborted + b.aborted
  errors := a.errors + b.errors
  unknown := a.unknown + b.unknown

/-- The calls ended, by the name of their outcome on the metrics page. -/
def outcomes (t : Tally) : List (String × Nat) :=
  [("committed", t.committed), ("conflict", t.conflicted), ("unavailable", t.unavailable),
    ("aborted", t.aborted), ("error", t.errors), ("unknown", t.unknown)]

end Tally

/-- The kind that calls past the bound are counted under. -/
def overflow : String := "other"

/-- A tally for each of at most `kinds_max` kinds, in the order they were first counted, and
`other` for every call of a kind past them, or named `overflow`. -/
structure Tallies (kinds_max : Nat) where
  kinds : List (String × Tally) := []
  other : Tally := {}
  bounded : kinds.length ≤ kinds_max := by simp

namespace Tallies

variable {kinds_max : Nat}

/-- Whether a call of `kind` is counted under its own name: it has a tally, or there is room for
one. -/
def named (t : Tallies kinds_max) (kind : String) : Bool :=
  kind != overflow && (t.kinds.any (·.1 == kind) || t.kinds.length < kinds_max)

/-- The kind a call of `kind` is counted under. -/
def slot (t : Tallies kinds_max) (kind : String) : String :=
  if t.named kind then kind else overflow

/-- The tally of the calls counted under `kind`. -/
def get (t : Tallies kinds_max) (kind : String) : Tally :=
  if kind = overflow then t.other else (t.kinds.lookup kind).getD {}

def change (kind : String) (f : Tally → Tally) (l : List (String × Tally)) :
    List (String × Tally) :=
  l.map fun (k, c) => if k = kind then (k, f c) else (k, c)

/-- Apply `f` to the tally a call of `kind` is counted in. -/
def count (kind : String) (f : Tally → Tally) (t : Tallies kinds_max) : Tallies kinds_max :=
  if kind = overflow then { t with other := f t.other }
  else if t.kinds.any (·.1 == kind) then
    { t with kinds := change kind f t.kinds
             bounded := by rw [change, List.length_map]; exact t.bounded }
  else if h : t.kinds.length < kinds_max then
    { t with kinds := t.kinds ++ [(kind, f {})], bounded := by rw [List.length_append]; exact h }
  else { t with other := f t.other }

theorem lookup_change (kind j : String) (f : Tally → Tally) : ∀ l : List (String × Tally),
    (change kind f l).lookup j = if j = kind then (l.lookup j).map f else l.lookup j
  | [] => by simp [change]
  | (k, c) :: rest => by
    have ih := lookup_change kind j f rest
    simp only [change, List.map_cons] at ih ⊢
    by_cases hk : k = kind
    · subst hk
      by_cases hj : j = k
      · subst hj; simp [List.lookup]
      · simpa [List.lookup, hj, beq_eq_false_iff_ne.mpr hj] using ih
    · by_cases hj : j = k
      · subst hj; simp [List.lookup, hk]
      · simpa [List.lookup, hk, beq_eq_false_iff_ne.mpr hj] using ih

/-- What is counted of a call of `kind` changes the tally its kind is counted under, and leaves
every other as it was. -/
theorem get_count (t : Tallies kinds_max) (kind j : String) (f : Tally → Tally) :
    (t.count kind f).get j = if j = t.slot kind then f (t.get j) else t.get j := by
  unfold count slot named
  by_cases hover : kind = overflow
  · by_cases hj : j = overflow <;> simp [get, hover, hj]
  by_cases hany : t.kinds.any (·.1 == kind) = true
  · by_cases hj : j = overflow
    · simp [get, hover, hany, hj, Ne.symm hover]
    · by_cases hjk : j = kind
      · subst hjk
        obtain ⟨p, hp, hkey⟩ := List.any_eq_true.mp hany
        have : (t.kinds.lookup j).isSome = true :=
          List.lookup_isSome_iff.mpr ⟨p, hp, beq_iff_eq.mpr (beq_iff_eq.mp hkey).symm⟩
        cases hl : t.kinds.lookup j <;> simp_all [get, lookup_change]
      · simp [get, hover, hany, hj, hjk, lookup_change]
  by_cases hroom : t.kinds.length < kinds_max
  · by_cases hj : j = overflow
    · simp [get, hover, hany, hroom, hj, Ne.symm hover]
    · by_cases hjk : j = kind
      · subst hjk
        have : t.kinds.lookup j = none := List.lookup_eq_none_iff.mpr fun p hp =>
          bne_iff_ne.mpr fun hkey => hany (List.any_eq_true.mpr ⟨p, hp, by simp [hkey]⟩)
        simp [get, hover, hany, hroom, List.lookup_append, this, List.lookup]
      · simp [get, hover, hany, hroom, hj, hjk, List.lookup_append, List.lookup,
          beq_eq_false_iff_ne.mpr hjk]
  · by_cases hj : j = overflow <;> simp [get, hover, hany, hroom, hj]

/-- Every tally with the kind it is counted under, `other` last. -/
def all (t : Tallies kinds_max) : List (String × Tally) :=
  t.kinds ++ [(overflow, t.other)]

/-- The tallies of two cores of one process, as one: each tally of `b` is added where `a`
counts its kind. -/
def merge (a b : Tallies kinds_max) : Tallies kinds_max :=
  b.all.foldl (fun t (kind, c) => t.count kind (·.add c)) a

/-- The counts as metrics, each sample labelled with its kind. -/
def families (t : Tallies kinds_max) : List Metrics.Family :=
  let byKind := fun (count : Tally → Nat) =>
    Metrics.Series.counter (t.all.map fun (kind, c) => ([("kind", kind)], count c))
  [ { name := "lanes_store_calls_total", help := "Calls of the typed store begun, by kind of request."
      series := byKind (·.calls) },
    { name := "lanes_store_attempts_total"
      help := "Attempts of those calls ended, each a transaction of its own."
      series := byKind (·.attempts) },
    { name := "lanes_store_conflicts_total"
      help := "Attempts rolled back by a serialization failure, a deadlock or a unique violation."
      series := byKind (·.conflicts) },
    { name := "lanes_store_calls_ended_total"
      help := "Calls ended, by outcome: committed; conflict or unavailable, failed at attempts_max; \
        aborted by its transaction; error, a statement refused; unknown, the COMMIT lost."
      series := .counter (t.all.flatMap fun (kind, c) =>
        c.outcomes.map fun (outcome, n) => ([("kind", kind), ("outcome", outcome)], n)) } ]

end Tallies

end Lanes.Postgres.Typed
