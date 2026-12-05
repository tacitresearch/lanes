/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Web.Auth.Password
public import Lanes.Data.Declare

/-!
Failed log-in attempt policy, as pure data: the count of failed attempts that locks an account.
Durable, time-expiring lockouts and sessions live in database rows (`Lanes/Web/Auth/Rows.lean`),
which apply `Attempts` in each transaction. Password hashing is `Lanes.Web.Auth.Password`'s.
-/

@[expose] public section

namespace Lanes.Auth

/-- Failed log-ins since the account was last unlocked. At `limit` the account locks, and stays
locked until the application unlocks it, by a timer or by hand. -/
structure Attempts where
  failures : Nat := 0
  locked : Bool := false
  deriving DecidableEq, Repr, Hashable

namespace Attempts

def fail (a : Attempts) (limit : Nat) : Attempts :=
  let failures := a.failures + 1
  { failures := min failures limit, locked := a.locked || limit ≤ failures }

def succeed (a : Attempts) : Attempts :=
  { a with failures := 0 }

def unlock : Attempts := {}

/-- What a run of log-ins can do: never more than `limit` failures are counted, and an account
with that many is locked. -/
def Bounded (limit : Nat) (a : Attempts) : Prop :=
  a.failures ≤ limit ∧ (a.failures = limit → 0 < limit → a.locked)

theorem bounded_fail (limit : Nat) (a : Attempts) : Bounded limit (a.fail limit) := by
  simp only [Bounded, fail]
  refine ⟨Nat.min_le_right .., fun heq hpos => ?_⟩
  simp only [Bool.or_eq_true, decide_eq_true_eq]
  omega

theorem bounded_succeed (limit : Nat) (a : Attempts) : Bounded limit a.succeed := by
  simp only [Bounded, succeed]
  omega

/-- `n + 1` failures in a row: the count stops at `limit`, and the account is locked from the
failure that brings it there. -/
theorem fail_repeat (limit : Nat) (a : Attempts) (n : Nat) :
    Nat.repeat (·.fail limit) (n + 1) a
      = { failures := min (a.failures + n + 1) limit,
          locked := a.locked || decide (limit ≤ a.failures + n + 1) } := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.repeat, ih]
    simp only [fail, mk.injEq]
    refine ⟨by omega, ?_⟩
    apply Bool.eq_iff_iff.mpr
    cases a.locked <;> simp <;> omega

/-- From `unlock`, an account is locked exactly once it has failed `limit` times in a row, and at
least once. -/
theorem locked_unlock_repeat (limit n : Nat) :
    (Nat.repeat (·.fail limit) n unlock).locked = (decide (0 < n) && decide (limit ≤ n)) := by
  cases n with
  | zero => rfl
  | succ n =>
    rw [fail_repeat limit unlock n]
    simp [unlock, Nat.add_comm]

/-- Only `unlock` unlocks an account. -/
theorem locked_stays {a : Attempts} (h : a.locked) (limit : Nat) :
    (a.fail limit).locked ∧ a.succeed.locked := by
  simp [fail, succeed, h]

end Attempts

end Lanes.Auth
