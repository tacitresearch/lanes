/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Db.Basic

/-!
# A call, its attempts, and when the driver tries again

A call runs a transaction to its outcome (`Outcome`): committed with its answer, aborted with
its own error, failed (it did not take effect), or unknown (the connection was lost after
`COMMIT` was sent). The driver runs it in attempts, each a transaction of its own, and decides after each with `Retry.next`, pure, which
`Lanes/Services/Postgres/IO/Core.lean` only follows: a conflict (a serialization failure, a
deadlock, or what `Postgres.Sql.retryable` counts with them), or an attempt dropped before
`COMMIT` was sent (a connection lost, or a server that could not serve now,
`Postgres.Sql.unavailable`), did not commit, so it is tried again, up to `attempts_max` attempts,
after the wait `Retry.backoff_ms` gives; anything else ends the call. A lost `COMMIT` is never
tried again: it may have committed.
-/

@[expose] public section

namespace Lanes.Db

/-- Why a call failed. A failed call did not take effect. -/
inductive Failure where
  /-- Every attempt met a serialization failure or a deadlock. -/
  | conflict
  /-- In every attempt, before `COMMIT` was sent, there was no connection, it was lost, or the
  server could not serve now. -/
  | unavailable
  /-- The call asked what its schema does not admit, or an answer did not read as its type. -/
  | refused (why : String)
  /-- The store refused an operation, with its code for why: on PostgreSQL a SQLSTATE, `54000`
  when a statement or its reply passed the connection's bounds. -/
  | error (code : String)
  deriving DecidableEq, Repr, Hashable

def Failure.describe : Failure → String
  | .conflict => "serialization conflict"
  | .unavailable => "database unavailable"
  | .refused why => why
  | .error code => if code.isEmpty then "database error" else s!"database error ({code})"

/-- How a call of a query or transaction that aborts with an `E` ended, on every store. -/
inductive Outcome (E α : Type) where
  /-- It committed with `value`. -/
  | ok (value : α)
  /-- It rolled back with its own `err`. -/
  | aborted (err : E)
  /-- It did not take effect (HTTP 503). -/
  | failed (why : Failure)
  /-- After `COMMIT` was sent the connection was lost, or the server could not serve now: it may
  or may not have committed (HTTP 504). -/
  | unknown (why : String)
  deriving DecidableEq, Repr, Hashable

namespace Outcome

def map {E α β : Type} (f : α → β) : Outcome E α → Outcome E β
  | .ok a => .ok (f a)
  | .aborted e => .aborted e
  | .failed why => .failed why
  | .unknown why => .unknown why

def mapError {E E' α : Type} (f : E → E') : Outcome E α → Outcome E' α
  | .ok a => .ok a
  | .aborted e => .aborted (f e)
  | .failed why => .failed why
  | .unknown why => .unknown why

/-- What `unknown` carries when a `COMMIT` was lost. -/
def lostCommit : String := "commit outcome unknown"

end Outcome

/-- How one attempt ended. -/
inductive Attempt (E A : Type) where
  | committed (a : A)
  /-- The transaction aborted with its own error: rolled back. -/
  | aborted (e : E)
  /-- It asked what its schema does not admit, or an answer did not read as its type: rolled
  back. -/
  | refused (why : String)
  /-- A serialization failure or a deadlock: rolled back. -/
  | conflict
  /-- Before `COMMIT` was sent there was no connection, it was lost, or the server could not
  serve now: not committed. -/
  | dropped
  /-- After `COMMIT` was sent the connection was lost, or the server could not serve now. -/
  | unknown
  /-- Another error, with the store's code for it: rolled back. -/
  | error (code : String)
  deriving DecidableEq, Repr, Hashable

def Attempt.map {E A B : Type} (f : A → B) : Attempt E A → Attempt E B
  | .committed a => .committed (f a)
  | .aborted e => .aborted e
  | .refused why => .refused why
  | .conflict => .conflict
  | .dropped => .dropped
  | .unknown => .unknown
  | .error code => .error code

namespace Retry

/-- After attempt `n`, counted from 0, ended so: the call's result, or `none` to try again. -/
def next {E A : Type} (attempts_max n : Nat) : Attempt E A → Option (Outcome E A)
  | .committed a => some (.ok a)
  | .aborted e => some (.aborted e)
  | .refused why => some (.failed (.refused why))
  | .error s => some (.failed (.error s))
  | .unknown => some (.unknown Outcome.lostCommit)
  | .conflict => if n + 1 < attempts_max then none else some (.failed .conflict)
  | .dropped => if n + 1 < attempts_max then none else some (.failed .unavailable)

/-- How long the driver waits before the attempt after attempt `n`: from `base_ms`, twice as long
each time, at most `max_ms`, the second half of it drawn by `jitter`. A conflict means another
transaction is still running or committing; an attempt made at once meets it again, and calls
that met meet again unless they wait apart. -/
def backoff_ms (base_ms max_ms n jitter : Nat) : Nat :=
  let full := min max_ms (base_ms * 2 ^ min n (max_ms.log2 + 1))
  full / 2 + jitter % (full / 2 + 1)

private theorem lt_two_pow_log2_succ : ∀ n : Nat, n < 2 ^ (n.log2 + 1)
  | 0 => by decide
  | n + 1 => by
    rw [Nat.log2_def]
    split
    · have ih := lt_two_pow_log2_succ ((n + 1) / 2)
      rw [Nat.pow_succ] at *
      omega
    · omega

private theorem min_pow_capped (base_ms max_ms n : Nat) :
    min max_ms (base_ms * 2 ^ min n (max_ms.log2 + 1)) = min max_ms (base_ms * 2 ^ n) := by
  by_cases hbase : base_ms = 0
  · simp [hbase]
  · by_cases hn : n ≤ max_ms.log2 + 1
    · simp [Nat.min_eq_left hn]
    · have hlog : max_ms < 2 ^ (max_ms.log2 + 1) := lt_two_pow_log2_succ max_ms
      have h1 : max_ms ≤ base_ms * 2 ^ (max_ms.log2 + 1) := by
        have := Nat.le_mul_of_pos_left (2 ^ (max_ms.log2 + 1)) (Nat.pos_of_ne_zero hbase)
        omega
      have hpow : 2 ^ (max_ms.log2 + 1) ≤ 2 ^ n :=
        Nat.pow_le_pow_right (by decide) (by omega)
      have h2 : max_ms ≤ base_ms * 2 ^ n := by
        have := Nat.mul_le_mul_left base_ms hpow
        omega
      have hmin : min n (max_ms.log2 + 1) = max_ms.log2 + 1 := Nat.min_eq_right (by omega)
      rw [hmin, Nat.min_eq_left h1, Nat.min_eq_left h2]

theorem backoff_le (base_ms max_ms n jitter : Nat) : backoff_ms base_ms max_ms n jitter ≤ max_ms := by
  simp only [backoff_ms]
  have hmin := Nat.min_le_left max_ms (base_ms * 2 ^ min n (max_ms.log2 + 1))
  generalize min max_ms (base_ms * 2 ^ min n (max_ms.log2 + 1)) = full at *
  have := Nat.mod_lt jitter (Nat.add_one_pos (full / 2))
  omega

theorem half_le_backoff (base_ms max_ms n jitter : Nat) :
    min max_ms (base_ms * 2 ^ n) / 2 ≤ backoff_ms base_ms max_ms n jitter := by
  simp only [backoff_ms, min_pow_capped]
  omega

/-- The driver's loop, over the outcomes of its attempts from attempt `n`. -/
def loop {E A : Type} (attempts_max : Nat) (n : Nat) : List (Attempt E A) → Outcome E A
  | [] => .failed .unavailable
  | a :: rest =>
    match next attempts_max n a with
    | some r => r
    | none => loop attempts_max (n + 1) rest

end Retry

end Lanes.Db
