/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Db.Counts
public import Lanes.Db.DbM
public import Lanes.Db.Retry

/-! Shared pure call-execution flow across backends: lazy retry-memoized `freshId` (`IdMemo`), serialization-failure retry/backoff decisions, deadline budgets, and `Counts`/`Tally` accounting. -/

@[expose] public section

namespace Lanes.Db.CallFlow

/-- Retry, backoff, and overall call deadline parameters shared across store drivers. -/
structure Config where
  attempts_max : Nat := 5
  backoff_ms : Nat := 10
  backoffMax_ms : Nat := 200
  deadline_ms : Option Nat := none
  deriving DecidableEq, Repr

/-- Per-call state carried across retry attempts: attempt counter, start timestamp, and lazy
retry-memoized `freshId` buffer (`IdMemo`). -/
structure RetryState where
  attempt : Nat := 0
  started_ms : Nat := 0
  memo : DbM.IdMemo := {}
  deriving DecidableEq, Repr

/-- Outcome of deciding what to do after an attempt ends. -/
inductive Decision (A : Type) where
  | done (result : Result A)
  | retry (wait_ms : Nat) (next : RetryState)
  deriving DecidableEq, Repr

/-- Clamp a millisecond duration or timeout to `UInt32` without wrapping. -/
def clampUInt32 (n : Nat) : UInt32 :=
  (min n 4294967295).toUInt32

/-- Whether a SQLSTATE indicates a serialization failure (`40001`) or deadlock (`40P01`). -/
def isSerializationFailure (sqlstate : String) : Bool :=
  sqlstate == "40001" || sqlstate == "40P01"

/-- Whether a SQLSTATE is safe to retry for a pure transaction: serialization failure, deadlock,
or unique violation (`23505`). -/
def isRetryableSqlState (sqlstate : String) : Bool :=
  isSerializationFailure sqlstate || sqlstate == "23505"

/-- Remaining call deadline budget in milliseconds, or `none` when no overall deadline is set. -/
def remaining_ms (deadline_ms : Option Nat) (started_ms now_ms : Nat) : Option Nat :=
  deadline_ms.map fun d => d - (now_ms - started_ms)

/-- Whether the call's overall deadline budget has elapsed. -/
def expired (deadline_ms : Option Nat) (started_ms now_ms : Nat) : Bool :=
  match deadline_ms with
  | none => false
  | some d => d ≤ now_ms - started_ms

/-- Decide whether to finish with a `Result` or wait `wait_ms` and retry with updated `RetryState`,
honoring `attempts_max`, bounded exponential/jitter backoff, and `deadline_ms`. -/
def decide {A : Type} (cfg : Config) (st : RetryState) (now_ms jitter : Nat) (a : Attempt A) :
    Decision A :=
  match Retry.next cfg.attempts_max st.attempt a with
  | some r => .done r
  | none =>
    let wait := Retry.backoff_ms cfg.backoff_ms cfg.backoffMax_ms st.attempt jitter
    let overBudget := match cfg.deadline_ms with
      | none => false
      | some d => d ≤ (now_ms - st.started_ms) + wait
    if overBudget then
      match a with
      | .conflict => .done (.failed .conflict)
      | .dropped | .committed _ | .aborted _ | .unknown | .error _ => .done (.failed .unavailable)
    else
      .retry wait { st with attempt := st.attempt + 1 }

/-- Look up slot `slot` in the call's retry-memoized `freshId` buffer; `none` means the driver
must draw a fresh id from the store's sequence/supply and pass it to `recordId`. -/
def takeId (st : RetryState) (slot : Nat) : Option Int64 :=
  st.memo.memo[slot]?

/-- Record a freshly drawn id at the next slot of `st.memo` so retries replay it identically. -/
def recordId (st : RetryState) (id : Int64) : RetryState :=
  { st with memo := { st.memo with memo := st.memo.memo ++ [id] } }

/-- Pure `Tallies` accounting hooks matching `Tally.called`, `Tally.attempted`, and `Tally.ended`. -/
def onCall {kinds_max : Nat} (kind : String) (t : Tallies kinds_max) : Tallies kinds_max :=
  t.count kind Tally.called

def onAttempt {kinds_max : Nat} {A : Type} (kind : String) (a : Attempt A)
    (t : Tallies kinds_max) : Tallies kinds_max :=
  t.count kind (Tally.attempted a)

def onEnd {kinds_max : Nat} {A : Type} (kind : String) (r : Result A)
    (t : Tallies kinds_max) : Tallies kinds_max :=
  t.count kind (Tally.ended r)

theorem clampUInt32_le (n : Nat) : (clampUInt32 n).toNat ≤ n := by
  unfold clampUInt32
  have h : min n 4294967295 < UInt32.size := by
    change min n 4294967295 < 4294967296
    omega
  rw [Nat.toUInt32, UInt32.toNat_ofNat', Nat.mod_eq_of_lt h]
  exact Nat.min_le_left n 4294967295

theorem decide_committed {A : Type} (cfg : Config) (st : RetryState) (now_ms jitter : Nat) (a : A) :
    decide cfg st now_ms jitter (.committed a) = .done (.committed a) := rfl

theorem decide_unknown {A : Type} (cfg : Config) (st : RetryState) (now_ms jitter : Nat) :
    decide cfg st now_ms jitter (.unknown : Attempt A) = .done .unknown := rfl

theorem decide_wait_le {A : Type} {cfg : Config} {st next : RetryState}
    {now_ms jitter wait : Nat} {a : Attempt A}
    (h : decide cfg st now_ms jitter a = .retry wait next) :
    wait ≤ cfg.backoffMax_ms ∧ st.attempt + 1 < cfg.attempts_max ∧ next.memo = st.memo := by
  unfold decide at h
  cases hnext : Retry.next cfg.attempts_max st.attempt a with
  | some _ => simp [hnext] at h
  | none =>
    simp only [hnext] at h
    have hlt : st.attempt + 1 < cfg.attempts_max := by
      cases a <;> simp [Retry.next] at hnext
      all_goals exact hnext
    cases hdl : cfg.deadline_ms with
    | none =>
      simp only [hdl] at h
      injection h with hwait hst
      subst hwait hst
      exact ⟨Retry.backoff_le .., hlt, rfl⟩
    | some d =>
      simp only [hdl] at h
      split at h
      · cases a <;> simp at h
      · injection h with hwait hst
        subst hwait hst
        exact ⟨Retry.backoff_le .., hlt, rfl⟩

theorem decide_respects_deadline {A : Type} {cfg : Config} {d : Nat}
    {st next : RetryState} {now_ms jitter wait : Nat} {a : Attempt A}
    (hd : cfg.deadline_ms = some d)
    (h : decide cfg st now_ms jitter a = .retry wait next) :
    (now_ms - st.started_ms) + wait < d := by
  unfold decide at h
  cases hnext : Retry.next cfg.attempts_max st.attempt a with
  | some _ => simp [hnext] at h
  | none =>
    simp only [hnext, hd] at h
    split at h
    · cases a <;> simp at h
    · rename_i hnot
      injection h with hwait _
      subst hwait
      simp only [decide_eq_true_eq] at hnot
      omega

theorem takeId_recordId (st : RetryState) (id : Int64) :
    takeId (recordId st id) st.memo.memo.length = some id := by
  simp [takeId, recordId]

theorem takeId_recordId_preserved (st : RetryState) (id : Int64) {slot : Nat}
    (h : slot < st.memo.memo.length) :
    takeId (recordId st id) slot = takeId st slot := by
  simp [takeId, recordId, List.getElem?_append_left h]

end Lanes.Db.CallFlow
