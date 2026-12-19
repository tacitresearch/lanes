/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Db.Jobs
public import Lanes.Db.Idempotency

/-! Retention prune tasks (`PruneTask`) for terminal jobs and old idempotency keys. -/

@[expose] public section

namespace Lanes.Db

/-- One periodic retention prune task over a typed `Db.Store`. -/
structure PruneTask (S E : Type) [DbState S] where
  /-- Kind name recorded in `Db.Counts` (for example `"prune.jobs"`, `"prune.keys"`). -/
  name : String
  /-- How often to run the prune transaction, in milliseconds. -/
  interval_ms : Nat := 60_000
  /-- Retention window in milliseconds: rows older than `now_ms - retention_ms` are pruned. -/
  retention_ms : Nat := 7 * 24 * 60 * 60 * 1000
  /-- Pure `SERIALIZABLE` prune transaction given the cutoff wall-clock timestamp `cutoff_ms`. -/
  run : Int64 → TxnM S E Nat

/-- The cutoff a prune task runs at when the wall clock reads `now_ms`: `retention_ms` before it,
or `none`, and no run, while the clock reads less than `retention_ms` or more than an `Int64`
holds past it (`cutoff?_eq_some`). What a run deletes at that cutoff is its task's `run`: each task
proves its own (for sessions, `Auth.Rows.Sessions.pruneTask_takes_ended`). -/
def PruneTask.cutoff? {S E : Type} [DbState S] (task : PruneTask S E) (now_ms : Nat) :
    Option Int64 :=
  if task.retention_ms ≤ now_ms ∧ now_ms - task.retention_ms < 2 ^ 63 then
    some (Int64.ofNat (now_ms - task.retention_ms))
  else none

/-- **A prune's cutoff is exactly its retention before now**, and not negative. -/
theorem PruneTask.cutoff?_eq_some {S E : Type} [DbState S] {task : PruneTask S E}
    {now_ms : Nat} {c : Int64} (h : task.cutoff? now_ms = some c) :
    0 ≤ c.toInt ∧ c.toInt + task.retention_ms = now_ms := by
  unfold PruneTask.cutoff? at h
  split at h
  · rename_i hle
    cases h
    rw [Int64.toInt_ofNat_of_lt hle.2]
    omega
  · cases h

/-- Prune terminal jobs (`.done`, `.failed`, `.cancelled`) older than `retention_ms` via
`Jobs.Queue.pruneTerminalBefore`. -/
def PruneTask.jobs {S E W : Type} [DbState S] (q : Jobs.Queue S W)
    (name : String := "prune.jobs") (interval_ms : Nat := 60_000)
    (retention_ms : Nat := 7 * 24 * 60 * 60 * 1000) : PruneTask S E where
  name := name
  interval_ms := interval_ms
  retention_ms := retention_ms
  run := fun cutoff_ms => q.pruneTerminalBefore cutoff_ms

/-- Prune idempotency keys older than `retention_ms` via `IdempotencyKeys.pruneBefore`. -/
def PruneTask.keys {S E A : Type} [DbState S] (k : IdempotencyKeys S A)
    (name : String := "prune.keys") (interval_ms : Nat := 60_000)
    (retention_ms : Nat := 7 * 24 * 60 * 60 * 1000) : PruneTask S E where
  name := name
  interval_ms := interval_ms
  retention_ms := retention_ms
  run := fun cutoff_ms => k.pruneBefore cutoff_ms

end Lanes.Db
