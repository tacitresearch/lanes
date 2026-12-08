/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Db.Jobs
public import Lanes.Db.Once

/-! Retention prune tasks (`PruneTask`) for terminal jobs and old idempotency keys. -/

@[expose] public section

namespace Lanes.Db

/-- One periodic retention prune task over a typed `Db.Store`. -/
structure PruneTask (S E : Type) [Tables S] where
  /-- Kind name recorded in `Db.Counts` (for example `"prune.jobs"`, `"prune.keys"`). -/
  name : String
  /-- How often to run the prune transaction, in milliseconds. -/
  interval_ms : Nat := 60_000
  /-- Retention window in milliseconds: rows older than `now_ms - retention_ms` are pruned. -/
  retention_ms : Nat := 7 * 24 * 60 * 60 * 1000
  /-- Pure `SERIALIZABLE` prune transaction given the cutoff wall-clock timestamp `cutoff_ms`. -/
  run : Int64 → TxnM S E Nat

/-- Prune terminal jobs (`.done`, `.failed`, `.cancelled`) older than `retention_ms` via
`Jobs.Queue.pruneTerminalBeforeM`. -/
def PruneTask.jobs {S E W : Type} [Tables S] (q : Jobs.Queue S W)
    (name : String := "prune.jobs") (interval_ms : Nat := 60_000)
    (retention_ms : Nat := 7 * 24 * 60 * 60 * 1000) : PruneTask S E where
  name := name
  interval_ms := interval_ms
  retention_ms := retention_ms
  run := fun cutoff_ms => q.pruneTerminalBeforeM cutoff_ms

/-- Prune idempotency keys older than `retention_ms` via `Keys.pruneBeforeM`. -/
def PruneTask.keys {S E A : Type} [Tables S] (k : Keys S A)
    (name : String := "prune.keys") (interval_ms : Nat := 60_000)
    (retention_ms : Nat := 7 * 24 * 60 * 60 * 1000) : PruneTask S E where
  name := name
  interval_ms := interval_ms
  retention_ms := retention_ms
  run := fun cutoff_ms => k.pruneBeforeM cutoff_ms

end Lanes.Db
