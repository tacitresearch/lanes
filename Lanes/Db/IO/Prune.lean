/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Std.Async
public import Lanes.Db.Backend
public import Lanes.Db.Jobs
public import Lanes.Db.Once
public import Lanes.Runtime.IO.Clock

/-! Periodic crash-only retention pruner (`Pruner.start`) for terminal jobs and old idempotency keys. -/

public section

namespace Lanes.Db

open Std.Async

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

/-- A running background pruner: runs each `PruneTask` on its interval and stops cleanly. -/
structure Pruner where
  stop : Async Unit

namespace Pruner

private def sleepStep_ms : UInt32 := 100

/-- Start a background pruner running `tasks` periodically on `store`.
Every prune runs as a normal `SERIALIZABLE` transaction with `cutoff_ms = now_ms - retention_ms`
(clamped at `0`). Crash-only: holds no durable state in memory. Calling `Pruner.stop` stops the
loop promptly and waits for any in-flight prune transaction to finish. -/
def start {S E : Type} [Tables S] (store : Store S E) (tasks : List (PruneTask S E))
    (runImmediately : Bool := false) : IO Pruner := do
  if tasks.isEmpty then
    return { stop := pure () }
  let stopped ← IO.mkRef false
  let now0 ← IO.monoMsNow
  let due ← IO.mkRef (tasks.toArray.map fun t =>
    if runImmediately then now0 else now0 + max 1 t.interval_ms)
  let run : IO Unit := do
    repeat
      if ← stopped.get then break
      let now ← IO.monoMsNow
      let mut nextWake := now + 1000
      for idx in [0:tasks.length] do
        if ← stopped.get then break
        let some task := tasks[idx]? | continue
        let dueAt := (← due.get).getD idx now
        if dueAt ≤ now then
          let moment ← Moment.read
          let cutoff_ms := Int64.ofNat (moment.now_ms - task.retention_ms)
          discard <| (do IO.wait (← (store.txn task.name moment (task.run cutoff_ms)).asTask)).toBaseIO
          let after ← IO.monoMsNow
          let next := after + max 1 task.interval_ms
          due.modify fun a => a.setIfInBounds idx next
          nextWake := min nextWake next
        else
          nextWake := min nextWake dueAt
      if ← stopped.get then break
      let after ← IO.monoMsNow
      let mut rem := if nextWake > after then nextWake - after else 0
      while rem > 0 do
        if ← stopped.get then break
        let step := min rem sleepStep_ms.toNat
        IO.sleep step.toUInt32
        rem := rem - step
  let task ← IO.asTask run (prio := .dedicated)
  return {
    stop := do
      stopped.set true
      discard <| Async.ofIOTask (pure task)
  }

end Pruner

end Lanes.Db
