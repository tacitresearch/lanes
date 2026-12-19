/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Std.Async
public import Lanes.Db.Backend
public import Lanes.Db.Prune
public import Lanes.Lib.Time.IO.Clock

/-! Periodic crash-only retention pruner (`Pruner.start`) running each `PruneTask`. -/

public section

namespace Lanes.Db

open Std.Async

/-- A running background pruner: runs each `PruneTask` on its interval and stops cleanly. -/
structure Pruner where
  stop : Async Unit

namespace Pruner

private def sleepStep_ms : UInt32 := 100

/-- Start a background pruner running `tasks` periodically on `store`.
Every prune runs as a normal `SERIALIZABLE` transaction at `PruneTask.cutoff?`, `retention_ms` before
the wall clock; while the clock reads less than `retention_ms`, a task does not run. Crash-only: holds no durable state in memory. Calling `Pruner.stop` stops the
loop promptly and waits for any in-flight prune transaction to finish. -/
def start {S E : Type} [DbState S] (store : Store S E) (tasks : List (PruneTask S E))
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
          if let some cutoff_ms := task.cutoff? moment.now_ms then
            discard <|
              (do IO.wait (← (store.txn task.name moment (task.run cutoff_ms)).asTask)).toBaseIO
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
