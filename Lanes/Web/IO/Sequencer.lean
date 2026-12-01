/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Db.Store

/-! # The runner of a sequenced table's numbering (`Db.Sequenced.sequence`): a batch whenever something may have been written, and after a time with nothing, until a batch is not full -/

@[expose] public section

namespace Lanes.Db

open Std.Async

structure Sequencer.Config where
  /-- Rows numbered by a call. -/
  batch_max : Nat := 64
  /-- A wait with no hint ends after this, so that a hint lost costs at most this. -/
  wake_ms : Nat := 1000
  /-- Calls of one turn at most, so that a backlog does not hold the runner from its stop. -/
  calls_max : Nat := 64

/-- Run `number`, which numbers at most a batch and answers how many it numbered (none when it
failed), after each hint of `wait` and each `wake_ms`, until a call numbers fewer than
`batch_max`. What it returns stops it. -/
def Sequencer.start (cfg : Sequencer.Config) (number : Nat → Async (Option Nat))
    (wait : Nat → Async Bool) : IO (BaseIO Unit) := do
  let stopped ← IO.mkRef false
  let run : IO Unit := do
    while !(← stopped.get) do
      discard <| IO.wait (← (wait cfg.wake_ms).asTask)
      for _ in [0:max 1 cfg.calls_max] do
        if ← stopped.get then break
        match ← IO.wait (← (number cfg.batch_max).asTask) with
        | .ok (some n) => if n < cfg.batch_max then break
        | .ok none | .error _ => break
  discard <| IO.asTask run (prio := .dedicated)
  return stopped.set true

end Lanes.Db
