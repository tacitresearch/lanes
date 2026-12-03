/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Db.Store
public import Lanes.Db.Sequenced

/-! # The runner of a sequenced table's numbering (`Db.Sequenced.sequence`): a batch whenever something may have been written, and after a time with nothing, until a batch is not full -/

@[expose] public section

namespace Lanes.Db

open Std.Async

structure Sequencer.Config where
  /-- Rows numbered by a call; 0 reads as 1. -/
  batch_max : Nat := 64
  /-- A wait with no hint ends after this, so that a hint lost costs at most this. -/
  wake_ms : Nat := 1000
  /-- Calls of one turn at most, so that a backlog does not hold the runner from its stop. -/
  calls_max : Nat := 64

/-- Run `number`, which numbers at most a batch and answers how many it numbered (none when it
failed), after each hint of `wait` and each `wake_ms`, until a call numbers fewer than
`batch_max`, fails, or `calls_max` calls were made. A failure is said on standard error, at most
once a minute. What it returns stops it, and returns once the runner has ended: within
`wake_ms`, after the call it is making. -/
def Sequencer.start (cfg : Sequencer.Config) (number : Nat → Async (Option Nat))
    (wait : Nat → Async Bool) : IO (BaseIO Unit) := do
  let stopped ← IO.mkRef false
  let stopSignal : IO.Promise Unit ← IO.Promise.new
  let batch := max 1 cfg.batch_max
  let said_ms ← IO.mkRef (none : Option Nat)
  let failed (why : String) : IO Unit := do
    let now ← IO.monoMsNow
    unless (← said_ms.get).any (now < · + 60000) do
      said_ms.set (some now)
      IO.eprintln s!"lanes: a sequencer's call failed, and staged rows wait: {why}"
  let run : IO Unit := do
    while !(← stopped.get) do
      let woken : Async Unit := Async.race
        (do discard <| wait cfg.wake_ms)
        (do discard <| await stopSignal.result?)
      discard <| IO.wait (← woken.asTask)
      for _ in [0:max 1 cfg.calls_max] do
        if ← stopped.get then break
        match ← IO.wait (← (number batch).asTask) with
        | .ok (some n) => if n < batch then break
        | .ok none =>
          failed "the store did not number them"
          break
        | .error e =>
          failed (toString e)
          break
  let running ← IO.asTask run (prio := .dedicated)
  -- Waited for here, while the process runs: a wait's timer does not fire once `main` has returned.
  return do
    stopped.set true
    stopSignal.resolve ()
    discard <| IO.wait running

/-- A standalone `Program` for running `Sequenced.sequence` on any `Store`. -/
def Sequenced.program {α : Type} (s : Sequenced α) : Program Nat Nat where
  schema := s.tables
  handler := { txn := s.sequence }
  kind _ := s.base.table.name ++ ".sequence"

/-- Start a sequencer for `s` directly on `store`, decoupled from the application's HTTP
`Program Q A`. -/
def Sequencer.startOnStore {S α : Type} [Store S] (store : S) (s : Sequenced α)
    (cfg : Sequencer.Config := {})
    (wait : Nat → Async Bool := fun ms => do Std.Async.sleep (.ofNat ms); return true) :
    Async (Except (List String) (BaseIO Unit)) := do
  match ← Store.start store s.program with
  | .error errs => return .error errs
  | .ok calls =>
    let number (batch : Nat) : Async (Option Nat) := do
      match ← calls.call batch with
      | .committed n => return some n
      | .failed _ | .unknown => return none
    return .ok (← Sequencer.start cfg number wait)

end Lanes.Db
