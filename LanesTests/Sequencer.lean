/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lanes

/-! The sequencer's runner (`Sequencer.start`): after a hint it calls until a call numbers fewer than `batch_max`, at most `calls_max` calls a turn, and a timer wakes it with no hint. -/

namespace LanesTests.Sequencer

open Lanes Lanes.Db Std.Async

def within (ms : Nat) (p : IO Bool) : IO Bool := do
  for _ in [0:ms / 10] do
    if ← p then return true
    IO.sleep 10
  p

/-- A sequencer whose calls answer `answers` in turn, then 0; how many calls it made after a
hint, given `cfg`. -/
def turn (cfg : Sequencer.Config) (answers : List Nat) : IO Nat := do
  let left ← IO.mkRef answers
  let calls ← IO.mkRef 0
  let hint ← Hint.new
  let number : Nat → Async (Option Nat) := fun _ => do
    calls.modify (· + 1)
    left.modifyGet fun | n :: rest => (some n, rest) | [] => (some 0, [])
  let stop ← Sequencer.start cfg number hint.wait
  hint.give
  discard <| within 2000 do return (← left.get).isEmpty || cfg.calls_max ≤ (← calls.get)
  IO.sleep 100
  stop
  calls.get

def hints : IO (List (String × Bool)) := do
  let h ← Hint.new
  h.give
  let early ← (h.wait 1000).block
  let t0 ← IO.monoMsNow
  let none_ ← (h.wait 100).block
  let waited := (← IO.monoMsNow) - t0
  h.give
  let once ← (h.wait 1000).block
  let twice ← (h.wait 50).block
  -- Two concurrent waiters: both wake on a single `give` without clobbering each other.
  let h2 ← Hint.new
  let w1 ← (h2.wait 2000).asTask
  let w2 ← (h2.wait 2000).asTask
  IO.sleep 20
  let tGive ← IO.monoMsNow
  h2.give
  let r1 ← IO.wait w1
  let r2 ← IO.wait w2
  let wakeMs := (← IO.monoMsNow) - tGive
  let bothWoke := (r1 matches .ok true) && (r2 matches .ok true) && wakeMs < 1000
  -- Cancellable Deadline.Slot: finish cancels firing; expiry triggers callback once.
  let fired ← IO.mkRef 0
  let slot ← Deadline.Slot.new
  let armed1 ← slot.arm 50 (fired.modify (· + 1))
  let late1 ← slot.finish
  IO.sleep 90
  let noFalseFire := armed1 && !late1 && (← fired.get) == 0
  let armed2 ← slot.arm 40 (fired.modify (· + 1))
  IO.sleep 100
  let firedOnce := armed2 && (← fired.get) == 1
  slot.cancel
  return [
    ("hint: a hint given before the wait is taken, a wait with none ends after its time, and a hint is taken once",
      early && !none_ && 90 ≤ waited && once && !twice),
    ("hint: concurrent waiters both wake on give without clobbering", bothWoke),
    ("deadline slot: finish cancels timer and expiry fires callback once",
      noFalseFire && firedOnce)]

def live : IO (List (String × Bool)) := do
  let full ← turn { batch_max := 2, wake_ms := 60000, calls_max := 64 } [2, 2, 1]
  let capped ← turn { batch_max := 2, wake_ms := 60000, calls_max := 3 } [2, 2, 2, 2, 2]
  let woken ← IO.mkRef 0
  let stop ← Sequencer.start { batch_max := 2, wake_ms := 50 }
    (fun _ => do woken.modify (· + 1); return some 0) (fun ms => do Std.Async.sleep (.ofNat ms); return false)
  let ticked ← within 2000 do return 2 ≤ (← woken.get)
  stop
  return [
    ("sequencer: after a hint it calls until a call numbers fewer than batch_max", full == 3),
    ("sequencer: a turn makes at most calls_max calls", capped == 3),
    ("sequencer: with no hint, wake_ms wakes it", ticked)] ++ (← hints)

end LanesTests.Sequencer
