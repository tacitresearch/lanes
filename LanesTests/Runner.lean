/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lanes

/-! A runner's offloads: at `offload_max` works off its thread one more is refused, a held work
ends told `done` on the thread, and one that ends after the stop is told `stopped`. -/

namespace LanesTests.Runner

open Lanes Lanes.Runtime

/-- Waits up to `deadline_ms` for `p`. -/
def within (p : IO.Promise Bool) (deadline_ms : Nat) : IO Bool := do
  let start ← IO.monoMsNow
  repeat
    if ← IO.hasFinished p.result? then return (p.result?.get).getD false
    if (← IO.monoMsNow) - start ≥ deadline_ms then return false
    IO.sleep 5
  return false

/-- `offload_max := 1`: a held work runs, one more is refused, and the held one ends `done`. -/
def atBound : IO (List (String × Bool)) := do
  let (runner, place) ← Runner.start { offload_max := 1 } pure fun _ => {}
  let gate ← IO.Promise.new (α := Unit)
  let first ← IO.Promise.new (α := Bool)
  let second ← (runner.submit (none : Option Bool) fun _ k => do
    discard <| place.offloadCancellable (discard <| IO.wait gate.result?) fun
      | .done () => first.resolve true
      | _ => first.resolve false
    discard <| place.offloadCancellable (pure ()) fun t =>
      k (some (t matches .refused))).block
  gate.resolve ()
  let firstDone ← within first 5000
  runner.stop
  return [("runner: one offload past offload_max is refused", second == some true),
    ("runner: the offload at offload_max ends done", firstDone)]

/-- Work offloaded before the runner stops, ending after it, is told `stopped`, not dropped. -/
def stoppedMidWork : IO (List (String × Bool)) := do
  let (runner, place) ← Runner.start {} pure fun _ => {}
  let gate ← IO.Promise.new (α := Unit)
  let begun ← IO.Promise.new (α := Bool)
  let told ← IO.asTask ((runner.submit (none : Option Bool) fun _ k => do
    discard <| place.offloadCancellable (do begun.resolve true; discard <| IO.wait gate.result?)
      fun t => k (some (t matches .stopped))).block)
  let started ← within begun 5000
  runner.stop
  gate.resolve ()
  let answer ← IO.wait told
  return [("runner: work that ends after the runner stops is told stopped",
    started && answer matches .ok (some true))]

def live : IO (List (String × Bool)) := return (← atBound) ++ (← stoppedMidWork)

end LanesTests.Runner
