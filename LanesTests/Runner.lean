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

/-- `queue_max := 1`, the thread held by a call: of two more, one waits and one is refused at
once; the held call and the waiting one end told. -/
def queueBound : IO (List (String × Bool)) := do
  let (runner, _) ← Runner.start { queue_max := 1 } (fun _ => pure ()) fun _ => {}
  let gate ← IO.Promise.new (α := Unit)
  let begun ← IO.Promise.new (α := Bool)
  let held ← IO.asTask ((runner.submit false fun _ k => do
    begun.resolve true
    discard <| IO.wait gate.result?
    k true).block)
  let started ← within begun 5000
  let b ← IO.asTask ((runner.submit false fun _ k => k true).block)
  let c ← IO.asTask ((runner.submit false fun _ k => k true).block)
  let first ← IO.mkRef (none : Option Bool)
  let start ← IO.monoMsNow
  repeat
    if ← IO.hasFinished b then first.set (some ((← IO.wait b) matches .ok false)); break
    if ← IO.hasFinished c then first.set (some ((← IO.wait c) matches .ok false)); break
    if (← IO.monoMsNow) - start ≥ 5000 then break
    IO.sleep 5
  gate.resolve ()
  let ends := [← IO.wait held, ← IO.wait b, ← IO.wait c]
  runner.stop
  let firstRan ← first.get
  return [("runner: past queue_max a call is refused at once, while one within it waits",
      started && firstRan == some true),
    ("runner: the held call and the one within queue_max end told",
      (ends.filter (· matches .ok true)).length == 2)]

/-- `offloadKept` at `offload_max := 1`: the cancel of work that runs is kept until it is told,
and that of work refused, told before the offload returns, is never kept. -/
def keptCancels : IO (List (String × Bool)) := do
  let (runner, place) ← Runner.start { offload_max := 1 } pure fun _ => {}
  let gate ← IO.Promise.new (α := Unit)
  let first ← IO.Promise.new (α := Bool)
  let kept ← IO.mkRef ([] : List String)
  let keep (name : String) : BaseIO Unit → BaseIO Unit := fun _ => kept.modify (name :: ·)
  let drop (name : String) : BaseIO Unit := kept.modify (·.erase name)
  let counts ← (runner.submit (none : Option (List String × Bool × List String)) fun _ k => do
    offloadKept place.offloadCancellable (keep "held") (drop "held")
      (discard <| IO.wait gate.result?) fun
        | .done () => first.resolve true
        | _ => first.resolve false
    let running ← kept.get
    let refused ← IO.mkRef false
    offloadKept place.offloadCancellable (keep "refused") (drop "refused") (pure ()) fun t =>
      refused.set (t matches .refused)
    k (some (running, ← refused.get, ← kept.get))).block
  gate.resolve ()
  let firstDone ← within first 5000
  let after ← kept.get
  runner.stop
  return [("runner: the cancel of work off the place is kept while it runs, and that of work refused is not kept",
      counts == some (["held"], true, ["held"])),
    ("runner: a cancel kept is dropped once its work is told", firstDone && after.isEmpty)]

def live : IO (List (String × Bool)) :=
  return (← atBound) ++ (← stoppedMidWork) ++ (← queueBound) ++ (← keptCancels)

end LanesTests.Runner
