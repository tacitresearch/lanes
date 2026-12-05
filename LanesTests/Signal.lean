/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lanes
import LanesTests.Live

/-!
Stopping on a signal. The drain a server does is decided by `Http.Shutdown.step`, checked here on
runs of looks at the requests in flight; `Running.stopOnSignal` is run in a child process by
`LanesTests/Ops.lean`. Live, `awaitStopSignal` is sent a real SIGTERM by this process to itself while
its waiter is listening, and returns `none` while the process lives on.
-/

namespace LanesTests.Signal

open Lanes Lanes.Http Std.Async

/-- The actions of a drain of `drain_ms` begun at `0`, looked at at each `(now_ms, inFlight)`. -/
def drainRun (drain_ms : Nat) (looks : List (Nat × Nat)) : List (Nat × Shutdown.Action) :=
  let start := Shutdown.step drain_ms .serving (.signal 0)
  let (_, acts) := looks.foldl (init := (start.1, start.2.map (0, ·))) fun (p, acts) (now, n) =>
    let (p, more) := Shutdown.step drain_ms p (.tick now n)
    (p, acts ++ more.map (now, ·))
  acts

def tests : List (String × Bool) :=
  [ ("shutdown: a drain stops as soon as nothing is in flight, and once",
      drainRun 1000 [(10, 2), (20, 1), (30, 0), (40, 0)] == [(0, .drain), (30, .stop)]),
    ("shutdown: a drain with requests still in flight stops at its deadline",
      drainRun 100 [(50, 3), (99, 3), (100, 3), (150, 3)] == [(0, .drain), (100, .stop)]),
    ("shutdown: nothing is done before a signal",
      Shutdown.step 100 .serving (.tick 5 0) == (.serving, [])) ]

def live : Async (List (String × Bool)) := do
  let never ← IO.Promise.new
  let caught ← IO.Promise.new
  let waiter ← async (awaitStopSignal (await never.result!) (caught := caught.resolve ()))
  let some () ← LanesTests.Live.within 10000 (await caught.result!) | do
    never.resolve ()
    return [("signal: the waiter listens", false)]
  discard <| IO.Process.output { cmd := "kill", args := #["-TERM", toString (← IO.Process.getPID)] }
  let returned ← LanesTests.Live.within 10000 (await waiter)
  never.resolve ()
  return [
    ("signal: awaitStopSignal sent SIGTERM returns none and the process lives on",
      returned == some none) ]

end LanesTests.Signal
