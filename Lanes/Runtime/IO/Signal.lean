/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Std.Async

/-!
SIGTERM and SIGINT, through `Std.Async`'s signal waiters: what a supervisor (systemd,
Kubernetes, a shell's Ctrl-C) sends a process it wants to stop. Caught, they start a stop that
loses nothing taken; once the first has come, the waiters are let go, so a second ends the
process at once, as the first would have without them. SIGKILL and a loss of power cannot be
caught.
-/

@[expose] public section

namespace Lanes

open Std.Async

/-- Wait for SIGTERM or SIGINT, or for `ended` to finish first: `none` at a signal, else what
`ended` gave. `caught` runs once the signals are caught, before anything else is waited for. -/
def awaitStopSignal {α : Type} (ended : Async α) (caught : IO Unit := pure ()) :
    Async (Option α) := do
  let wanted := if System.Platform.isWindows then [Signal.sigint] else [Signal.sigterm, .sigint]
  let signals ← wanted.mapM fun s => Signal.Waiter.mk s false
  let woken : IO.Promise (Except IO.Error (Option α)) ← IO.Promise.new
  for signal in signals do
    discard <| BaseIO.mapTask (t := ← signal.wait) fun
      | .ok _ => woken.resolve (.ok none)
      | .error _ => pure ()
  discard <| async do
    match ← observing ended with
    | .ok a => woken.resolve (.ok (some a))
    | .error e => woken.resolve (.error e)
  caught
  let got ← await woken.result?
  for signal in signals do signal.stop
  match got with
  | some (.ok got) => return got
  | some (.error e) => throw e
  | none => throw (IO.userError "lanes: the wait for a signal was dropped")

/-- Run `x` to completion, blocking the calling thread until it finishes. -/
def block {α : Type} (x : Async α) : IO α := do
  match ← IO.wait (← x.toBaseIO) with
  | .ok a => return a
  | .error e => throw e

end Lanes
