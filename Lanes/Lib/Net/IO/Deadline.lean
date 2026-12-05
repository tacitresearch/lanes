/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Std.Async
public import Lanes.Lib.Net.Deadline

/-!
Cancellable `Std.Internal.UV.Timer`-backed deadlines for network clients and pools.

- `Async.within` races work against a cancellable libuv timer stopped in `finally`.
- `Deadline.Slot` is a reusable, cancellable per-connection/per-operation deadline driven by the
  proved `Deadline.Watch` state machine: finishing, cancelling, or re-arming with an earlier
  deadline stops any active timer immediately so no timers leak.
- `Deadline.watch` drives a bare `IO.Ref Watch` for callers without a `Slot`.
-/

public section

namespace Lanes.Deadline

open Std.Async

/-- Clamp a millisecond duration into `UInt64` without wrapping. -/
def clampMs (ms : Nat) : UInt64 :=
  if ms < UInt64.size then ms.toUInt64 else (UInt64.size - 1).toUInt64

private def stopTimer (t : Std.Internal.UV.Timer) : BaseIO Unit :=
  discard t.stop.toBaseIO

private structure SlotState where
  watch : Watch := .idle false
  gen : Nat := 0
  timer : Option (Nat × Std.Internal.UV.Timer) := none

/-- A cancellable deadline slot backed by `Deadline.Watch` and a single `Std.Internal.UV.Timer`. -/
structure Slot where
  private state : IO.Ref SlotState

namespace Slot

def new : BaseIO Slot := return ⟨← IO.mkRef {}⟩

private partial def runWatcher (ref : IO.Ref SlotState) (gen : Nat)
    (onTimeout : BaseIO Unit) : BaseIO Unit := do
  let now ← IO.monoMsNow
  let wake ← ref.modifyGet fun slot =>
    if slot.gen != gen then (Wake.leave, slot)
    else
      let (w', action) := slot.watch.wake now
      let timer := match action with
        | .leave | .close => none
        | .sleep _ => slot.timer
      (action, { slot with watch := w', timer })
  match wake with
  | .leave => pure ()
  | .close => onTimeout
  | .sleep ms =>
    let wakeAt := now + ms
    match ← (do
        let t ← Std.Internal.UV.Timer.mk (clampMs ms) false
        let p ← t.next
        return (t, p.result?)).toBaseIO with
    | .error _ => onTimeout
    | .ok (t, tick) =>
      let keep ← ref.modifyGet fun slot =>
        if slot.gen != gen then (0, slot)
        else
          let earlier : Bool := match slot.watch with
            | .busy due_ms _ => decide (due_ms < wakeAt)
            | .idle _ | .late => false
          if earlier then (1, { slot with timer := none })
          else (2, { slot with timer := some (wakeAt, t) })
      if keep == 0 then
        stopTimer t
      else if keep == 1 then
        stopTimer t
        runWatcher ref gen onTimeout
      else
        BaseIO.chainTask tick fun
          | some () => runWatcher ref gen onTimeout
          | none => pure ()

/-- Arm `s` for `timeout_ms`, calling `onTimeout` if it expires before `finish` or `cancel`.
Returns `false` if the slot has already expired (`.late`). -/
def arm (s : Slot) (timeout_ms : Nat) (onTimeout : BaseIO Unit) : BaseIO Bool := do
  let now ← IO.monoMsNow
  let due := now + timeout_ms
  let (late, spawnGen, oldTimer) ← s.state.modifyGet fun slot =>
    match slot.watch with
    | .late => ((true, none, none), slot)
    | .idle watched | .busy _ watched =>
      if !watched then
        let g := slot.gen + 1
        let (w', _) := slot.watch.start now timeout_ms
        ((false, some g, slot.timer.map (·.2)), { watch := w', gen := g, timer := none })
      else
        match slot.timer with
        | some (wakeAt, oldT) =>
          if due < wakeAt then
            let g := slot.gen + 1
            let (w', _) := slot.watch.start now timeout_ms
            ((false, some g, some oldT), { watch := w', gen := g, timer := none })
          else
            let (w', _) := slot.watch.start now timeout_ms
            ((false, none, none), { slot with watch := w' })
        | none =>
          let (w', _) := slot.watch.start now timeout_ms
          ((false, none, none), { slot with watch := w' })
  if let some oldT := oldTimer then stopTimer oldT
  if let some g := spawnGen then runWatcher s.state g onTimeout
  return !late

/-- End the current operation, stopping any active timer immediately; returns whether the deadline
had already expired. -/
def finish (s : Slot) : BaseIO Bool := do
  let (late, oldTimer) ← s.state.modifyGet fun slot =>
    let (w', late) := slot.watch.finish
    let nextWatch := match w' with
      | .idle _ => Watch.idle false
      | .busy d w => Watch.busy d w
      | .late => Watch.late
    ((late, slot.timer.map (·.2)), { watch := nextWatch, gen := slot.gen + 1, timer := none })
  if let some oldT := oldTimer then stopTimer oldT
  return late

/-- Stop any active timer and reset `s` to idle. -/
def cancel (s : Slot) : BaseIO Unit := do
  let oldTimer ← s.state.modifyGet fun slot =>
    (slot.timer.map (·.2), { watch := .idle false, gen := slot.gen + 1, timer := none })
  if let some oldT := oldTimer then stopTimer oldT

end Slot

/-- Sleep towards the deadlines `watch` holds until it says to leave, and run `close` when one
passes or no timer can be had. -/
partial def watch (watch : IO.Ref Watch) (close : BaseIO Unit) : BaseIO Unit := do
  let now ← IO.monoMsNow
  match ← watch.modifyGet fun w => let (w, wake) := w.wake now; (wake, w) with
  | .leave => pure ()
  | .close => close
  | .sleep ms =>
    match ← (do
        let t ← Std.Internal.UV.Timer.mk (clampMs ms) false
        let p ← t.next
        return p.result?).toBaseIO with
    | .error _ => close
    | .ok tick =>
      BaseIO.chainTask tick fun
        | some () => Deadline.watch watch close
        | none => pure ()

end Lanes.Deadline

namespace Lanes.Async

open Std.Async

/-- What `work` gives, or `none` when `timeout_ms` passes first. The underlying libuv timer is
stopped immediately in `finally` when `work` finishes first so no timer leaks. Whoever calls this
still closes what `work` holds if `timeout_ms` wins, ending the losing task. -/
def within {α : Type} (timeout_ms : Nat) (work : Async α) : Async (Option α) := do
  let timer ← Std.Internal.UV.Timer.mk (Deadline.clampMs timeout_ms) false
  let tick := (← timer.next).result?
  let timeout : Async (Option α) := do
    match ← Async.ofAsyncTask (tick.map (sync := true) .ok) with
    | some () | none => return none
  try
    Async.race (some <$> work) timeout
  finally
    discard timer.stop.toBaseIO

end Lanes.Async
