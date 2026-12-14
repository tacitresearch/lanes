/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Lib.Net.IO.Deadline
public import Lanes.Lib.Net.IO.Resolve

/-! # Hint: that something may have changed, for waiters that otherwise wake after their time -/

@[expose] public section

namespace Lanes

open Std.Async

private structure HintState where
  hinted : Bool := false
  nextId : Nat := 0
  waiters : List (Nat × IO.Promise Unit) := []

/-- Notification primitive waking waiting tasks when `give` is called, or after a timeout.
Supports concurrent waiters without clobbering and never loses a hint across `wait` boundaries. -/
structure Hint where
  private state : IO.Ref HintState

namespace Hint

@[no_expose] def new : BaseIO Hint := return ⟨← IO.mkRef {}⟩

@[no_expose] def give (h : Hint) : BaseIO Unit := do
  let wake ← h.state.modifyGet fun s =>
    if s.waiters.isEmpty then
      ([], { s with hinted := true })
    else
      (s.waiters, { s with hinted := false, waiters := [] })
  for (_, p) in wake do
    p.resolve ()

/-- Until a hint has come since the last wait, or `timeout_ms` has passed: whether one came. -/
@[no_expose] def wait (h : Hint) (timeout_ms : Nat) : Async Bool := do
  let p ← IO.Promise.new
  let registered ← h.state.modifyGet fun s =>
    if s.hinted then
      (none, { s with hinted := false })
    else
      let id := s.nextId
      (some id, { s with nextId := id + 1, waiters := (id, p) :: s.waiters })
  let some id := registered | return true
  let removed ← IO.mkRef false
  let came ← try
      Lanes.Async.within timeout_ms (Net.resolved p)
    finally
      let stillThere ← h.state.modifyGet fun s =>
        let had := s.waiters.any (·.1 == id)
        (had, { s with waiters := s.waiters.filter (·.1 != id) })
      removed.set stillThere
  -- If `id` was already popped by `give` before `finally`, a hint arrived for us even if the timer raced.
  let stillThere ← removed.get
  return came.isSome || !stillThere

/-- Whether at least one task is currently waiting on `h`. -/
@[no_expose] def hasWaiter (h : Hint) : BaseIO Bool := do
  return !(← h.state.get).waiters.isEmpty

end Hint

end Lanes
