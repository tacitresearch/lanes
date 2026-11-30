/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Lib.Net.IO.Deadline

/-! # Hint: that something may have changed, for one waiter that otherwise wakes after its time -/

@[expose] public section

namespace Lanes

open Std.Async

/-- One waiter at a time: a second `wait` while one is blocked takes its place. -/
structure Hint where
  hinted : IO.Ref Bool
  waiter : IO.Ref (Option (IO.Promise Unit))

namespace Hint

def new : BaseIO Hint := return ⟨← IO.mkRef false, ← IO.mkRef none⟩

def give (h : Hint) : BaseIO Unit := do
  h.hinted.set true
  if let some p ← h.waiter.modifyGet fun w => (w, none) then p.resolve ()

def resolved (p : IO.Promise Unit) : Async (Option Unit) := do
  if ← p.isResolved then return p.result?.get
  Async.ofAsyncTask (p.result?.map (sync := true) .ok)

/-- Until a hint has come since the last wait, or `timeout_ms` has passed: whether one came. -/
def wait (h : Hint) (timeout_ms : Nat) : Async Bool := do
  if ← h.hinted.modifyGet fun x => (x, false) then return true
  let p ← IO.Promise.new
  h.waiter.set (some p)
  -- Read after the waiter is set, so a hint between the two is not lost.
  if ← h.hinted.get then p.resolve ()
  let came ← Lanes.Async.within timeout_ms (resolved p)
  h.waiter.set none
  -- A hint that comes after the time is dropped: whoever waited reads what changed next.
  h.hinted.set false
  return came.isSome

end Hint

end Lanes
