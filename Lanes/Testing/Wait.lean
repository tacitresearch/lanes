/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Std.Async

/-!
A live test's wait until something holds, asked again and again up to a patience.
-/

public section

namespace Lanes.Testing

open Std.Async

/-- Whether `ready` holds within `patience_ms`, asked every `every_ms`: a test waits for what it
means to wait for, and a slow machine only makes it wait longer. Use it instead of `IO.sleep` before
a check. -/
def waitFor (patience_ms : Nat) (ready : Async Bool) (every_ms : Nat := 10) : Async Bool := do
  let stop_ms := (← IO.monoMsNow) + patience_ms
  while (← IO.monoMsNow) < stop_ms do
    if ← ready then return true
    Std.Async.sleep (.ofNat every_ms)
  ready

end Lanes.Testing
