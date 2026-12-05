/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Std.Async
public import Lanes.Lib.Time.IO.Clock
public import Lanes.Outside.Clock

/-!
Monotonic wall clock IO (`Clock.Wall`): remembers the last reading so NTP step-backs never move
the clock backwards (`Clock.outside` in `Lanes/Outside/Clock.lean`).
-/

@[expose] public section

namespace Lanes.Clock

/-- Remembers the last time given: the wall clock may be set back, and this clock may not go
back. -/
structure Wall where
  private mk ::
  private last : IO.Ref Nat

@[no_expose] def Wall.start (floor_ms : Nat := 0) : BaseIO Wall :=
  return { last := ← IO.mkRef floor_ms }

/-- Milliseconds since the Unix epoch, and never less than was given before. -/
@[no_expose] def Wall.now (clock : Wall) : IO Nat := do
  let wall ← Clock.wallMs
  clock.last.modifyGet fun last => (max last wall, max last wall)

end Lanes.Clock
