/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Std.Async

/-!
A deadline on work in `Async`, for every client that waits on the network: the work raced
against a sleep.
-/

public section

namespace Lanes.Async

open Std.Async

/-- What `work` gives, or `none` when `timeout_ms` passes first. `Async.race` leaves the loser
running: work given up on goes on until what it waits for fails. So whoever calls this closes
what the work holds, its socket or its connection, whoever wins, and that ends the work. -/
def within {α : Type} (timeout_ms : Nat) (work : Async α) : Async (Option α) :=
  Async.race (some <$> work) ((fun _ => none) <$> Std.Async.sleep (.ofNat timeout_ms))

end Lanes.Async
