/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Std.Async
public import Lanes.Lib.Net.Deadline

/-!
Deadlines for clients that wait on the network.

- `Async.within` races work against a sleep.
- `Deadline.watch` is the watcher of a connection that has one request in flight at a time: one
  timer for each `timeout_ms` the connection is in use, where `within` takes a timer and a race
  for each request. When it sleeps and when it closes are `Deadline.Watch.wake`'s
  (`Lanes/Lib/Net/Deadline.lean`).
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

namespace Lanes.Deadline

open Std.Async

/-- Sleep towards the deadlines `watch` holds until it says to leave, and run `close` when one
passes or no timer can be had. Each sleep is a task of its own, so a watcher that sleeps again
keeps nothing of its earlier sleeps. -/
partial def watch (watch : IO.Ref Watch) (close : BaseIO Unit) : BaseIO Unit := do
  let now ← IO.monoMsNow
  match ← watch.modifyGet fun w => let (w, wake) := w.wake now; (wake, w) with
  | .leave => pure ()
  | .close => close
  | .sleep ms =>
    BaseIO.chainTask (← (Std.Async.sleep (.ofNat ms)).toBaseIO) fun
      | .ok () => Deadline.watch watch close
      | .error _ => close

end Lanes.Deadline
