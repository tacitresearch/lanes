/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LanesTests.HttpPieces

/-!
What the deadline heaps cost as they grow. A core pushes a deadline for every request it admits and
prunes the disarmed ones once they outnumber the armed ones, so its heap holds within a constant of
what is in flight, and looks for due entries at every tick. A push or a pop that copies the heap, because
the code still holds the array it changes, takes time linear in the heap and the core's work
quadratic in it. No functional test notices: it only shows as time. So these measure time, with a
wide margin: eight times the entries is about eight times the time in place, sixty-four copied.
-/

namespace LanesTests.HeapScale

open Lanes LanesTests.HttpPieces

/-- Push `n` deadlines, look for due ones `n` times while none is (as ticks do), then drain them. -/
@[noinline] def timers (n : Nat) : Bool := Id.run do
  let mut q : TimerQueue Nat := .empty
  for i in [0:n] do
    q := q.push (i + 1) i
  let mut seen := 0
  for _ in [0:n] do
    let (due, rest) := q.popDue 0
    q := rest
    seen := seen + due.length
  let (due, rest) := q.popDue n
  return seen == 0 && due.length == n && rest.isEmpty

/-- How a core's deadline heap grows: `n` requests, each armed with a deadline far off and disarmed
when the one `inflight` after it is armed, as `Core.perform` does. Returns whether the heap never
held more than `2 * (inflight + 1) + TimerQueue.pruneSlack` entries, and every armed deadline
stays in it. -/
@[noinline] def armed (n inflight : Nat) : Bool := Id.run do
  let bound := 2 * (inflight + 1) + TimerQueue.pruneSlack
  let mut q : TimerQueue Nat := .empty
  let mut at_ : Std.HashMap Nat Nat := {}
  let mut within := true
  for i in [0:n] do
    let due := n + i
    at_ := at_.insert i due
    q := Http.Cores.Core.pushArmed at_ q due i
    within := within && q.size ≤ bound
    if inflight ≤ i then at_ := at_.erase (i - inflight)
  let (due, _) := q.popDue (3 * n)
  let live := due.filter fun e => at_[e.value]? == some e.due
  return within && live.length == at_.size

/-- The live shell's lease heap: push `n` leases, look for due ones `n` times while none is, then
drain them. -/
@[noinline] def leases (n : Nat) : Bool := Id.run do
  let mut h : Array (Nat × Nat) := #[]
  for i in [0:n] do
    h := Http.Live.Shell.heapPush h (i + 1, i)
  let mut seen := 0
  for _ in [0:n] do
    let (due, rest) := Http.Live.Shell.popDueLeases h 0
    h := rest
    seen := seen + due.size
  let (due, rest) := Http.Live.Shell.popDueLeases h (n + 1)
  return seen == 0 && due.size == n && rest.isEmpty

def tests : IO (List (String × Bool)) := do
  let small := 8192
  let large := 8 * small
  let timersSmall ← fastest fun _ => timers small
  let timersLarge ← fastest fun _ => timers large
  IO.eprintln s!"heaps: {large} timers take {ms timersLarge} to push, tick over and drain; {small} take {ms timersSmall}"
  let armedSmall ← fastest fun _ => armed small 16
  let armedLarge ← fastest fun _ => armed large 16
  IO.eprintln s!"heaps: {large} deadlines armed and disarmed 16 in flight take {ms armedLarge}; {small} take {ms armedSmall}"
  let armedBounded := armed large 16 && armed large 0 && armed small 1000
  let leasesSmall ← fastest fun _ => leases small
  let leasesLarge ← fastest fun _ => leases large
  IO.eprintln s!"heaps: {large} live leases take {ms leasesLarge} to push, tick over and drain; {small} take {ms leasesSmall}"
  return [("heaps: a timer queue's pushes and ticks cost time linear in its entries, not copies of it",
      atMost timersLarge ((16 * · + margin_ns) <$> timersSmall)),
    ("heaps: a core's deadline heap holds within a constant of its armed deadlines, not every one since",
      armedBounded),
    ("heaps: arming and disarming deadlines costs time linear in requests, not copies of the heap",
      atMost armedLarge ((16 * · + margin_ns) <$> armedSmall)),
    ("heaps: the live lease heap's pushes and ticks cost time linear in its entries, not copies of it",
      atMost leasesLarge ((16 * · + margin_ns) <$> leasesSmall))]

end LanesTests.HeapScale
