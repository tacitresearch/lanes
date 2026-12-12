/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LanesTests.HttpPieces

/-!
What the deadline heaps cost as they grow. A core pushes a deadline for every request it admits and
keeps it until it is due, so its heap holds about a request rate times `requestTimeout_ms` of
entries, and looks for due entries at every tick. A push or a pop that copies the heap, because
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
  let leasesSmall ← fastest fun _ => leases small
  let leasesLarge ← fastest fun _ => leases large
  IO.eprintln s!"heaps: {large} live leases take {ms leasesLarge} to push, tick over and drain; {small} take {ms leasesSmall}"
  return [("heaps: a timer queue's pushes and ticks cost time linear in its entries, not copies of it",
      atMost timersLarge ((16 * · + margin_ns) <$> timersSmall)),
    ("heaps: the live lease heap's pushes and ticks cost time linear in its entries, not copies of it",
      atMost leasesLarge ((16 * · + margin_ns) <$> leasesSmall))]

end LanesTests.HeapScale
