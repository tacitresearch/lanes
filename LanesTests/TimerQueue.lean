/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lanes

/-!
Pure tests for `Lanes.TimerQueue` (binary min-heap ordering, duplicates, due draining, scrambled
batch) and canonical `Lanes.Ip.Addr` byte/`Std.Net.IPAddr`/`SocketAddress` round-trips.
-/

namespace LanesTests.TimerQueue

open Lanes

private def drainAll {α : Type} (q : TimerQueue α) : List (TimerQueue.Entry α) :=
  let rec go : Nat → TimerQueue α → List (TimerQueue.Entry α) → List (TimerQueue.Entry α)
    | 0, _, acc => acc.reverse
    | fuel + 1, q, acc =>
      match q.pop? with
      | none => acc.reverse
      | some (e, q') => go fuel q' (e :: acc)
  go (q.size + 1) q []

private def isSorted : List Nat → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => a ≤ b && isSorted (b :: rest)

def timerQueueTests : List (String × Bool) :=
  let empty : TimerQueue Nat := TimerQueue.empty
  let q1 := empty.push 30 1 |>.push 10 2 |>.push 20 3 |>.push 10 4 |>.push 5 5
  let (due1, rem1) := q1.popDue 15
  let (due2, rem2) := rem1.popDue 100
  -- 200-entry deterministic LCG scramble
  let scrambled : List (Nat × Nat) :=
    (List.range 200).map fun i => ((i * 73 + 19) % 53, i)
  let qBig := scrambled.foldl (fun q (d, v) => q.push d v) (TimerQueue.empty : TimerQueue Nat)
  let popped := drainAll qBig
  let (halfDue, halfRem) := qBig.popDue 25
  let timers : Http.Cores.SocketTimers := {}
  let timers := timers.update 1 (some (1, some 9)) |>.update 2 (some (2, some 9))
  let later := timers.update 1 (some (1, some 15))
  let reused := later.update 2 none |>.update 2 (some (3, none))
  [ ("socket deadlines: tied, rescheduled, closed and reused sockets",
      (timers.due 8).isEmpty && timers.due 9 == [(1,1), (2,2)]
        && later.due 9 == [(2,2)] && reused.due 15 == [(1,1)]
        && reused.ordered.size == 1 && reused.active.size == 2),
    ("timer queue: empty queue has size 0, peek? none, pop? none, popDue empty",
      empty.isEmpty && empty.size == 0 && empty.peek?.isNone && empty.nextDue?.isNone
        && empty.pop?.isNone && (empty.popDue 100).1.isEmpty),
    ("timer queue: popDue drains entries <= now in non-decreasing order and preserves remainder",
      q1.nextDue? == some 5
        && due1.map (·.due) == [5, 10, 10]
        && rem1.size == 2 && rem1.nextDue? == some 20
        && due2.map (·.due) == [20, 30]
        && rem2.isEmpty),
    ("timer queue: 200 scrambled entries drain in non-decreasing order with full multiset preserved",
      qBig.size == 200
        && popped.length == 200
        && isSorted (popped.map (·.due))
        && (popped.map (·.value)).mergeSort (· ≤ ·) == List.range 200),
    ("timer queue: popDue partitions 200 scrambled entries cleanly at threshold",
      halfDue.all (·.due ≤ 25)
        && (drainAll halfRem).all (25 < ·.due)
        && isSorted (halfDue.map (·.due))
        && halfDue.length + halfRem.size == 200) ]

def ipConversionTests : List (String × Bool) :=
  let v4Samples := ["0.0.0.0", "127.0.0.1", "10.20.30.40", "192.168.1.255", "255.255.255.255"]
  let v6Samples := ["::", "::1", "2001:db8::1", "fe80::1", "ffff:ffff:ffff:ffff:ffff:ffff:ffff:ffff"]
  let v4Ok := v4Samples.all fun s =>
    match Ip.parse s with
    | some a =>
      let b := a.toBytes
      b.size == 4
        && Ip.Addr.ofBytes? b == some a
        && Ip.Addr.ofStd a.toStd == a
        && (match a.toSocketAddress 8080 with | .v4 sa => sa.port == 8080 | .v6 _ => false)
    | none => false
  let v6Ok := v6Samples.all fun s =>
    match Ip.parse s with
    | some a =>
      let b := a.toBytes
      b.size == 16
        && Ip.Addr.ofBytes? b == some a
        && Ip.Addr.ofStd a.toStd == a
        && (match a.toSocketAddress 443 with | .v6 sa => sa.port == 443 | .v4 _ => false)
    | none => false
  let badBytesOk :=
    (Ip.Addr.ofBytes? ByteArray.empty).isNone
      && (Ip.Addr.ofBytes? ⟨#[1, 2, 3]⟩).isNone
      && (Ip.Addr.ofBytes? ⟨#[1, 2, 3, 4, 5]⟩).isNone
  [ ("ip addr: canonical v4 toBytes/ofBytes?/toStd/ofStd/toSocketAddress round-trips", v4Ok),
    ("ip addr: canonical v6 toBytes/ofBytes?/toStd/ofStd/toSocketAddress round-trips", v6Ok),
    ("ip addr: ofBytes? rejects byte lengths other than 4 and 16", badBytesOk) ]

def tests : List (String × Bool) :=
  timerQueueTests ++ ipConversionTests

end LanesTests.TimerQueue
