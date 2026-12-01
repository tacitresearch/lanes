/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lanes.Lib.Otlp.Batch

/-!
The exporter's queue (`Lanes/Lib/Otlp/Batch.lean`): random runs that check its invariants after
every step and reach each limit, and cases at each limit and one past it.
-/

namespace Tests.OtlpBatch

open Lanes Lanes.Otlp.Batch

def wide : Limits :=
  { maxBatch := 100, maxQueue := 5, maxQueueBytes := 40, interval_ms := 100, timeout_ms := 500,
    maxRetries := 2, backoff_ms := 10 }

def small : Limits :=
  { maxBatch := 3, maxQueue := 5, maxQueueBytes := 40, interval_ms := 100, timeout_ms := 500,
    maxRetries := 2, backoff_ms := 10 }

def bounded (l : Limits) (s : State Nat) : Bool :=
  s.queue.length ≤ l.maxQueue && s.bytes == (s.queue.map (·.2)).sum && s.bytes ≤ l.maxQueueBytes
    && Export.size s.inflight ≤ l.maxBatch

def counted (s : State Nat) : Bool :=
  s.added == s.queue.length + Export.size s.inflight + s.exported + s.dropped

/-- What a run reached, so that a check of the invariants is not vacuous (rule 5.3). -/
structure Seen where
  fullByCount : Bool := false
  fullByBytes : Bool := false
  batchAtMax : Bool := false
  retried : Bool := false
  triesRunOut : Bool := false
  refused : Bool := false
  byTime : Bool := false
  timedOut : Bool := false
  exported : Bool := false

/-- A random input; an answer names the export in flight, or a stale one. -/
def input (g : StdGen) (now : Nat) (current : Nat) : Input Nat × StdGen × Nat :=
  let (k, g) := randNat g 0 11
  let (stale, g) := randNat g 0 9
  let number := if stale == 0 then current + 1 else current
  match k with
  | 0 | 1 | 2 | 3 =>
    let (b, g) := randNat g 0 15
    (.add k b now, g, now)
  | 4 | 5 => let (d, g) := randNat g 0 60; (.tick (now + d), g, now + d)
  | 6 => let (d, g) := randNat g 400 700; (.tick (now + d), g, now + d)
  | 7 | 8 => (.answered number .ok now, g, now)
  | 9 | 10 => (.answered number .retry now, g, now)
  | _ => (.answered number .refused now, g, now)

def run (l : Limits) (seed steps : Nat) : Bool × Seen := Id.run do
  let mut s : State Nat := {}
  let mut g := mkStdGen seed
  let mut now := 0
  let mut ok := true
  let mut seen : Seen := {}
  for _ in [0:steps] do
    let current := (s.inflight.map (·.number)).getD 0
    let (i, g', now') := input g now current
    g := g'
    now := now'
    let before := s
    let (s', sent) := step l s i
    s := s'
    ok := ok && bounded l s && counted s && sent.all (·.2.length ≤ l.maxBatch)
    match i with
    | .add _ b _ =>
      if s.dropped > before.dropped then
        if before.queue.length = l.maxQueue then seen := { seen with fullByCount := true }
        else if before.bytes + b > l.maxQueueBytes then seen := { seen with fullByBytes := true }
    | .tick _ =>
      if sent.isSome && before.inflight.isNone then seen := { seen with byTime := true }
      if sent.isSome && before.inflight.isSome then seen := { seen with retried := true }
      if before.inflight.any (·.retryAt_ms.isNone) && s.inflight.all (·.retryAt_ms.isSome) then
        seen := { seen with timedOut := true }
    | .answered _ .retry _ =>
      if s.inflight.isNone && before.inflight.isSome then seen := { seen with triesRunOut := true }
    | .answered _ .refused _ =>
      if s.dropped > before.dropped then seen := { seen with refused := true }
    | .answered _ .ok _ =>
      if s.exported > before.exported then seen := { seen with exported := true }
    if sent.any (·.2.length = l.maxBatch) then seen := { seen with batchAtMax := true }
  return (ok, seen)

def adds (l : Limits) (n bytes : Nat) (now : Nat := 0) (s : State Nat := {}) :
    State Nat × List (Nat × List Nat) :=
  (List.range n).foldl (fun (s, sent) k =>
    let (s, out) := step l s (.add k bytes now)
    (s, sent ++ out.toList)) (s, [])

def tests : List (String × Bool) :=
  let runs := (List.range 20).map fun seed => run small seed 400
  let seen := runs.map (·.2)
  [ ("otlp batch: random runs keep the queue within its limits, every batch within maxBatch, and every item counted",
      runs.all (·.1)),
    ("otlp batch: the random runs reach a full queue by count and by bytes, a batch of maxBatch, a retry, a timeout, tries run out, a refusal, an export and a send by time",
      seen.any (·.fullByCount) && seen.any (·.fullByBytes) && seen.any (·.batchAtMax)
        && seen.any (·.retried) && seen.any (·.timedOut) && seen.any (·.triesRunOut)
        && seen.any (·.refused) && seen.any (·.exported) && seen.any (·.byTime)),
    ("otlp batch: maxBatch items are sent at once, one fewer waits for the interval from the last send",
      (adds small 3 1).2 == [(0, [0, 1, 2])] && (adds small 2 1).2 == []
        && (step small (adds small 2 1).1 (.tick 99)).2.isNone
        && (step small (adds small 2 1).1 (.tick 100)).2 == some (0, [0, 1])),
    ("otlp batch: ok counts the export as exported, and sends the next batch at once",
      let (s, _) := adds small 6 1
      let (s', out) := step small s (.answered 0 .ok 5)
      s'.exported == 3 && out == some (1, [3, 4, 5])),
    ("otlp batch: at maxQueue an item is dropped and counted, never waited for",
      let (s, _) := adds wide 5 1
      let (s', out) := step wide s (.add 9 1 0)
      s.dropped == 0 && s'.dropped == 1 && s'.queue.length == 5 && out.isNone),
    ("otlp batch: at maxQueueBytes an item is dropped, and one that fits exactly is taken",
      let l := wide
      let (s, _) := adds l 1 30
      (step l s (.add 1 10 0)).1.dropped == 0 && (step l s (.add 1 11 0)).1.dropped == 1),
    ("otlp batch: a retry waits backoff_ms times its tries from the answer, not from the first send",
      let (s, _) := adds small 3 1 (now := 1000)
      let (s, _) := step small s (.answered 0 .retry 5000)
      (step small s (.tick 5009)).2.isNone && (step small s (.tick 5010)).2 == some (0, [0, 1, 2])),
    ("otlp batch: an export is tried maxRetries times after its first, then dropped, and ok on the last try exports it",
      let (s, _) := adds small 3 1
      let (s, _) := step small s (.answered 0 .retry 0)
      let (s, r1) := step small s (.tick 10)
      let (s, _) := step small s (.answered 0 .retry 10)
      let (s, r2) := step small s (.tick 30)
      let (last, _) := step small s (.answered 0 .ok 30)
      let (s, _) := step small s (.answered 0 .retry 30)
      r1 == some (0, [0, 1, 2]) && r2 == some (0, [0, 1, 2]) && s.inflight.isNone && s.dropped == 3
        && last.exported == 3),
    ("otlp batch: an export with no answer by timeout_ms is tried again, not stuck",
      let (s, _) := adds small 3 1
      let (s1, _) := step small s (.tick 499)
      let (s2, _) := step small s (.tick 500)
      s1.inflight.any (·.retryAt_ms.isNone) && s2.inflight.any (·.retryAt_ms == some 510)),
    ("otlp batch: an answer to another export, or while one waits to be tried again, changes nothing",
      let (s, _) := adds small 3 1
      let (s', _) := step small s (.answered 7 .ok 0)
      let (w, _) := step small s (.answered 0 .retry 0)
      let (w', _) := step small w (.answered 0 .ok 1)
      s'.exported == 0 && s'.inflight.isSome && w'.exported == 0 && w'.inflight.any (·.retryAt_ms.isSome)),
    ("otlp batch: a refused export is dropped at once, and a full queue behind it is sent",
      let (s, _) := adds small 5 1
      let (s, _) := step small s (.add 9 1 0)
      let (s', out) := step small s (.answered 0 .refused 0)
      s'.dropped == 3 && s'.exported == 0 && out == some (1, [3, 4, 9])) ]

end Tests.OtlpBatch
