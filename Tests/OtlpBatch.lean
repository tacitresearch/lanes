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

open Lanes Lanes.Batch

def small : Limits :=
  { maxBatch := 3, maxQueue := 5, maxQueueBytes := 40, interval_ms := 100, maxRetries := 2,
    backoff_ms := 10 }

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

def input (g : StdGen) (now : Nat) : Input Nat × StdGen × Nat :=
  let (k, g) := randNat g 0 9
  match k with
  | 0 | 1 | 2 | 3 =>
    let (b, g) := randNat g 0 15
    (.add k b, g, now)
  | 4 | 5 => let (d, g) := randNat g 0 60; (.tick (now + d), g, now + d)
  | 6 | 7 => (.answered .ok, g, now)
  | 8 => (.answered .retry, g, now)
  | _ => (.answered .refused, g, now)

/-- `steps` random inputs from `seed`: whether every state kept the invariants, and what the
run reached. -/
def run (l : Limits) (seed steps : Nat) : Bool × Seen := Id.run do
  let mut s : State Nat := {}
  let mut g := mkStdGen seed
  let mut now := 0
  let mut ok := true
  let mut seen : Seen := {}
  for _ in [0:steps] do
    let (i, g', now') := input g now
    g := g'
    now := now'
    let before := s
    let (s', sent) := step l s i
    s := s'
    ok := ok && bounded l s && counted s && sent.all (·.length ≤ l.maxBatch)
    match i with
    | .add _ b =>
      if s.dropped > before.dropped then
        if before.queue.length = l.maxQueue then seen := { seen with fullByCount := true }
        else if before.bytes + b > l.maxQueueBytes then seen := { seen with fullByBytes := true }
    | .tick _ =>
      if sent.isSome && before.inflight.isNone then seen := { seen with byTime := true }
      if sent.isSome && before.inflight.isSome then seen := { seen with retried := true }
    | .answered .retry =>
      if s.inflight.isNone && before.inflight.isSome then seen := { seen with triesRunOut := true }
    | .answered .refused =>
      if before.inflight.isSome then seen := { seen with refused := true }
    | .answered .ok => pure ()
    if sent.any (·.length = l.maxBatch) then seen := { seen with batchAtMax := true }
  return (ok, seen)

def adds (l : Limits) (n bytes : Nat) (s : State Nat := {}) : State Nat × List (List Nat) :=
  (List.range n).foldl (fun (s, sent) k =>
    let (s, out) := step l s (.add k bytes)
    (s, sent ++ out.toList)) (s, [])

def tests : List (String × Bool) :=
  let runs := (List.range 20).map fun seed => run small seed 400
  let seen := runs.map (·.2)
  [ ("otlp batch: random runs keep the queue within its limits, every batch within maxBatch, and every item counted",
      runs.all (·.1)),
    ("otlp batch: the random runs reach a full queue by count and by bytes, a batch of maxBatch, a retry, tries run out, a refusal and a send by time",
      seen.any (·.fullByCount) && seen.any (·.fullByBytes) && seen.any (·.batchAtMax)
        && seen.any (·.retried) && seen.any (·.triesRunOut) && seen.any (·.refused)
        && seen.any (·.byTime)),
    ("otlp batch: maxBatch items are sent at once, one fewer waits for the interval",
      (adds small 3 1).2 == [[0, 1, 2]] && (adds small 2 1).2 == []
        && (step small (adds small 2 1).1 (.tick 99)).2.isNone
        && (step small (adds small 2 1).1 (.tick 100)).2 == some [0, 1]),
    ("otlp batch: at maxQueue an item is dropped and counted, never waited for",
      let (s, _) := adds { small with maxBatch := 100 } 5 1
      let (s', out) := step { small with maxBatch := 100 } s (.add 9 1)
      s.dropped == 0 && s'.dropped == 1 && s'.queue.length == 5 && out.isNone),
    ("otlp batch: at maxQueueBytes an item is dropped, and one that fits exactly is taken",
      let l := { small with maxBatch := 100 }
      let (s, _) := adds l 1 30
      (step l s (.add 1 10)).1.dropped == 0 && (step l s (.add 1 11)).1.dropped == 1),
    ("otlp batch: an export is tried maxRetries times after its first, then dropped",
      let (s, _) := adds small 3 1
      let (s, _) := step small s (.answered .retry)
      let (s, r1) := step small s (.tick 10)
      let (s, _) := step small s (.answered .retry)
      let (s, r2) := step small s (.tick 30)
      let (s, _) := step small s (.answered .retry)
      r1 == some [0, 1, 2] && r2 == some [0, 1, 2] && s.inflight.isNone && s.dropped == 3),
    ("otlp batch: a refused export is dropped at once",
      let (s, _) := adds small 3 1
      let (s, _) := step small s (.answered .refused)
      s.inflight.isNone && s.dropped == 3 && s.exported == 0) ]

end Tests.OtlpBatch
