/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LanesTests.Oracle.Basic

/-!
`Lanes.RateLimit` against `golang.org/x/time/rate`. A case is a limiter and a sequence of
requests; the answers are compared request by request. Rates are powers of two between 1/8 and
8 a second and times are multiples of 125 ms, so that Go's float64 token count, and the delays
it computes from it, are exact.
-/

namespace LanesTests.Oracle.RateLimit

open Lanes Lanes.RateLimit

def config (num den burst : Nat) : Config := { burst, count := num, period_ms := den * 1000 }

def step (c : Config) : Bucket × List Json → String × Nat × Nat → Bucket × List Json
  | (b, out), ("allow", t, n) =>
    let (ok, b) := allow c b t n
    (b, out ++ [.bool ok])
  | (b, out), (_, t, n) =>
    match reserve c b t n with
    | some (d, b) => (b, out ++ [Json.num (d * 1000000 : Nat)])
    | none => (b, out ++ [.null])

def request (line : String) : Option (String × Nat × Nat) :=
  match line.splitOn " " with
  | [kind, t, n] => do return (kind, ← t.toNat?, ← n.toNat?)
  | _ => none

def run (s : String) : Option Json := do
  match s.splitOn "\n" with
  | first :: lines =>
    match first.splitOn " " with
    | [r, burst] =>
      match r.splitOn "/" with
      | [num, den] =>
        let c := config (← num.toNat?) (← den.toNat?) (← burst.toNat?)
        let reqs ← lines.mapM request
        return .arr (reqs.foldl (step c) (full c, [])).2.toArray
      | _ => none
    | _ => none
  | [] => none

def answer (c : Case) : Answer :=
  match c.op, String.fromUTF8? c.input with
  | "run", some s => run s
  | _, _ => none

def runText (rate : String) (burst : Nat) (reqs : List (String × Nat × Nat)) : String :=
  "\n".intercalate (s!"{rate} {burst}" :: reqs.map fun (k, t, n) => s!"{k} {t} {n}")

/-- Two keys at most, one token a second, a burst of one, a sweep at most every 2 s. -/
def tableConfig : Table.Config := { bucket := config 1 1 1, keys_max := 2, sweep_ms := 2000 }

/-- Requests `(key, t_ms)` of one token in turn: the answers. -/
def tableRun (reqs : List (String × Nat)) : List Bool :=
  (reqs.foldl (init := ((({} : Table String)), ([] : List Bool))) fun (tab, out) (k, t) =>
    let (ok, tab) := Table.allow tableConfig tab k t 1
    (tab, out ++ [ok])).2

def tableTests : List (String × Bool) :=
  [ ("rate table: each key has its own bucket",
      tableRun [("a", 0), ("a", 0), ("b", 0), ("b", 500), ("a", 1000)]
        == [true, false, true, false, true]),
    ("rate table: full, a new key is refused while no bucket is full again",
      tableRun [("a", 0), ("b", 0), ("c", 500), ("c", 2000)] == [true, true, false, true]),
    ("rate table: at most one sweep every sweep_ms",
      tableRun [("a", 0), ("b", 1500), ("c", 2000), ("d", 3000), ("e", 4000)]
        == [true, true, true, false, true]),
    ("rate table: a dropped bucket is no more generous than the one it replaced",
      tableRun [("a", 0), ("b", 0), ("c", 2000), ("a", 2000), ("a", 2000)]
        == [true, true, true, true, false]),
    ("rate table: startup sweep runs before sweep_ms and 0-evict sweep recovers once buckets refill",
      let cfg : Table.Config := { bucket := config 1 1 1, keys_max := 2, sweep_ms := 60000 }
      let run (reqs : List (String × Nat)) : List Bool :=
        (reqs.foldl (init := (({} : Table String), ([] : List Bool))) fun (tab, out) (k, t) =>
          let (ok, tab) := Table.allow cfg tab k t 1
          (tab, out ++ [ok])).2
      -- Startup: a & b fill at t=1000, well before sweep_ms=60000; c at t=500 evicts 0, then c at t=1000 succeeds.
      run [("a", 0), ("b", 0), ("c", 500), ("d", 999), ("e", 1000)]
        == [true, true, false, false, true]) ]

def hasStepBack (s : String) : Bool :=
  match s.splitOn "\n" with
  | _ :: lines =>
    match lines.mapM request with
    | some reqs =>
      (reqs.foldl (init := (0, false)) fun (last, back) (_, t, _) =>
        (max last t, back || t < last)).2
    | none => false
  | [] => false

def tests : List (String × Bool) :=
  [ ("rate: a burst of 2 at 1 a second, then one a second",
      run (runText "1/1" 2 [("allow", 0, 1), ("allow", 0, 1), ("allow", 0, 1), ("allow", 500, 1),
        ("allow", 1000, 1), ("allow", 1000, 1)])
        == some (.arr #[.bool true, .bool true, .bool false, .bool false, .bool true, .bool false])),
    ("rate: a reservation into debt tells how long to wait",
      run (runText "2/1" 1 [("reserve", 0, 1), ("reserve", 0, 1), ("reserve", 0, 2), ("allow", 0, 1)])
        == some (.arr #[Json.num (0 : Nat), Json.num (500000000 : Nat), .null, .bool false])),
    ("rate: period_ms == 0 fails closed instead of bypassing",
      let zero : Config := { burst := 2, count := 1, period_ms := 0 }
      let b := full zero
      !(allow zero b 0 1).1 && (reserve zero b 0 1).isNone
        && !(allow zero b 1000 1).1 && (reserve zero b 1000 0).isNone),
    ("rate: clock step-back does not mint free tokens on later calls",
      let c := config 1 1 1
      let (ok1, b1) := allow c (full c) 1000 1
      let (ok2, b2) := allow c b1 0 1
      let (ok3, _) := allow c b2 1000 1
      let r1 := reserve c (full c) 1000 1
      let r2 := r1.bind fun (_, b) => reserve c b 0 0
      let r3 := r2.bind fun (_, b) => reserve c b 1000 1
      ok1 && !ok2 && !ok3 && b2.last_ms == 1000
        && (r3.map (·.1)) == some 1000) ]
    ++ tableTests

def rates : List String := ["1/8", "1/4", "1/2", "1/1", "2/1", "4/1", "8/1"]

def case : Gen Case := do
  let rate ← Gen.pick rates
  let burst ← Gen.below 6
  let count ← Gen.below 13
  let start ← Gen.below 40
  let (_, reqs) ← (List.range count).foldlM (init := (start, ([] : List (String × Nat × Nat))))
    fun (t, reqs) _ => do
      let t ← match ← Gen.below 10 with
        | 0 => pure (t - min t (← Gen.below 9))
        | 1 | 2 => pure t
        | _ => pure (t + (← Gen.below 17))
      let kind ← if ← Gen.chance 30 then pure "reserve" else pure "allow"
      let n ← Gen.below (burst + 2)
      return (t, reqs ++ [(kind, t * 125, n)])
  return text (runText rate burst reqs) "run"

def package : Package where
  name := "rate"
  edges := [text (runText "1/1" 2 [("allow", 0, 1), ("allow", 0, 1), ("allow", 0, 1), ("allow", 500, 1),
      ("allow", 1000, 1)]) "run",
    text (runText "2/1" 1 [("reserve", 0, 1), ("reserve", 0, 1), ("reserve", 0, 2), ("allow", 0, 1)]) "run",
    text (runText "1/8" 0 [("allow", 0, 0), ("allow", 0, 1), ("reserve", 0, 0)]) "run"]
  case := case
  answer := answer
  known := fun c _ =>
    match String.fromUTF8? c.input with
    | some s => if hasStepBack s then some "clock step-back keeps last_ms monotonic" else none
    | none => none

end LanesTests.Oracle.RateLimit
