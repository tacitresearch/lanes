/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lanes

/-! Unit, codec, config, and typed-DB tests for `Instant` and `Duration`. -/

namespace LanesTests.Time

open Lanes Lanes.Db

lanes_data structure EventRow where
  eventId : Int64
  occurredAt : Instant
  ttl : Duration
  deriving DecidableEq, Repr
  table events key eventId
    index byTime on occurredAt

lanes_data schema EventDb where
  events

private def jsonRoundTrip {α : Type} [ToJson α] [FromJson α] [BEq α] (x : α) : Bool :=
  match fromJson? (toJson x) with
  | .ok y => y == x
  | .error _ => false

private def scalarRoundTrip {α : Type} [Scalar α] [BEq α] (x : α) : Bool :=
  Scalar.ofValue (Scalar.toValue x) == some x

def tests : List (String × Bool) :=
  [ ("time: Duration constructors and conversions",
      Duration.zero.ms == 0
        && (Duration.ofMs 42).ms == 42
        && (Duration.ofNatMs 1500).ms == 1500
        && (Duration.ofSeconds 3).ms == 3000
        && (Duration.ofMinutes 2).ms == 120000
        && (Duration.ofHours 1).ms == 3600000
        && (Duration.ofDays 1).ms == 86400000
        && (Duration.ofMs 2999).toSeconds == 2
        && (Duration.ofMs (-1500)).toSeconds == -1
        && (Duration.ofMs (-50)).toNatMs == 0
        && (Duration.ofMs 2500).toNatMs == 2500
        && (Duration.ofMs 2500).toNatSeconds == 2
        && toString (Duration.ofMs 500) == "500ms"),

    ("time: Instant constructors, conversions, and Moment.instant",
      let m : Moment := { now_ms := 1700000001234, seed := 9 }
      Instant.zero.ms == 0
        && (Instant.ofMs 1000).toSeconds == 1
        && (Instant.ofSeconds 5).ms == 5000
        && (Instant.ofMs (-500)).toNatMs == 0
        && (Instant.ofMs 5500).toNatSeconds == 5
        && m.instant == Instant.ofMs 1700000001234
        && m.instant.toNatMs == 1700000001234),

    ("time: Duration.parse? accepts unit-tagged durations and rejects bare or overflowing values",
      Duration.parse? "0ms" == some Duration.zero
        && Duration.parse? "500ms" == some (Duration.ofMs 500)
        && Duration.parse? " -250ms " == some (Duration.ofMs (-250))
        && Duration.parse? "30s" == some (Duration.ofSeconds 30)
        && Duration.parse? "5m" == some (Duration.ofMinutes 5)
        && Duration.parse? "2h" == some (Duration.ofHours 2)
        && Duration.parse? "1d" == some (Duration.ofDays 1)
        && Duration.parse? "30" == none
        && Duration.parse? "10w" == none
        && Duration.parse? "" == none
        && Duration.parse? "999999999999999999999s" == none
        && Duration.parse? "-999999999999999999999ms" == none),

    ("time: exact Instant and Duration arithmetic",
      let t := Instant.ofSeconds 100
      let d1 := Duration.ofSeconds 25
      let d2 := Duration.ofSeconds 10
      t + d1 == Instant.ofSeconds 125
        && t - d1 == Instant.ofSeconds 75
        && (t + d1) - t == d1
        && d1 + d2 == Duration.ofSeconds 35
        && d1 - d2 == Duration.ofSeconds 15
        && -d2 == Duration.ofSeconds (-10)
        && (3 : Nat) * d2 == Duration.ofSeconds 30
        && d2 * (3 : Nat) == Duration.ofSeconds 30),

    ("time: checked arithmetic succeeds in bounds and returns none on overflow/underflow",
      let maxT : Instant := ⟨Int64.maxValue⟩
      let minT : Instant := ⟨Int64.minValue⟩
      let maxD : Duration := ⟨Int64.maxValue⟩
      let minD : Duration := ⟨Int64.minValue⟩
      let oneMs := Duration.ofMs 1
      let negOneMs := Duration.ofMs (-1)
      (Instant.ofMs 10).checkedAdd (Duration.ofMs 5) == some (Instant.ofMs 15)
        && maxT.checkedAdd oneMs == none
        && minT.checkedSub oneMs == none
        && minT.checkedAdd negOneMs == none
        && maxT.checkedDiff minT == none
        && (Instant.ofMs 50).checkedDiff (Instant.ofMs 20) == some (Duration.ofMs 30)
        && maxD.checkedAdd oneMs == none
        && minD.checkedSub oneMs == none
        && minD.checkedNeg == none
        && (Duration.ofMs 5).checkedNeg == some (Duration.ofMs (-5))
        && maxD.checkedScale 2 == none
        && (Duration.ofMs 7).checkedScale 6 == some (Duration.ofMs 42)),

    ("time: saturating arithmetic clamps at Int64 bounds without wrapping",
      let maxT : Instant := ⟨Int64.maxValue⟩
      let minT : Instant := ⟨Int64.minValue⟩
      let maxD : Duration := ⟨Int64.maxValue⟩
      let minD : Duration := ⟨Int64.minValue⟩
      let oneMs := Duration.ofMs 1
      maxT.saturatingAdd oneMs == maxT
        && maxT ≤ maxT.saturatingAdd oneMs
        && minT.saturatingSub oneMs == minT
        && minT.saturatingSub oneMs ≤ minT
        && maxT.saturatingDiff minT == maxD
        && minT.saturatingDiff maxT == minD
        && maxD.saturatingAdd oneMs == maxD
        && minD.saturatingSub oneMs == minD
        && minD.saturatingNeg == maxD
        && maxD.saturatingScale 3 == maxD),

    ("time: JSON and Scalar round-trip across negative, zero, and extreme values",
      let samples : List Int64 := [Int64.minValue, -1000, -1, 0, 1, 1700000000000, Int64.maxValue]
      samples.all (fun ms =>
        let t : Instant := ⟨ms⟩
        let d : Duration := ⟨ms⟩
        jsonRoundTrip t && jsonRoundTrip d
          && scalarRoundTrip t && scalarRoundTrip d
          && Int64Scalar.toInt64 t == ms
          && Int64Scalar.toInt64 d == ms)),

    ("time: ordering and Hashable on Instant and Duration",
      let a := Instant.ofMs (-10)
      let b := Instant.zero
      let c := Instant.ofMs 10
      let d1 := Duration.ofMs (-5)
      let d2 := Duration.ofMs 5
      decide (a < b) && decide (b < c) && decide (a ≤ c)
        && compare a b == .lt && compare b b == .eq && compare c b == .gt
        && decide (d1 < d2) && compare d1 d2 == .lt
        && hash a == hash (Instant.ofMs (-10))
        && hash d2 == hash (Duration.ofMs 5)),

    ("time: Environment.get reads Duration with defaults and rejects invalid values",
      let reader := Environment.get (α := Duration) "APP_TTL" (Duration.ofSeconds 30) "TTL"
      let rDefault := Environment.read reader []
      let rOverride := Environment.read reader [("APP_TTL", "5m")]
      let rBadUnit := Environment.read reader [("APP_TTL", "30")]
      let rOverflow := Environment.read reader [("APP_TTL", "999999999999999999999s")]
      rDefault.toOption == some (Duration.ofSeconds 30)
        && rOverride.toOption == some (Duration.ofMinutes 5)
        && rBadUnit.toOption == none
        && rOverflow.toOption == none),

    ("time: DB table with Instant/Duration columns, DbM.now, WhereClause, and OrderBy",
      let m : Moment := { now_ms := 5000, seed := 1 }
      let txn : TxnM EventDb String (Instant × List EventRow × List EventRow) := do
        let now ← DbM.now
        EventDb.eventsRef.upsert_ { eventId := 1, occurredAt := Instant.ofMs (-100), ttl := Duration.ofSeconds 10 }
        EventDb.eventsRef.upsert_ { eventId := 2, occurredAt := now, ttl := Duration.ofSeconds 30 }
        EventDb.eventsRef.upsert_ { eventId := 3, occurredAt := now + Duration.ofSeconds 5, ttl := Duration.ofSeconds 5 }
        let asc ← EventDb.eventsRef.scanWhere (events.col.occurredAt.cmpGe Instant.zero) events.col.occurredAt.asc
        let byTtlDesc ← EventDb.eventsRef.scanWhere (events.col.ttl.lt 60000) events.col.ttl.desc
        return (now, asc, byTtlDesc)
      match txn.run m (fun _ => 0) 0 EventDb.empty with
      | .ok ((now, asc, byTtlDesc), _, _) =>
        now == Instant.ofMs 5000
          && asc.map (·.eventId) == [2, 3]
          && byTtlDesc.map (·.eventId) == [2, 1, 3]
      | .error _ => false)
  ]

end LanesTests.Time
