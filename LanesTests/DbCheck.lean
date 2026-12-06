/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lanes
import Lanes.Check
import Lanes.Db.DbMCheck

/-! # Tests of `DbM.checkModel` and `DbM.dst` -/

namespace LanesTests.DbCheck

open Lanes Lanes.Db

lanes_data structure CounterRow where
  name : String
  value : Int64
  deriving DecidableEq, Repr, Hashable
  table counters key name

lanes_data schema CounterDb where
  counters : String => CounterRow := counters

deriving instance Hashable for CounterDb

inductive Req where
  | inc
  deriving DecidableEq, Repr, Hashable

structure Resp where
  value : Int64
  applied : Bool
  deriving DecidableEq, Repr, Hashable

def counterHandler (limit : Nat) : Req → TxnM CounterDb Resp
  | .inc => do
    let cur := (← CounterDb.countersRef.get "main").getD { name := "main", value := 0 }
    if cur.value.toInt.toNat < limit then
      let next := { cur with value := Int64.ofNat (cur.value.toInt.toNat + 1) }
      discard <| CounterDb.countersRef.upsert next
      return ⟨next.value, true⟩
    else
      return ⟨cur.value, false⟩

def buggyCounterHandler : Req → TxnM CounterDb Resp
  | .inc => do
    let cur := (← CounterDb.countersRef.get "main").getD { name := "main", value := 0 }
    let next := { cur with value := Int64.ofNat (cur.value.toInt.toNat + 1) }
    discard <| CounterDb.countersRef.upsert next
    return ⟨next.value, true⟩

def counterProps (limit : Nat) : List (Check.Property (DbM.CheckWorld CounterDb String Req Resp)) :=
  [ .always "counter stays within limit" fun w =>
      w.dbs.all fun db => db.counters.rows.all fun c => 0 ≤ c.value.toInt && c.value.toInt ≤ limit,
    .sometimes "counter reaches limit" fun w =>
      w.dbs.any fun db => db.counters.rows.any fun c => c.value.toInt == limit,
    .sometimes "increment is refused" fun w =>
      w.clients.answered.any fun (_, r) => match r with | .ok ans => !ans.applied | _ => false ]

def tests (_ : Unit) : List (String × Bool) :=
  let start : CounterDb := CounterDb.empty
  let reqs : List (Nat × Req) := [(1, .inc), (2, .inc)]
  let exactOk := DbM.checkModel (counterHandler 1) start reqs (counterProps 1)
  let exactBug := DbM.checkModel buggyCounterHandler start reqs (counterProps 1)
  let dstOk := DbM.dst (counterHandler 1) start reqs (counterProps 1) (opts := { runs := 40, maxSteps := 30 })
  let dstBug := DbM.dst buggyCounterHandler start reqs (counterProps 1) (opts := { runs := 40, maxSteps := 30 })
  [ ("DbM.checkModel: bounded counter passes exhaustively with all witnesses", exactOk.ok),
    ("DbM.checkModel: catches counter exceeding limit", exactBug.failure.isSome),
    ("DbM.dst: bounded counter passes and reaches witnesses", dstOk.ok),
    ("DbM.dst: catches buggy counter", dstBug.failure.isSome) ]

end LanesTests.DbCheck
