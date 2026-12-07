/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lanes
import Lanes.Check

/-! # A handler under the store's faults, searched and simulated (`Check.Service.transactions`) -/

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

def counterHandler (limit : Nat) : Req → TxnM CounterDb String Resp
  | .inc => do
    let cur := (← CounterDb.countersRef.get "main").getD { name := "main", value := 0 }
    if cur.value.toInt.toNat < limit then
      let next := { cur with value := Int64.ofNat (cur.value.toInt.toNat + 1) }
      discard <| CounterDb.countersRef.upsert next
      return ⟨next.value, true⟩
    else
      return ⟨cur.value, false⟩

def buggyCounterHandler : Req → TxnM CounterDb String Resp
  | .inc => do
    let cur := (← CounterDb.countersRef.get "main").getD { name := "main", value := 0 }
    let next := { cur with value := Int64.ofNat (cur.value.toInt.toNat + 1) }
    discard <| CounterDb.countersRef.upsert next
    return ⟨next.value, true⟩

abbrev St := Check.Service.State Req CounterDb Unit (Outcome String Resp) Unit

instance : BEq St := instBEqOfDecidableEq

def counterProps (limit : Nat) : List (Check.Property St) :=
  [ .always "counter stays within limit" fun s =>
      s.db.counters.rows.all fun c => 0 ≤ c.value.toInt && c.value.toInt ≤ limit,
    .sometimes "counter reaches limit" fun s => s.db.counters.rows.any fun c => c.value.toInt == limit,
    .sometimes "increment is refused" fun s =>
      s.results.any fun (_, r) => match r with | .ok ans => !ans.applied | _ => false,
    .sometimes "a call not answered commits late" fun s =>
      s.faults.storeUnknowns == 0 && s.lost.isEmpty && s.results.any (·.2 matches .unknown _)
        && s.db.counters.rows.any fun c => c.value.toInt == limit ]

def app (handler : Req → TxnM CounterDb String Resp) : Check.Service.App Req CounterDb String Unit Unit (Outcome String Resp) Unit Empty :=
  Check.Service.transactions handler CounterDb.empty [.inc, .inc] { storeFails := 1, storeUnknowns := 1 }

def tests (_ : Unit) : List (String × Bool) :=
  let search handler := Check.search (Check.Service.model (app handler)) (counterProps 1)
  let dst handler := Check.dstWithRole (Check.Service.model (app handler)) (counterProps 1)
    Check.Service.Label.role { runs := 40, maxSteps := 30 }
  [ ("service model of a handler: bounded counter passes exhaustively with all witnesses",
      (search (counterHandler 1)).ok),
    ("service model of a handler: catches counter exceeding limit",
      (search buggyCounterHandler).failure.isSome),
    ("service model of a handler, simulated: bounded counter passes", (dst (counterHandler 1)).failure.isNone),
    ("service model of a handler, simulated: catches buggy counter", (dst buggyCounterHandler).failure.isSome) ]

end LanesTests.DbCheck
