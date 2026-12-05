/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lanes
import Lanes.Check
import Lanes.Db.Check

/-! # Tests of `Db.checkModel`, `Db.fuzzModel`, `Worker.checkModel`, and `Worker.fuzzModel` -/

namespace LanesTests.DbCheck

open Lanes Lanes.Db Lanes.Db.Jobs

lanes_data structure CounterRow where
  name : String
  value : Int64
  deriving DecidableEq, Repr, Hashable
  table counters key name

inductive Req where
  | inc
  deriving DecidableEq, Repr, Hashable

structure Resp where
  value : Int64
  applied : Bool
  deriving DecidableEq, Repr, Hashable

def counterHandler (limit : Nat) : Handler Req Resp where
  txn
    | .inc => do
      let cur := (← counters.key.get "main").getD { name := "main", value := 0 }
      if cur.value.toInt.toNat < limit then
        let next := { cur with value := Int64.ofNat (cur.value.toInt.toNat + 1) }
        let _ ← counters.upsert next
        return ⟨next.value, true⟩
      else
        return ⟨cur.value, false⟩

def buggyCounterHandler : Handler Req Resp where
  txn
    | .inc => do
      let cur := (← counters.key.get "main").getD { name := "main", value := 0 }
      let next := { cur with value := Int64.ofNat (cur.value.toInt.toNat + 1) }
      let _ ← counters.upsert next
      return ⟨next.value, true⟩

def counterProps (limit : Nat) : List (Check.Property (Db.CheckWorld Req Resp)) :=
  [ .always "counter stays within limit" fun w =>
      w.dbs.all fun db => (counters.rowsOf db).all fun c => 0 ≤ c.value.toInt && c.value.toInt ≤ limit,
    .sometimes "counter reaches limit" fun w =>
      w.dbs.any fun db => (counters.rowsOf db).any fun c => c.value.toInt == limit,
    .sometimes "increment is refused" fun w =>
      w.clients.answered.any fun (_, r) => !r.applied ]

/-! ## Tiny worker + idempotent RPC service check -/

def workQueue : Jobs.Queue String := { name := "work_jobs", payload := .text }

inductive AppReq where
  | enqueue (key : String)
  deriving DecidableEq, Repr, Hashable

def appHandler : Handler AppReq Bool where
  ids := 1
  txnAt c
    | .enqueue key => do
      match ← workQueue.enqueue (c.id 0) key "work" 0 0 with
      | .added _ => return true
      | .already _ => return false

def workerCfg : Worker.Config Bool where
  jobs := { batch_max := 1, attempts_max := 2, lease_ms := 100, backoff_ms := 10 }
  attempt_ms := 50
  classify := fun ok => if ok then .ok else .retry "no"

abbrev InnerSvc : Rpc.Server Nat String Bool Unit :=
  { init := 0
    receive := fun n _ => n + 1
    answer := fun n _ _ => some n }

abbrev SvcState := Idempotent.State Jobs.Run String Bool Nat

def svcServer : Rpc.Server SvcState (Idempotent.Keyed Jobs.Run String) Bool Unit :=
  Idempotent.server InnerSvc (fun _ => false)

def svcSamples (d : Worker.CheckState AppReq Bool String SvcState) :
    List (Worker.AppIn AppReq Bool String Bool) :=
  d.1.1.attempts.flatMap fun (id, lease) =>
    [.inl (.ran id lease (.answer true)), .inl (.ran id lease .unknown)]

def tests (_ : Unit) : List (String × Bool) :=
  let start := Db.empty [counters.table]
  let reqs : List (Nat × Req) := [(1, .inc), (2, .inc)]
  let exactOk := Db.checkModel (counterHandler 1) start reqs (counterProps 1)
  let exactBug := Db.checkModel buggyCounterHandler start reqs (counterProps 1)
  let fuzzOk := Db.fuzzModel (counterHandler 1) start reqs (counterProps 1) (runs := 40) (maxSteps := 30)
  let fuzzBug := Db.fuzzModel buggyCounterHandler start reqs (counterProps 1) (runs := 40) (maxSteps := 30)
  let combined := Jobs.beside appHandler (workQueue.handler workerCfg.jobs)
  let wStart := Db.empty [workQueue.table]
  let wProps : List (Check.Property (Worker.CheckWorld AppReq Bool String Bool SvcState)) :=
    [ .always "at most one recorded effect per job" fun w =>
        w.service.server.inner ≤ 1,
      .sometimes "worker executes job" fun w =>
        w.service.server.inner == 1 ]
  let wExact := Worker.checkModel workerCfg combined wStart svcServer [0] [.enqueue "k1"] svcSamples wProps
  let wFuzz := Worker.fuzzModel workerCfg combined wStart svcServer [0] [.enqueue "k1"] svcSamples wProps
    (runs := 40) (maxSteps := 60)
  [ ("Db.checkModel: bounded counter passes exhaustively with all witnesses", exactOk.ok),
    ("Db.checkModel: catches counter exceeding limit", exactBug.failure.isSome),
    ("Db.fuzzModel: bounded counter passes and reaches witnesses", fuzzOk.ok),
    ("Db.fuzzModel: catches buggy counter", fuzzBug.failure.isSome),
    ("Worker.checkModel: idempotent worker passes exhaustively with witness", wExact.ok),
    ("Worker.fuzzModel: idempotent worker passes and reaches witness", wFuzz.ok) ]

end LanesTests.DbCheck
