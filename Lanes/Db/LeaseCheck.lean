/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Check.Service
public import Lanes.Db.Lease
public import Lanes.Outside.Idempotent

/-! The lease worker (`Lanes/Db/Lease.lean`) in the service model: several workers on one table, and what must hold of them. -/

@[expose] public section

namespace Lanes.Db.Lease

open Lanes.Db.Jobs Lanes.Check

/-- The outside as the attempts' calls leave it: each effect it may have had, under its run. -/
abbrev Held (W M D : Type) := Outside.Idempotent.State Run W M D

/-- A worker's task: the worker's number and its start. -/
abbrev Of (W : Type) := Nat × Start W

/-- A state of workers beside an application whose own tasks start from `F` and end with `R`. -/
abbrev World (F W S A R M D : Type) := Service.State (F ⊕ Of W) S A (R ⊕ Result W) (Held W M D)

/-- What the invariants read: the jobs of the table, the jobs as the attempts in flight claimed
them, and the effects the outside may have had. -/
structure View (W M : Type) where
  jobs : List (Job W)
  attempts : List (Job W)
  slots : List (Outside.Idempotent.Slot Run W M)

variable {F W S E A R M D OE : Type} [DbState S] [DecidableEq W]

def keyed (server : Model.Rpc.Server D (Outside.Idempotent.Keyed Run W) A OE) :
    Model.Rpc.Server D (Call W) A OE where
  init := server.init
  receive d call :=
    server.receive d ⟨call.id, call.deadline_ms, ⟨some call.request.run, call.request.work⟩⟩
  answer := server.answer
  event := server.event

def rounds (workers : Nat) (cfg : Jobs.Config) (inFlight : List (Of W)) : List (Of W) :=
  (List.range workers).flatMap fun worker =>
    ((next cfg (inFlight.filterMap fun x => if x.1 = worker then some x.2 else none)).map
      (worker, ·)).toList

section

variable (q : Queue S W)

def jobs (db : S) : List (Job W) := (q.ref.getMap db).rows.filterMap q.decodeJobRow

def wake (db : S) (now_ms : Nat) : List Nat :=
  ((((jobs q db).filter (·.status == .pending)).map (·.due_ms.toInt.toNat)).filter
    (now_ms < ·)).min?.toList

def due (db : S) (now_ms : Nat) : Bool :=
  (jobs q db).any fun j => j.status == .pending && j.due_ms.toInt ≤ now_ms

/-- Enough slots for the initial tasks and each worker's round and batch. -/
def taskLimit (todo workers : Nat) (cfg : Config A) : Nat :=
  todo + workers * (cfg.jobs.batch_max + 1)

/-- `workers` workers on one table beside the application's own tasks `front` and `outside`, the
clock moving to each time a pending job is next due. Unless `idleRounds`, a round starts only
while a job is due: one that finds none changes nothing. -/
def beside (front : F → Workflow S E (Call W) A R) (workers : Nat) (cfg : Config A)
    (onEnd : Ending W → TxnM S E Unit) (db : S)
    (outside : Model.Rpc.Server (Held W M D) (Outside.Idempotent.Keyed Run W) A OE)
    (answers : Held W M D → Nat → List A) (todo : List F := [])
    (events : Held W M D → List (OE × List F) := fun _ => []) (faults : Service.Faults := {})
    (idleRounds : Bool := false)
    (tasks_max : Nat := taskLimit todo.length workers cfg)
    (onAnswer : Job W → A → Jobs.Verdict → TxnM S E Unit := fun _ _ _ => pure ()) :
    Service.Setup (F ⊕ Of W) S E (Call W) A (R ⊕ Result W) (Held W M D) OE where
  task
    | .inl f => (front f).map .inl
    | .inr x =>
      (workflow q cfg onEnd x.2 onAnswer).map .inr
  follow
    | .inr x, .inr result => (follow result).map fun start => .inr (x.1, start)
    | .inr _, .inl _ | .inl _, _ => []
  keep
    | .inl _ => true
    | .inr _ => false
  db
  todo := todo.map .inl
  recur db now_ms inFlight :=
    if idleRounds || due q db now_ms then
      (rounds workers cfg.jobs (inFlight.filterMap Sum.getRight?)).map .inr
    else []
  tasks_max
  outside := keyed outside
  answers
  events d := (events d).map fun (e, fs) => (e, fs.map .inl)
  clock := wake q
  faults

/-- The greatest lease of a row in the runs `OneLease` is proved of: a round may raise a lease
by one for each id of its listing without passing `Int64.maxValue`. -/
def lease_max : Nat := 2 ^ 63 - 2 - Sql.Scan.limit_max

/-- No lease of the table is past `lease_max`. -/
def fits (db : S) : Bool := (q.ref.getMap db).rows.all fun r => decide (r.lease.toInt ≤ lease_max)

def World.view (w : World F W S A R M D) : View W M where
  jobs := jobs q w.db
  attempts := w.tasks.filterMap fun r => match r.start with
    | .inr (_, .attempt job) => some job
    | .inr (_, .round _) | .inl _ => none
  slots := w.outside.slots

end

/-- At most one attempt in flight holds the lease its job's pending row has. -/
def OneLease (v : View W M) : Bool :=
  v.jobs.all fun j =>
    (v.attempts.filter fun a => a.id == j.id && a.lease == j.lease && j.status == .pending).length ≤ 1

/-- No two attempts in flight are of one job under one lease. -/
def LeasesApart (v : View W M) : Bool :=
  v.attempts.all fun a => (v.attempts.filter fun b => b.id == a.id && b.lease == a.lease).length ≤ 1

/-- Every call the outside received is for a job of the table, with the job's work, under one of
its runs so far. -/
def ClaimedOnly (v : View W M) : Bool :=
  v.slots.all fun slot =>
    v.jobs.any fun j =>
      j.work == slot.request && slot.key.any fun run => run.job == j.id && run.number ≤ j.runs

/-- The outside had at most one effect for each run of a job: every effect is under a run's key,
and no two under one. -/
def OncePerRun (v : View W M) : Bool :=
  v.slots.all fun slot => slot.key.isSome && (v.slots.filter (·.key == slot.key)).length ≤ 1

/-- A job recorded done had the call of its run answered. -/
def DoneAnswered (v : View W M) : Bool :=
  v.jobs.all fun j =>
    j.status != .done || v.slots.any fun slot => slot.key == some j.run && slot.result.isSome

def invariants {St : Type} (view : St → View W M) : List (Check.Property St) :=
  [ .always "at most one attempt in flight holds the lease its job's row has" (OneLease <| view ·),
    .always "no two attempts in flight are of one job under one lease" (LeasesApart <| view ·),
    .always "every call the outside received is for a job of the table, under one of its runs"
      (ClaimedOnly <| view ·),
    .always "the outside had at most one effect for each run of a job" (OncePerRun <| view ·),
    .always "a job recorded done had the call of its run answered" (DoneAnswered <| view ·) ]

def pending (jobs : List (Job W)) (id : Int64) : Bool :=
  jobs.any fun j => j.id == id && j.status == .pending

/-- Job `id`, once pending, is in time done, failed or cancelled: under `Service.fairness` (a
round that may start does, a task that can step does, the clock moves to the next due time) and
finitely many faults (`Service.Faults`). -/
def finishes {St : Type} (jobs : St → List (Job W)) (id : Int64) : Check.LivenessProp St where
  name := s!"job {id.toInt}, once pending, is in time done, failed or cancelled"
  p s := pending (jobs s) id
  q s := !pending (jobs s) id

/-- The bounded workload supplied by the test. The application owns its worker's
queue, lease policy, finish effects and reply transaction. -/
structure Scenario (F D A OE : Type) where
  workers : Nat
  answers : D → Nat → List A
  todo : List F := []
  events : D → List (OE × List F) := fun _ => []
  faults : Service.Faults := {}
  idleRounds : Bool := false
  tasks_max : Option Nat := none

section Worker
variable (worker : App.Worker S E)
    (front : F → Workflow S E (Call worker.W) worker.A R) (db : S)
    (outside : Model.Rpc.Server (Held worker.W M D)
      (Outside.Idempotent.Keyed Run worker.W) worker.A OE)
    (scenario : Scenario F (Held worker.W M D) worker.A OE)

/-- Run the deployed worker beside front-end tasks. The default bound accounts
for every initial task and every worker's batch and round. -/
def besideWorker :
    Service.Setup (F ⊕ Of worker.W) S E (Call worker.W) worker.A (R ⊕ Result worker.W)
      (Held worker.W M D) OE :=
  beside worker.queue front scenario.workers worker.lease worker.onEnd db outside
    scenario.answers scenario.todo scenario.events scenario.faults scenario.idleRounds
    (scenario.tasks_max.getD (taskLimit scenario.todo.length scenario.workers worker.lease))
    worker.onAnswer

/-- The entire setup agrees, including scheduling, clock, retries, faults and delivery. -/
theorem besideWorker_eq :
    besideWorker worker front db outside scenario =
      beside worker.queue front scenario.workers worker.lease worker.onEnd db outside
        scenario.answers scenario.todo scenario.events scenario.faults scenario.idleRounds
        (scenario.tasks_max.getD (taskLimit scenario.todo.length scenario.workers worker.lease))
        worker.onAnswer := rfl

@[simp] theorem besideWorker_task (x : Of worker.W) :
    (besideWorker worker front db outside scenario).task (.inr x) =
      (worker.workflow x.2).map Sum.inr := rfl

@[simp] theorem besideWorker_front (x : F) :
    (besideWorker worker front db outside scenario).task (.inl x) =
      (front x).map Sum.inl := rfl
end Worker

end Lanes.Db.Lease
