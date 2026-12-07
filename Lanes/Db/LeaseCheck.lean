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
abbrev Held (W M D : Type) := Idempotent.State Run W M D

/-- A worker's task: the worker's number and its start. -/
abbrev Of (W : Type) := Nat × Start W

abbrev World (W S A M D : Type) := Service.State (Of W) S A (Result W) (Held W M D)

/-- What the invariants read: the jobs of the table, the jobs as the attempts in flight claimed
them, and the effects the outside may have had. -/
structure View (W M : Type) where
  jobs : List (Job W)
  attempts : List (Job W)
  slots : List (Idempotent.Slot Run W M)

variable {W S E A M D OE : Type} [DecidableEq W]

/-- A service behind idempotency keys as attempts call it: each call under its run. -/
def keyed (server : Model.Rpc.Server D (Idempotent.Keyed Run W) A OE) :
    Model.Rpc.Server D (Call W) A OE where
  init := server.init
  receive d call :=
    server.receive d ⟨call.id, call.deadline_ms, ⟨some call.request.run, call.request.work⟩⟩
  answer := server.answer
  event := server.event

/-- The rounds the workers may start now, given the starts of the tasks in flight. -/
def rounds (workers : Nat) (cfg : Jobs.Config) (inFlight : List (Of W)) : List (Of W) :=
  (List.range workers).flatMap fun worker =>
    ((next cfg (inFlight.filterMap fun x => if x.1 = worker then some x.2 else none)).map
      (worker, ·)).toList

section

variable (q : Queue W) (ref : TableRef S Int64 JobRow)

def jobs (db : S) : List (Job W) := (ref.getMap db).rows.filterMap q.decodeJobRow

/-- The earliest time after `now_ms` at which a pending job is due. -/
def wake (db : S) (now_ms : Nat) : List Nat :=
  ((((jobs q ref db).filter (·.status == .pending)).map (·.due_ms.toInt.toNat)).filter
    (now_ms < ·)).min?.toList

def due (db : S) (now_ms : Nat) : Bool :=
  (jobs q ref db).any fun j => j.status == .pending && j.due_ms.toInt ≤ now_ms

/-- `workers` workers on one table beside `outside`, the clock moving to each time a pending job
is next due. Unless `idleRounds`, a round starts only while a job is due: one that finds none
changes nothing. -/
def app (workers : Nat) (cfg : Config A) (onFinish : Job W → Jobs.Verdict → TxnME S E Unit) (db : S)
    (outside : Model.Rpc.Server (Held W M D) (Idempotent.Keyed Run W) A OE)
    (answers : Held W M D → Nat → List A) (faults : Service.Faults := {})
    (idleRounds : Bool := false)
    (hdueGet : ∀ r, (ref.codec.of.toRow r).getD 3 .null = .int r.due_ms := by intro r; rfl)
    (hdueSet : ∀ r d, (ref.codec.of.toRow r).set 3 (.int d) =
      ref.codec.of.toRow { r with due_ms := d } := by intro r d; rfl)
    (hdueValid : 3 < ref.table.columns.length := by decide)
    (hstGet : ∀ r, (ref.codec.of.toRow r).getD 4 .null = .int r.status := by intro r; rfl)
    (hstSet : ∀ r s, (ref.codec.of.toRow r).set 4 (.int s) =
      ref.codec.of.toRow { r with status := s } := by intro r s; rfl)
    (hstValid : 4 < ref.table.columns.length := by decide) :
    Service.App (Of W) S E (Call W) A (Result W) (Held W M D) OE where
  task x := program q ref cfg onFinish x.2 hdueGet hdueSet hdueValid hstGet hstSet hstValid
  follow x result := (follow result).map (x.1, ·)
  keep _ := false
  db
  recur db now_ms inFlight :=
    if idleRounds || due q ref db now_ms then rounds workers cfg.jobs inFlight else []
  tasks_max := workers * (cfg.jobs.batch_max + 1)
  outside := keyed outside
  answers
  clock := wake q ref
  faults

def World.view (w : World W S A M D) : View W M where
  jobs := jobs q ref w.db
  attempts := w.tasks.filterMap fun r => match r.start.2 with
    | .attempt job => some job
    | .round _ => none
  slots := w.outside.slots

end

/-- At most one attempt in flight holds the lease its job's pending row has. -/
def OneLease (v : View W M) : Bool :=
  v.jobs.all fun j =>
    (v.attempts.filter fun a => a.id == j.id && a.lease == j.lease && j.status == .pending).length ≤ 1

/-- Every call the outside received is for a job of the table that has been claimed, with the
job's work, under one of its runs so far. -/
def ClaimedOnly (v : View W M) : Bool :=
  v.slots.all fun slot =>
    v.jobs.any fun j =>
      0 < j.lease && j.work == slot.request
        && slot.key.any fun run => run.job == j.id && 0 ≤ run.number && run.number ≤ j.runs

/-- The outside had at most one effect for each run of a job: for the runs that succeeded and the
one in progress. -/
def OncePerRun (v : View W M) : Bool :=
  v.jobs.all fun j =>
    (v.slots.filter fun slot => slot.key.any (·.job == j.id)).length ≤ j.runs.toInt.toNat + 1

/-- A job recorded done had the call of its run answered. -/
def DoneAnswered (v : View W M) : Bool :=
  v.jobs.all fun j =>
    j.status != .done || v.slots.any fun slot => slot.key == some j.run && slot.result.isSome

def invariants {St : Type} (view : St → View W M) : List (Check.Property St) :=
  [ .always "at most one attempt in flight holds the lease its job's row has" (OneLease <| view ·),
    .always "every call the outside received is for a claimed job, under one of its runs"
      (ClaimedOnly <| view ·),
    .always "the outside had at most one effect for each run of a job" (OncePerRun <| view ·),
    .always "a job recorded done had the call of its run answered" (DoneAnswered <| view ·) ]

def pending (jobs : List (Job W)) (id : Int64) : Bool :=
  jobs.any fun j => j.id == id && j.status == .pending

/-- Job `id`, once pending, is in time done, failed or cancelled: under `Service.fairness` (a
round that may start does, a task that can step does, the clock moves to the next due time) and
finitely many faults (`Service.Faults`). -/
def finishes {St : Type} (jobs : St → List (Job W)) (id : Int64) : Check.LeadsTo St where
  name := s!"job {id.toInt}, once pending, is in time done, failed or cancelled"
  p s := pending (jobs s) id
  q s := !pending (jobs s) id

end Lanes.Db.Lease
