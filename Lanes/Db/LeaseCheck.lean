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
abbrev Held (W A D : Type) := Idempotent.State Run W A D

/-- A worker's task: the worker's number and its start. -/
abbrev Of (W : Type) := Nat × Start W

abbrev World (W S A D : Type) := Service.State (Of W) S A (Result W) (Held W A D)

variable {W S E A D OE : Type} [DecidableEq W] [DecidableEq A]

/-- `inner` behind idempotency keys, each attempt's call under its run. -/
def keyed (inner : Model.Rpc.Server D W A OE) (refusal : A → Bool) :
    Model.Rpc.Server (Held W A D) (Call W) A OE :=
  let server := Idempotent.server (K := Run) inner refusal
  { init := server.init
    receive d call :=
      server.receive d ⟨call.id, call.deadline_ms, ⟨some call.request.run, call.request.work⟩⟩
    answer := server.answer
    event := server.event }

section

variable (q : Queue W) (ref : TableRef S Int64 JobRow)

def jobs (db : S) : List (Job W) := (ref.getMap db).rows.filterMap q.decodeJobRow

def attempts (w : World W S A D) : List (Job W) :=
  w.tasks.filterMap fun r => match r.start.2 with
    | .attempt job => some job
    | .round _ => none

/-- The earliest time after `now_ms` at which a pending job is due. -/
def wake (db : S) (now_ms : Nat) : List Nat :=
  ((((jobs q ref db).filter (·.status == .pending)).map (·.due_ms.toInt.toNat)).filter
    (now_ms < ·)).min?.toList

/-- `workers` workers on one table beside `inner` behind keys, the clock moving to each time a
pending job is next due. -/
def app (workers : Nat) (cfg : Config A) (onFinish : Job W → Jobs.Verdict → TxnME S E Unit) (db : S)
    (inner : Model.Rpc.Server D W A OE) (refusal : A → Bool)
    (answers : Held W A D → Nat → List A) (faults : Service.Faults := {})
    (hdueGet : ∀ r, (ref.codec.of.toRow r).getD 3 .null = .int r.due_ms := by intro r; rfl)
    (hdueSet : ∀ r d, (ref.codec.of.toRow r).set 3 (.int d) =
      ref.codec.of.toRow { r with due_ms := d } := by intro r d; rfl)
    (hdueValid : 3 < ref.table.columns.length := by decide)
    (hstGet : ∀ r, (ref.codec.of.toRow r).getD 4 .null = .int r.status := by intro r; rfl)
    (hstSet : ∀ r s, (ref.codec.of.toRow r).set 4 (.int s) =
      ref.codec.of.toRow { r with status := s } := by intro r s; rfl)
    (hstValid : 4 < ref.table.columns.length := by decide) :
    Service.App (Of W) S E (Call W) A (Result W) (Held W A D) OE where
  task x := program q ref cfg onFinish hdueGet hdueSet hdueValid hstGet hstSet hstValid x.2
  follow x result := (follow result).map (x.1, ·)
  keep _ := false
  db
  recur inFlight := (List.range workers).flatMap fun worker =>
    ((next cfg.jobs (inFlight.filterMap fun x => if x.1 = worker then some x.2 else none)).map
      (worker, ·)).toList
  tasks_max := workers * (cfg.jobs.batch_max + 1)
  outside := keyed inner refusal
  answers
  clock := wake q ref
  faults

/-- At most one attempt in flight holds the lease its job's pending row has. -/
def OneLease (w : World W S A D) : Bool :=
  (jobs q ref w.db).all fun j =>
    ((attempts w).filter fun a => a.id == j.id && a.lease == j.lease && j.status == .pending).length ≤ 1

/-- Every call the outside received is for a job of the table that has been claimed, with the
job's work, under one of its runs so far. -/
def ClaimedOnly (w : World W S A D) : Bool :=
  w.outside.slots.all fun slot =>
    (jobs q ref w.db).any fun j =>
      0 < j.lease && j.work == slot.request
        && slot.key.any fun run => run.job == j.id && 0 ≤ run.number && run.number ≤ j.runs

/-- The outside had at most one effect for each run of a job: for the runs that succeeded and the
one in progress. -/
def OncePerRun (w : World W S A D) : Bool :=
  (jobs q ref w.db).all fun j =>
    (w.outside.slots.filter fun slot => slot.key.any (·.job == j.id)).length ≤ j.runs.toInt.toNat + 1

/-- A job recorded done had the call of its run answered. -/
def DoneAnswered (w : World W S A D) : Bool :=
  (jobs q ref w.db).all fun j =>
    j.status != .done || w.outside.slots.any fun slot => slot.key == some j.run && slot.result.isSome

def pending (id : Int64) (w : World W S A D) : Bool :=
  (jobs q ref w.db).any fun j => j.id == id && j.status == .pending

/-- Job `id`, once pending, is in time done, failed or cancelled: under `Service.fairness` (a
round that may start does, a task that can step does, the clock moves to the next due time) and
finitely many faults (`Service.Faults`). -/
def finishes (id : Int64) : Check.LeadsTo (World W S A D) where
  name := s!"job {id.toInt}, once pending, is in time done, failed or cancelled"
  p := pending q ref id
  q w := !pending q ref id w

end

end Lanes.Db.Lease
