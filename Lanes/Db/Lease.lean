/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Db.Jobs
public import Lanes.Db.Program

/-! The jobs worker with nothing in memory that matters: a round claims due jobs in one transaction, and each attempt calls under its job's run and records its verdict under its lease. -/

@[expose] public section

namespace Lanes.Db.Lease

open Lanes.Db.Jobs

structure Config (A : Type) where
  jobs : Jobs.Config := {}
  /-- The deadline of an attempt's outside call, shorter than `jobs.lease_ms`. -/
  attempt_ms : Nat := 10000
  finish_retries_max : Nat := 2
  classify : A → Verdict

/-- What an attempt asks of the outside: the work, under the run as its idempotency key. -/
structure Call (W : Type) where
  run : Run
  work : W
  deriving DecidableEq, Repr, Hashable

inductive Start (W : Type) where
  | round (limit : Nat)
  | attempt (job : Job W)
  deriving DecidableEq, Repr, Hashable

inductive Result (W : Type) where
  | claimed (jobs : List (Job W))
  /-- Whether the verdict was recorded: not when the row's lease is no longer the attempt's. -/
  | finished (counted : Bool)
  | abandoned
  deriving DecidableEq, Repr, Hashable

section Transactions

variable {W Db E : Type} [Tables Db] (q : Queue W) (ref : TableRef Db Int64 JobRow) (cfg : Jobs.Config)

def claimEachM (now_ms : Int64) : List Int64 → TxnM Db E (List (Job W))
  | [] => pure []
  | id :: ids => do
    let job ← q.claimM ref cfg id now_ms
    return job.toList ++ (← claimEachM now_ms ids)

/-- Claim up to `limit` of the jobs due at the transaction's moment, earliest first. -/
def claimDueM (limit : Nat)
    (layout : JobRow.Layout ref.codec := by job_layout) :
    TxnM Db E (List (Job W)) := do
  let now_ms ← DbM.nowMs
  let ids ← q.listDueM ref now_ms (min limit cfg.batch_max)
    layout
  claimEachM q ref cfg now_ms ids

/-- Record `verdict` for the attempt `lease` of job `id` at the transaction's moment, with
`onFinish` in the same transaction. -/
def finishM (onFinish : Job W → Verdict → TxnM Db E Unit) (id lease : Int64)
    (verdict : Verdict) : TxnM Db E Bool := do
  q.finishWithM ref cfg onFinish id lease (← DbM.nowMs) verdict

/-- The worker transactions issued by a `Lease.program`: claiming due jobs and recording finishes. -/
inductive Cmd (W : Type) : Type → Type where
  | claim (limit : Nat) : Cmd W (List (Job W))
  | finish (id lease : Int64) (verdict : Verdict) : Cmd W Bool

/-- The `CmdHandler` for a `Lease.program`'s worker transactions. -/
def cmdHandler (onFinish : Job W → Verdict → TxnM Db E Unit)
    (layout : JobRow.Layout ref.codec := by job_layout) :
    CmdHandler Db E (Cmd W) where
  run
    | .claim limit => claimDueM q ref cfg limit layout
    | .finish id lease verdict => finishM q ref cfg onFinish id lease verdict

end Transactions

section Programs

variable {W Db E A : Type} [Tables Db] (q : Queue W) (ref : TableRef Db Int64 JobRow) (cfg : Config A)
  (onFinish : Job W → Verdict → TxnM Db E Unit)

def record (job : Job W) (verdict : Verdict) : Nat → Program Db E (Call W) A (Result W)
  | 0 => .done .abandoned
  | tries + 1 =>
    .txn (finishM q ref cfg.jobs onFinish job.id job.lease verdict) fun
      | .ok counted => .done (.finished counted)
      | .aborted _ => .done .abandoned
      | .failed _ | .unknown _ => record job verdict tries

def attempt (job : Job W) : Program Db E (Call W) A (Result W) :=
  .call ⟨job.run, job.work⟩ cfg.attempt_ms fun
    | .answer a => record q ref cfg onFinish job (cfg.classify a) (cfg.finish_retries_max + 1)
    | .unknown =>
      record q ref cfg onFinish job (.retry "no answer") (cfg.finish_retries_max + 1)

def program (start : Start W)
    (layout : JobRow.Layout ref.codec := by job_layout) :
    Program Db E (Call W) A (Result W) :=
  match start with
  | .round limit =>
    .txn (claimDueM q ref cfg.jobs limit layout) fun
      | .ok jobs => .done (.claimed jobs)
      | .aborted _ | .failed _ | .unknown _ => .done (.claimed [])
  | .attempt job => attempt q ref cfg onFinish job

end Programs

def follow {W : Type} : Result W → List (Start W)
  | .claimed jobs => jobs.map .attempt
  | .finished _ | .abandoned => []

/-- The round a worker starts now, given its tasks in flight: none while one is in flight or its
attempts are `batch_max`. -/
def next {W : Type} (cfg : Jobs.Config) (inFlight : List (Start W)) : Option (Start W) :=
  let attempts := inFlight.countP fun | .attempt _ => true | .round _ => false
  let rounds := inFlight.countP fun | .round _ => true | .attempt _ => false
  if rounds = 0 ∧ attempts < cfg.batch_max then some (.round (cfg.batch_max - attempts)) else none

end Lanes.Db.Lease
