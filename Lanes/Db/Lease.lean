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
  /-- The deadline of an attempt's outside call. -/
  attempt_ms : Nat := 10000
  /-- A job is not taken again while its attempt may still be answered. -/
  attempt_lt_lease : attempt_ms < jobs.lease_ms := by decide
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

variable {W Db E : Type} [Tables Db] (q : Queue Db W) (cfg : Jobs.Config)
  (onEnd : Ending W → TxnM Db E Unit)

def claimEachM (now_ms : Int64) : List Int64 → TxnM Db E (List (Job W))
  | [] => pure []
  | id :: ids => do
    let job ← q.claimM cfg onEnd id now_ms
    return job.toList ++ (← claimEachM now_ms ids)

/-- Claim up to `limit` of the jobs due at the transaction's moment, earliest first. -/
def claimDueM (limit : Nat) : TxnM Db E (List (Job W)) := do
  let now_ms ← DbM.nowMs
  let ids ← q.listDueM now_ms (min limit cfg.batch_max)
  claimEachM q cfg onEnd now_ms ids

/-- Record `verdict` for the attempt `lease` of job `id` at the transaction's moment. -/
def finishM (id lease : Int64) (verdict : Verdict) : TxnM Db E Bool := do
  q.finishWithM cfg onEnd id lease (← DbM.nowMs) verdict

/-- The worker transactions issued by a `Lease.program`: claiming due jobs and recording finishes. -/
inductive Cmd (W : Type) : Type → Type where
  | claim (limit : Nat) : Cmd W (List (Job W))
  | finish (id lease : Int64) (verdict : Verdict) : Cmd W Bool

/-- The `CmdHandler` for a `Lease.program`'s worker transactions. -/
def cmdHandler : CmdHandler Db E (Cmd W) where
  run
    | .claim limit => claimDueM q cfg onEnd limit
    | .finish id lease verdict => finishM q cfg onEnd id lease verdict

end Transactions

section Programs

/-- What a finish that ended so leaves: its result, or `none` to try it again. Only a finish
that may not have run for a passing reason is tried again: a conflict, a store that could not
serve, or a lost `COMMIT` (a finish counts once, `Queue.finishWithM_once`). -/
def again {E W : Type} : Outcome E Bool → Option (Result W)
  | .ok counted => some (.finished counted)
  | .aborted _ => some .abandoned
  | .failed .conflict => none
  | .failed .unavailable => none
  | .failed (.refused _) => some .abandoned
  | .failed (.error _) => some .abandoned
  | .unknown _ => none

variable {W Db E A : Type} [Tables Db] (q : Queue Db W) (cfg : Config A)
  (onEnd : Ending W → TxnM Db E Unit)

def record (job : Job W) (verdict : Verdict) : Nat → Program Db E (Call W) A (Result W)
  | 0 => .done .abandoned
  | tries + 1 =>
    .txn (finishM q cfg.jobs onEnd job.id job.lease verdict) fun o =>
      match again o with
      | some result => .done result
      | none => record job verdict tries

def attempt (job : Job W) : Program Db E (Call W) A (Result W) :=
  .call ⟨job.run, job.work⟩ cfg.attempt_ms fun
    | .answer a => record q cfg onEnd job (cfg.classify a) (cfg.finish_retries_max + 1)
    | .unknown =>
      record q cfg onEnd job (.retry "no answer") (cfg.finish_retries_max + 1)

def program (start : Start W) : Program Db E (Call W) A (Result W) :=
  match start with
  | .round limit =>
    .txn (claimDueM q cfg.jobs onEnd limit) fun
      | .ok jobs => .done (.claimed jobs)
      | .aborted _ | .failed _ | .unknown _ => .done (.claimed [])
  | .attempt job => attempt q cfg onEnd job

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
