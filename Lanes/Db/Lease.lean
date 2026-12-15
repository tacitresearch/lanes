/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Db.Jobs
public import Lanes.Db.Workflow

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

variable {W Db E : Type} [DbState Db] (q : Queue Db W) (cfg : Jobs.Config)
  (onEnd : Ending W → TxnM Db E Unit)

def claimEach (now_ms : Int64) : List Int64 → TxnM Db E (List (Job W))
  | [] => pure []
  | id :: ids => do
    let job ← q.claim cfg onEnd id now_ms
    return job.toList ++ (← claimEach now_ms ids)

/-- Claim up to `limit` of the jobs due at the transaction's moment, earliest first. -/
def claimDue (limit : Nat) : TxnM Db E (List (Job W)) := do
  let now_ms ← DbM.nowMs
  let ids ← q.listDue now_ms (min limit cfg.batch_max)
  claimEach q cfg onEnd now_ms ids

/-- Claim up to `limit` of the jobs due at the transaction's moment, earliest first, skipping
any row currently locked by another concurrent claimer (`held id = true`). Models PostgreSQL
`FOR UPDATE SKIP LOCKED` claiming. -/
def claimDueSkip (held : Int64 → Bool) (limit : Nat) : TxnM Db E (List (Job W)) := do
  let now_ms ← DbM.nowMs
  let ids ← q.listDueSkip held now_ms (min limit cfg.batch_max)
  claimEach q cfg onEnd now_ms ids

/-- Record `verdict` for the attempt `job.lease` of `job.id` at the transaction's moment, and when
counted (`true`) with `answer = some a`, run `onAnswer job a verdict` in the same transaction. -/
def finish {A : Type} (job : Job W) (verdict : Verdict) (answer : Option A := none)
    (onAnswer : Job W → A → Verdict → TxnM Db E Unit := fun _ _ _ => pure ()) : TxnM Db E Bool := do
  let counted ← q.finishWith cfg onEnd job.id job.lease (← DbM.nowMs) verdict
  match counted, answer with
  | true, some a =>
    onAnswer job a verdict
    return true
  | _, _ =>
    return counted

/-- The worker transactions issued by a `Lease.workflow`: claiming due jobs and recording finishes. -/
inductive Cmd (W : Type) (A : Type := Unit) : Type → Type where
  | claim (limit : Nat) : Cmd W A (List (Job W))
  | finish (job : Job W) (verdict : Verdict) (answer : Option A := none) : Cmd W A Bool

/-- The `CmdHandler` for a `Lease.workflow`'s worker transactions. -/
def cmdHandler {A : Type}
    (onAnswer : Job W → A → Verdict → TxnM Db E Unit := fun _ _ _ => pure ()) :
    CmdHandler Db E (Cmd W A) where
  run
    | .claim limit => claimDue q cfg onEnd limit
    | .finish job verdict answer => finish q cfg onEnd job verdict answer onAnswer

end Transactions

section Programs

/-- What a finish that ended so leaves: its result, or `none` to try it again. Only a finish
that may not have run for a passing reason is tried again: a conflict, a store that could not
serve, or a lost `COMMIT` (a finish counts once, `Queue.finishWith_once`). -/
def again {E W : Type} : Outcome E Bool → Option (Result W)
  | .ok counted => some (.finished counted)
  | .aborted _ => some .abandoned
  | .failed .conflict => none
  | .failed .unavailable => none
  | .failed (.refused _) => some .abandoned
  | .failed (.error _) => some .abandoned
  | .unknown _ => none

variable {W Db E A : Type} [DbState Db] (q : Queue Db W) (cfg : Config A)
  (onEnd : Ending W → TxnM Db E Unit)

def record (job : Job W) (verdict : Verdict) (tries : Nat) (answer : Option A := none)
    (onAnswer : Job W → A → Verdict → TxnM Db E Unit := fun _ _ _ => pure ()) :
    Workflow Db E (Call W) A (Result W) :=
  match tries with
  | 0 => .done .abandoned
  | tries + 1 =>
    .txn (finish q cfg.jobs onEnd job verdict answer onAnswer) fun o =>
      match again o with
      | some result => .done result
      | none => record job verdict tries answer onAnswer

def attempt (job : Job W)
    (onAnswer : Job W → A → Verdict → TxnM Db E Unit := fun _ _ _ => pure ()) :
    Workflow Db E (Call W) A (Result W) :=
  .call ⟨job.run, job.work⟩ cfg.attempt_ms fun
    | .answer a =>
      record q cfg onEnd job (cfg.classify a) (cfg.finish_retries_max + 1) (some a) onAnswer
    | .unknown =>
      record q cfg onEnd job (.retry "no answer") (cfg.finish_retries_max + 1) none onAnswer

def workflow (start : Start W)
    (onAnswer : Job W → A → Verdict → TxnM Db E Unit := fun _ _ _ => pure ()) :
    Workflow Db E (Call W) A (Result W) :=
  match start with
  | .round limit =>
    .txn (claimDue q cfg.jobs onEnd limit) fun
      | .ok jobs => .done (.claimed jobs)
      | .aborted _ | .failed _ | .unknown _ => .done (.claimed [])
  | .attempt job => attempt q cfg onEnd job onAnswer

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
