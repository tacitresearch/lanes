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

def claimEachM (now_ms : Int64) : List Int64 → TxnME Db E (List (Job W))
  | [] => pure []
  | id :: ids => do
    let job ← q.claimM ref cfg id now_ms
    return job.toList ++ (← claimEachM now_ms ids)

/-- Claim up to `limit` of the jobs due at the transaction's moment, earliest first. -/
def claimDueM (limit : Nat)
    (hdueGet : ∀ r, (ref.codec.of.toRow r).getD 3 .null = .int r.due_ms := by intro r; rfl)
    (hdueSet : ∀ r d, (ref.codec.of.toRow r).set 3 (.int d) =
      ref.codec.of.toRow { r with due_ms := d } := by intro r d; rfl)
    (hdueValid : 3 < ref.table.columns.length := by decide)
    (hstGet : ∀ r, (ref.codec.of.toRow r).getD 4 .null = .int r.status := by intro r; rfl)
    (hstSet : ∀ r s, (ref.codec.of.toRow r).set 4 (.int s) =
      ref.codec.of.toRow { r with status := s } := by intro r s; rfl)
    (hstValid : 4 < ref.table.columns.length := by decide) :
    TxnME Db E (List (Job W)) := do
  let now_ms ← DbM.nowMs
  let ids ← q.listDueM ref now_ms (min limit cfg.batch_max)
    hdueGet hdueSet hdueValid hstGet hstSet hstValid
  claimEachM q ref cfg now_ms ids

/-- Record `verdict` for the attempt `lease` of job `id` at the transaction's moment, with
`onFinish` in the same transaction. -/
def finishM (onFinish : Job W → Verdict → TxnME Db E Unit) (id lease : Int64)
    (verdict : Verdict) : TxnME Db E Bool := do
  q.finishWithM ref cfg onFinish id lease (← DbM.nowMs) verdict

end Transactions

section Programs

variable {W Db E A : Type} [Tables Db] (q : Queue W) (ref : TableRef Db Int64 JobRow) (cfg : Config A)
  (onFinish : Job W → Verdict → TxnME Db E Unit)

private def record (job : Job W) (verdict : Verdict) : Nat → Program Db E (Call W) A (Result W)
  | 0 => .done .abandoned
  | tries + 1 =>
    .txn (finishM q ref cfg.jobs onFinish job.id job.lease verdict) fun
      | .ok counted => .done (.finished counted)
      | .aborted _ => .done .abandoned
      | .failed _ | .unknown _ => record job verdict tries

private def attempt (job : Job W) : Program Db E (Call W) A (Result W) :=
  .call ⟨job.run, job.work⟩ cfg.attempt_ms fun
    | .answer a => record q ref cfg onFinish job (cfg.classify a) (cfg.finish_retries_max + 1)
    | .unknown =>
      record q ref cfg onFinish job (.retry "no answer") (cfg.finish_retries_max + 1)

@[no_expose] def program (start : Start W)
    (hdueGet : ∀ r, (ref.codec.of.toRow r).getD 3 .null = .int r.due_ms := by intro r; rfl)
    (hdueSet : ∀ r d, (ref.codec.of.toRow r).set 3 (.int d) =
      ref.codec.of.toRow { r with due_ms := d } := by intro r d; rfl)
    (hdueValid : 3 < ref.table.columns.length := by decide)
    (hstGet : ∀ r, (ref.codec.of.toRow r).getD 4 .null = .int r.status := by intro r; rfl)
    (hstSet : ∀ r s, (ref.codec.of.toRow r).set 4 (.int s) =
      ref.codec.of.toRow { r with status := s } := by intro r s; rfl)
    (hstValid : 4 < ref.table.columns.length := by decide) :
    Program Db E (Call W) A (Result W) :=
  match start with
  | .round limit =>
    .txn (claimDueM q ref cfg.jobs limit hdueGet hdueSet hdueValid hstGet hstSet hstValid) fun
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
