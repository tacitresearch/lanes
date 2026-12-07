/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lanes
import Lanes.Check

/-! # The lease worker in the service model: two workers on one table, with crashes and unknown outcomes -/

namespace LanesTests.LeaseModel

open Lanes Lanes.Db Lanes.Db.Jobs Lanes.Check

inductive Said where
  | made
  /-- A repeat while the first is being handled. -/
  | busy
  | rejected
  deriving DecidableEq, Repr, Hashable

def classify : Said → Jobs.Verdict
  | .made => .ok
  | .busy => .retry "busy"
  | .rejected => .fatal "rejected"

def q : Queue String := { name := "jobs", payload := .text }
def ref : TableRef JobRow.StandaloneDb Int64 JobRow := JobRow.standaloneRef "jobs"

def jobsCfg : Jobs.Config := { batch_max := 1, attempts_max := 2, lease_ms := 100, backoff_ms := 10 }

def cfg : Lease.Config Said := { jobs := jobsCfg, attempt_ms := 50, finish_retries_max := 1, classify }

/-- The table with a job of each id, due at 0. -/
def table (ids : List Int64) : JobRow.StandaloneDb :=
  ids.foldl (init := TableMap.empty) fun db id =>
    match (q.enqueueWithIdM (E := String) ref id s!"k{id.toInt}" "w" 0 0 0 (fun why => why)).run {} (fun _ => 0) 0 db with
    | .ok (_, db', _) => db'
    | .error _ => db

/-- The effects the outside may have had: one for each first call under a key. -/
def effects : Lanes.Model.Rpc.Server Nat String Said Empty where
  init := 0
  receive n _ := n + 1
  answer n _ _ := some n

abbrev W := Lease.World String JobRow.StandaloneDb Said Nat
abbrev L := Service.Label (Lease.Of String) Said Empty

instance : BEq W := instBEqOfDecidableEq

def app (faults : Service.Faults) (said : List Said := [.made]) (ids : List Int64 := [1])
    (cfg : Lease.Config Said := cfg) (keys : Bool := true) :=
  let app := Lease.app (E := String) q ref 2 cfg (fun _ _ => pure ()) (table ids) effects
    (· == Said.busy) (fun _ _ => said) faults
  if keys then app
  else { app with
    outside := { app.outside with
      receive := fun d call =>
        (Idempotent.server (K := Run) effects (· == Said.busy)).receive d
          ⟨call.id, call.deadline_ms, ⟨none, call.request.work⟩⟩ } }

def job (w : W) (id : Int64 := 1) : Option (Job String) := (Lease.jobs q ref w.db).find? (·.id == id)

def invariants : List (Check.Property W) :=
  [ .always "at most one attempt in flight holds the lease its job's row has" (Lease.OneLease q ref),
    .always "every call the outside received is for a claimed job, under one of its runs"
      (Lease.ClaimedOnly q ref),
    .always "the outside had at most one effect for each run of a job" (Lease.OncePerRun q ref),
    .always "a job recorded done had the call of its run answered" (Lease.DoneAnswered q ref) ]

def witnesses : List (Check.Property W) :=
  [ .sometimes "two attempts of one job are in flight, the lease of one run out" fun w =>
      (Lease.attempts w).length == 2,
    .sometimes "two workers each have a round in flight" fun w =>
      (w.tasks.filter fun r => r.start.2 matches .round _).length == 2,
    .sometimes "the job is done after a second call under its run" fun w =>
      (job w).any (·.status == .done) && w.nextCall == 2 && w.outside.slots.length == 1,
    .sometimes "the job is failed with its attempts used and no call made" fun w =>
      (job w).any (·.status == .failed) && w.nextCall == 0,
    .sometimes "a claim not answered commits late" fun w =>
      w.lost.isEmpty && w.faults.storeUnknowns == 0 && w.tasks.isEmpty
        && (job w).any fun j => j.status == .pending && j.attempts == 1,
    .sometimes "the outside had the effect and the job's attempt crashed" fun w =>
      w.outside.inner == 1 && w.tasks.isEmpty && (job w).any (·.status == .pending) ]

def faults : Service.Faults := { crashes := 1, storeFails := 1, storeUnknowns := 1, callUnknowns := 1 }

def safety (faults : Service.Faults := faults) (said : List Said := [.made])
    (ids : List Int64 := [1]) :=
  Check.search (Service.model (app faults said ids)) (invariants ++ witnesses) {} Service.Label.kind

/-- Without keys, a second attempt of a run is a second effect. -/
def unkeyed :=
  Check.search (Service.model (app faults (keys := false)))
    [.always "the outside had at most one effect for each run of a job" (Lease.OncePerRun q ref)]

def liveness (faults : Service.Faults := faults) (said : List Said := [.made, .busy]) :=
  let app := app faults said
  Check.live (Service.model app) (Service.fairness app) [Lease.finishes q ref 1]

/-- With a store that may fail for ever, a fair run never finishes the job. -/
def starved :=
  let app := app { storeFails := 1 }
  let model := Service.model app
  let forever : Check.Model W L :=
    { model with next := fun w => model.next { w with faults := { w.faults with storeFails := 1 } } }
  Check.live forever (Service.fairness app) [Lease.finishes q ref 1]

def tests (_ : Unit) : List (String × Bool) :=
  let safe := safety
  [ ("lease worker: two workers, a crash, a failed and an unanswered store call, an unanswered attempt",
      safe.ok),
    ("lease worker: every fault is taken",
      ["crash", "failed", "unknown", "unanswered", "late", "tick"].all fun kind =>
        (safe.coverage.lookup kind).any (· > 0)),
    ("lease worker: every answer of the outside, rejection and refusal of a repeat",
      (safety { crashes := 1, callUnknowns := 1 } [.made, .busy, .rejected]).failure.isNone),
    ("lease worker: without idempotency keys a run has two effects", unkeyed.failure.isSome),
    ("lease worker: a pending job is in time done or failed, in every fair run", (liveness).ok),
    ("lease worker: a store that fails for ever starves the job", !starved.ok) ]

end LanesTests.LeaseModel
