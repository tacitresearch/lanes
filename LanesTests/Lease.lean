/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lanes
import Lanes.Check
import Lanes.Proofs
import LanesTests.Standalone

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

abbrev JDb := LanesTests.Standalone.JobsDb "jobs"
def q : Queue JDb String := { ref := LanesTests.Standalone.jobsRef "jobs", payload := .text }

def jobsCfg : Jobs.Config := { batch_max := 1, attempts_max := 2, lease_ms := 100, backoff_ms := 10 }

def cfg : Lease.Config Said := { jobs := jobsCfg, attempt_ms := 50, finish_retries_max := 1, classify }

/-- The table with a job of each id, due at 0, run again every `every_ms` if that is not 0. -/
def table (ids : List Int64) (every_ms : Int64 := 0) : JDb :=
  ids.foldl (init := (∅ : JDb)) fun db id =>
    match (q.enqueueWithId (E := String) { id, key := s!"k{id.toInt}", work := "w", due_ms := 0, every_ms } (fun why => why)).run {} (fun _ => 0) 0 db with
    | .ok (_, db', _) => db'
    | .error _ => db

/-- The effects the outside may have had: one for each first call under a key. -/
def effects : Lanes.Model.Rpc.Server Nat String Said Empty where
  init := 0
  receive n _ := n + 1
  answer n _ _ := some n

abbrev W := Lease.World Unit String JDb Said Unit Said Nat
abbrev L := Service.Label (Unit ⊕ Lease.Of String) Said Empty

instance : BEq W := instBEqOfDecidableEq

def app (faults : Service.Faults) (said : List Said := [.made]) (ids : List Int64 := [1])
    (cfg : Lease.Config Said := cfg) (keys : Bool := true) (idleRounds : Bool := false)
    (workers : Nat := 2) (every_ms : Int64 := 0) :=
  let service := Outside.Idempotent.server (K := Run) effects (· == Said.busy)
  let unkeyed := { service with receive := fun d call => service.receive d { call with request.key := none } }
  Lease.beside (E := String) q (F := Unit) (R := Unit) (fun _ => .done ()) workers cfg (fun _ => pure ())
    (table ids every_ms) (if keys then service else unkeyed) (fun _ _ => said) (faults := faults)
    (idleRounds := idleRounds)

def job (w : W) (id : Int64 := 1) : Option (Job String) := (Lease.jobs q w.db).find? (·.id == id)

def view (w : W) : Lease.View String Said := w.view q

def once : Check.Property W :=
  .always "the outside had the job's effect at most once" fun w => w.outside.inner ≤ 1

def invariants : List (Check.Property W) := once :: Lease.invariants view

def witnesses : List (Check.Property W) :=
  [ .sometimes "two attempts of one job are in flight, the lease of one run out" fun w =>
      (view w).attempts.length == 2,
    .sometimes "two workers each have a round in flight" fun w =>
      (w.tasks.filter fun r => r.start matches .inr (_, .round _)).length == 2,
    .sometimes "the job is done after a second call under its run" fun w =>
      (job w).any (·.status == .done) && w.nextCall == 2 && w.outside.slots.length == 1,
    .sometimes "the job is failed with its attempts used and no call made" fun w =>
      (job w).any (·.status == .failed) && w.nextCall == 0,
    .sometimes "a claim not answered commits late" fun w =>
      w.lost.isEmpty && w.faults.storeUnknowns == 0 && w.tasks.isEmpty
        && (job w).any fun j => j.status == .pending && j.attempts == 1,
    .sometimes "the outside had the effect and the job's attempt crashed" fun w =>
      w.outside.inner == 1 && w.tasks.isEmpty && (job w).any (·.status == .pending) ]

def faults : Service.Faults := { crashes := 1, storeUnknowns := 1, callUnknowns := 1 }

def allFaults : Service.Faults := { faults with storeFails := 1 }

def safety (faults : Service.Faults := faults) (said : List Said := [.made])
    (extra : List (Check.Property W) := witnesses) :=
  Check.search (Service.model (app faults said)) (invariants ++ extra) {} Service.Label.kind

/-- Rounds started whether or not a job is due: one that finds nothing due writes nothing, and
its commit is not counted, so the search comes back to its states. -/
def idle (faults : Service.Faults) :=
  Check.search (Service.model (app faults (idleRounds := true)))
    (invariants ++ witnesses ++
      [ .sometimes "a round is in flight with the job done" fun w =>
          (job w).any (·.status == .done) && w.tasks.any fun r => r.start matches .inr (_, .round _) ])
    {} Service.Label.kind

/-- Without keys, a second attempt of a run is a second effect. -/
def unkeyed :=
  Check.search (Service.model (app faults (keys := false))) [once]

def workerAttempts (w : W) (worker : Nat) : Nat :=
  (w.tasks.filter fun r => match r.start with
    | .inr (n, .attempt _) => n == worker
    | .inr (_, .round _) | .inl _ => false).length

/-- Two jobs due at once, and workers that take `batch_max` at a time. -/
def batches (workers batch_max : Nat) (extra : List (Check.Property W)) :=
  let cfg := { cfg with jobs := { jobsCfg with batch_max } }
  Check.search (Service.model (app {} (ids := [1, 2]) (cfg := cfg) (workers := workers)))
    (Lease.invariants view ++ extra ++
      [ .always "no worker has more attempts in flight than batch_max" fun w =>
          (List.range 2).all fun worker => workerAttempts w worker ≤ batch_max,
        .sometimes "both jobs are done" fun w =>
          (Lease.jobs q w.db).all (·.status == .done) ])

/-- A schedule: a job that runs again every 50 ms, through its second run, with a crash. -/
def schedule :=
  Check.search (Service.model (app { crashes := 1 } (every_ms := 50)))
    (Lease.invariants view ++
      [ .always "a run has its effect at most once" fun w => w.outside.inner ≤ w.outside.slots.length,
        .sometimes "the schedule's second run is under another key" fun w =>
          w.outside.slots.map (·.key) == [some ⟨1, 0⟩, some ⟨1, 1⟩],
        .sometimes "a run attempted again after a crash is under its own key" fun w =>
          w.faults.crashes == 0 && w.nextCall == 2 && w.outside.slots.map (·.key) == [some ⟨1, 0⟩],
        .sometimes "the job is due again after its period, its attempts counted afresh" fun w =>
          (job w).any fun j => j.runs == 1 && j.attempts == 0 && j.status == .pending ])
    { constraint := fun w => (job w).all (·.runs ≤ 2) }

/-- A finish the store fails `fails` times, of at most `finish_retries_max + 1` sent. -/
def finishing (fails : Nat) (claim : Check.Property W) :=
  Check.search (Service.model (app { storeFails := fails })) (invariants ++ [claim])

def liveness (faults : Service.Faults := { crashes := 1, storeUnknowns := 1 })
    (said : List Said := [.made, .busy]) :=
  let app := app faults said
  Check.live (Service.model app) (Service.fairness app) [Lease.finishes (Lease.jobs q ·.db) 1]

/-- With a store that may fail for ever, a fair run never finishes the job. -/
def starved :=
  let app := app { storeFails := 1 }
  let model := Service.model app
  let forever : Check.Machine W L :=
    { model with next := fun w => model.next { w with faults := { w.faults with storeFails := 1 } } }
  Check.live forever (Service.fairness app) [Lease.finishes (Lease.jobs q ·.db) 1]

/-! ## The theorems, of the model these checks run -/

instance : q.payload.Lawful := inferInstanceAs Payload.text.Lawful

/-- **The worker creates no job**: a fact of each claim and each record, carried over both of the
worker's transactions by `Lease.wp_cmdHandler`, with no walk over `claimDue` or `finish`. -/
theorem worker_creates_none (id : Int64) {R : Type} (cmd : Lease.Cmd String Said R) (m : Moment)
    (db : JDb) (h : db.jobs.get id = none) :
    ((Lease.cmdHandler (E := String) (A := Said) q jobsCfg (fun _ => pure ())).run cmd).wp
      (fun _ db' => db'.jobs.get id = none) m db := by
  have hkept : ∀ (db₁ : JDb) (r : JobRow), db₁.jobs.get id = none →
      q.ToldWp (E := String) (fun _ => pure ()) r (fun db' => db'.jobs.get id = none) m
        (q.ref.setMap db₁ ((q.ref.getMap db₁).update r.id (fun _ => r)).2) := fun db₁ r h₁ =>
    Queue.ToldWp.of_wp q (by
      change (db₁.jobs.update r.id (fun _ => r)).2.get id = none
      rw [TableMap.get_update_snd]; split <;> simp_all) fun _ => by
      rw [DbM.pure_eq, DbM.wp_pure]
      change (db₁.jobs.update r.id (fun _ => r)).2.get id = none
      rw [TableMap.get_update_snd]; split <;> simp_all
  refine Lease.wp_cmdHandler q jobsCfg _ _ cmd m db h (fun cid db₁ h₁ => ?_) (fun jid lease v => ?_)
    (fun _ _ _ db₁ h₁ => by rw [DbM.pure_eq, DbM.wp_pure]; exact h₁)
  · exact q.wp_claim jobsCfg _ cid _ _ m db₁ h₁ (fun _ _ _ _ _ _ _ _ => hkept db₁ _ h₁)
      (fun _ _ _ _ _ _ _ => hkept db₁ _ h₁)
  · exact q.wp_finishWith jobsCfg _ jid lease _ v _ m db h (fun _ _ _ _ _ _ _ _ => hkept db _ h)

theorem table_idWell : q.IdWell (table [1]) := Queue.IdWell.of_all q (by decide +kernel)

/-- `Lease.oneLease` of this model: its table, application and hook meet the theorem's premises,
whatever the faults and the answers. -/
theorem one_lease (faults : Service.Faults) (said : List Said) :
    ((Service.model (app faults said)).constrainedSpec fun w => Lease.fits q w.db).Invariant fun w =>
      Lease.OneLease (view w) = true ∧ Lease.LeasesApart (view w) = true :=
  Lease.oneLease (Queue.KeyIndexed.clash_same q (LanesTests.Standalone.jobs_keyIndexed "jobs" .text))
    table_idWell
    (Queue.KeyIndexed.keyNoClash q (LanesTests.Standalone.jobs_keyIndexed "jobs" .text) table_idWell (by decide +kernel))
    (Queue.LeaseBound.of_all q (by decide +kernel)) (fun _ => trivial) (fun _ => Queue.LeaseKeeps.pure q ())
    fun _ => Queue.BoundKeeps.pure q ()

/-- `Lease.doneAnswered` of this model: `Outside.Idempotent.server` records what `classify` reads as
`ok`, a refusal of a repeat not being one. -/
theorem done_answered (faults : Service.Faults) (said : List Said) :
    (Service.model (app faults said)).toSpec.Invariant fun w => Lease.DoneAnswered (view w) = true :=
  Lease.doneAnswered table_idWell (q.not_done_of_all (by decide +kernel))
    (Lease.records effects _ _ fun a h => by cases a <;> simp_all [cfg, classify])
    (fun _ => trivial) (fun _ => Queue.Keeps.pure q ()) fun _ => Queue.KeepsDone.pure q ()

def tests (_ : Unit) : List (String × Bool) :=
  let safe := safety
  [ ("lease worker: two workers, a crash, an unanswered store call and an unanswered attempt", safe.ok),
    ("lease worker: every such fault is taken",
      ["crash", "unknown", "unanswered", "late", "tick"].all fun kind =>
        (safe.coverage.lookup kind).any (· > 0)),
    ("lease worker: every answer of the outside, a rejection and a refusal of a repeat",
      (safety { crashes := 1 } [.made, .busy, .rejected]
        [ .sometimes "a rejection fails the job" fun w =>
            (job w).any fun j => j.status == .failed && j.note == "rejected",
          .sometimes "a repeat refused is tried again, and the job fails with its attempts used"
            fun w => (job w).any fun j => j.status == .failed && j.note == "busy" ]).ok),
    ("lease worker: two workers, a crash, rounds started with nothing due", (idle { crashes := 1 }).ok),
    ("lease worker: without idempotency keys a run has two effects", unkeyed.failure.isSome),
    ("lease worker: a round starts with room for what batch_max leaves, and none at batch_max or beside a round",
      let cfg := { jobsCfg with batch_max := 2 }
      let attempt : Lease.Start String := .attempt
        { id := 1, key := "k1", work := "w", due_ms := 0, status := .pending, attempts := 1, lease := 1 }
      let round : Lease.Start String := .round 2
      Lease.next cfg ([] : List (Lease.Start String)) == some (.round 2)
        && Lease.next cfg [attempt] == some (.round 1)
        && Lease.next cfg [attempt, attempt] == none && Lease.next cfg [round] == none),
    ("lease worker: batch_max 1 leaves a second due job to the other worker",
      (batches 2 1 [.sometimes "each worker attempts one job" fun w =>
        workerAttempts w 0 == 1 && workerAttempts w 1 == 1]).ok),
    ("lease worker: batch_max 2 lets one worker's round claim both due jobs",
      (batches 1 2 [.sometimes "one worker attempts both jobs" fun w => workerAttempts w 0 == 2]).ok),
    ("lease worker: a finish failed finish_retries_max times is recorded by the next",
      (finishing 1 (.sometimes "a finish sent again is recorded" fun w =>
        w.faults.storeFails == 0 && w.nextCall == 1 && (job w).any (·.status == .done))).ok),
    ("lease worker: a finish failed once more is abandoned, and the job is due again",
      (finishing 2 (.sometimes "the outside answered, no task is left and the job is pending" fun w =>
        w.faults.storeFails == 0 && w.tasks.isEmpty && w.outside.slots.any (·.result.isSome)
          && (job w).any fun j => j.status == .pending && j.attempts == 1)).ok),
    ("lease worker: a schedule runs again under another key, and its invariants hold", schedule.ok),
    ("lease worker: a pending job is in time done or failed, in every fair run", liveness.ok),
    ("lease worker: a store that fails for ever starves the job", !starved.ok) ]

/-- The large versions: every fault at once, rounds that find nothing due, and liveness with
every fault. -/
def large (_ : Unit) : List (String × Bool) :=
  [ ("lease worker (large): two workers, every fault at once", (safety allFaults).ok),
    ("lease worker (large): two workers, rounds started with nothing due",
      (idle faults).ok),
    ("lease worker (large): a pending job is in time done or failed, with every fault",
      (liveness allFaults [.made, .busy, .rejected]).ok) ]

end LanesTests.LeaseModel
