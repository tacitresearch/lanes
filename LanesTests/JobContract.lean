/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lanes.Check
import LanesTests.Worker

/-!
The liveness and safety contract of jobs checked on `Jobs.Worker` beside the store's model and a
service that honours idempotency keys: a job committed at the start is attempted, or given up with
its attempts spent.

- Exhaustive reachability checks (`Check.search`): until the last tick the worker may crash, the
  process may restart, or the store may lose answers; from the last tick on none of it happens.
- Fair-liveness model checks (`Check.live` / `Lasso`, `Lanes/Check/Lasso.lean`): under weak
  fairness (restarts, inbox/outbox progress, store replies, attempt replies, and ticks), every
  enqueued pending job leads to `attempted || givenUp` with zero starving lassos (plus a negative
  check verifying that dropping tick fairness produces a `.starved` lasso).
-/

namespace LanesTests.JobContract

open Lanes Lanes.Db Lanes.Db.Jobs LanesTests.Worker

/-- The table with `n` jobs due at 0, ids from 100. -/
def startWith (n : Nat) : Db :=
  match ((List.range n).mapM fun i => queue.enqueue (100 + Int64.ofNat i) s!"k{i}" s!"k{i}" 0).run start with
  | .ok (_, db) => db
  | .error _ => start

/-- The job every run starts with. -/
def job : Int64 := 100

/-- The faults until the last tick: a crash of the worker, answers of the store lost, and a
restart of the process. -/
structure Faults where
  crash : Bool
  losses : Bool
  restart : Bool := false

/-- Ticks a lease apart, so that a lease taken at one has run out by the next: two after a crash,
three for a job to be given up after two answers lost. -/
def ticks (f : Faults) : List Int64 := if f.losses then [0, 100, 200] else [0, 100]

def worldLive (f : Faults) (callsMax : Nat) : Lanes.Model.Outside WIn WOut D :=
  Lanes.Db.Worker.world (driver (ticks f) []) { calls_max := callsMax } handler (startWith 1)
    (Idempotent.server inner fun _ => false) (ctxs := Db.ownIds handler)

/-- The store loses answers, if `losses`, while ticks are to come, and not after. When `restart`
is true, each tick carries a salt of its own; otherwise the process's salt stays `0`. -/
def samplesLive (losses restart : Bool) (d : D) : List WIn :=
  d.1.1.ticks.head?.toList.map (fun t => .inl (.tick t (if restart then d.1.1.ticks.length else 0)))
    ++ Db.samples handler Worker.storePort false (losses && !d.1.1.ticks.isEmpty) d.1.2 (Db.ownIds handler)
    ++ d.1.1.attempts.map fun (id, lease) => .inl (.ran id lease (.answer true))

/-- Nothing is in flight, no answer of the store is to come, and every attempt is answered. -/
def ended (w : W) : Bool :=
  w.world.2.1.1.ticks.isEmpty && w.world.1.inbox.isEmpty && w.world.1.outbox.isEmpty
    && w.world.2.2.pending.isEmpty
    && w.world.2.1.2.worlds.all fun world => world.pending.isEmpty && world.done.isEmpty && world.refused.isEmpty

/-- The worker took the last tick and kept what it made of it: it did not crash after it. -/
def steady (f : Faults) (w : W) : Bool :=
  w.world.1.up && w.world.1.state.1.now_ms == (ticks f).getLast?.getD 0
    && 0 < w.world.1.state.1.turn

def givenUpIn (jobs : Jobs.Config) (k : Int64) (db : Db) : Bool :=
  (jobsOf db).any fun j => j.id == k && j.status == .failed && jobs.spent j

def pendingJob (w : W) (k : Int64) : Bool :=
  w.world.2.1.2.worlds.all fun world =>
    (jobsOf world.db).any fun j => j.id == k && j.status == .pending

def attemptedJob (w : W) (k : Int64) : Bool := w.world.2.1.1.attempts.any (·.1 == k)

def givenUpJob (w : W) (k : Int64) : Bool :=
  w.world.2.1.2.worlds.all fun world => givenUpIn config.jobs k world.db

def attempted (w : W) : Bool := attemptedJob w job

def attemptedAt (w : W) (lease : Int64) : Bool := w.world.2.1.1.attempts.contains (job, lease)

def givenUp (w : W) : Bool := givenUpJob w job

/-- A run that ended steady has the job attempted, or given up. -/
def atLeastOnce (f : Faults) (w : W) : Bool := !(ended w && steady f w) || attempted w || givenUp w

/-- The properties, and a witness of each ending the faults reach. -/
def props (f : Faults) : List (Check.Property W) :=
  let over := fun w => ended w && steady f w
  [ .always "a job committed is attempted, or given up with its attempts spent" (atLeastOnce f),
    .always "every attempt is of a job of every database the store may hold" committedOnly,
    .always "no two effects under the key of one run of a job" onceEach,
    .sometimes "a run ends steady with the job attempted at its first claim" fun w =>
      over w && attemptedAt w 1 ]
  ++ (if f.crash then
      [ .sometimes "a run ends steady with the job attempted at a later claim, after a crash" fun w =>
          over w && w.crashes == 1 && attempted w && !attemptedAt w 1 ] else [])
  ++ (if f.restart then
      [ .sometimes "a run ends steady with the job attempted at a later claim, after a restart" fun w =>
          over w && w.restarts == 1 && attempted w && !attemptedAt w 1 ] else [])
  ++ (if f.losses then
      [ .sometimes "a run ends steady with the job attempted at a later claim, after a lost answer" fun w =>
          over w && w.crashes == 0 && attempted w && !attemptedAt w 1,
        .sometimes "a run ends steady with the job given up, never attempted" fun w =>
          over w && givenUp w && !attempted w ] else [])

set_option compiler.extract_closed false in
/-- One job committed at the start, the faults `f` until the last tick, and at most `callsMax`
calls out to the store. -/
def check (f : Faults) (callsMax : Nat := 8) :=
  let fcfg : Lanes.Model.Process.FaultConfig := { mayCrash := f.crash || f.restart }
  let base := (worker 1000).withOutsideModel (worldLive f callsMax) fcfg (samplesLive f.losses f.restart)
  Check.search (withFaults base (if f.crash then 1 else 0) (if f.restart then 1 else 0))
    (props f) { maxStates := 20000000 }

def report (name : String) (f : Faults) (callsMax : Nat := 8) : String × Bool :=
  let r := check f callsMax
  (LanesTests.Worker.report name r, r.ok && r.witnesses.length == (props f).length - 3)

/-! ## `Lasso` (`Check.live`) fair-liveness model checks for `Jobs.Worker` -/

inductive FairObligation where
  | restart
  | inbox
  | outbox
  | storeReply
  | attempt
  | tick
  deriving DecidableEq, Repr, Hashable

/-- Weak-fairness obligations for a live `Jobs.Worker`: a crashed worker restarts, queued
inbox/outbox events progress, in-flight store calls and job attempts get answered, and remaining
clock ticks arrive. -/
def workerFairness (includeTick : Bool := true) :
    Check.Fairness W (Lanes.Model.Process.Event WIn WOut) FairObligation where
  due w :=
    (if !w.world.1.up then [.restart] else [])
    ++ (if w.world.1.up && !w.world.1.inbox.isEmpty then [.inbox] else [])
    ++ (if w.world.1.up && !w.world.1.outbox.isEmpty then [.outbox] else [])
    ++ (if w.world.2.1.2.worlds.any fun world =>
          !world.pending.isEmpty || !world.done.isEmpty || !world.refused.isEmpty
        then [.storeReply] else [])
    ++ (if !w.world.2.2.pending.isEmpty then [.attempt] else [])
    ++ (if includeTick && !w.world.2.1.1.ticks.isEmpty then [.tick] else [])
  takes ev o :=
    match ev, o with
    | .restart, .restart => true
    | .deliver _, .inbox => true
    | .output _, .outbox => true
    | .input (.inl (.store _)), .storeReply => true
    | .input (.inl (.ran ..)), .attempt => true
    | .input (.inl (.tick ..)), .tick => true
    | _, _ => false

/-- Fault wrapper allowing crashes/restarts only before the last tick (modeling recovery into a
steady period where the final tick arrives while the worker is up). -/
def withFaultsBeforeLastTick (f : Faults) (callsMax : Nat := 8) :
    Check.Model W (Lanes.Model.Process.Event WIn WOut) :=
  let fcfg : Lanes.Model.Process.FaultConfig := { mayCrash := f.crash || f.restart }
  let base := (worker 1000).withOutsideModel (worldLive f callsMax) fcfg (samplesLive f.losses f.restart)
  let m := withFaults base (if f.crash then 1 else 0) (if f.restart then 1 else 0)
  { init := m.init
    next := fun fw =>
      (m.next fw).filter fun (ev, _) =>
        match ev with
        | .crash => !fw.world.2.1.1.ticks.isEmpty
        | _ => true }

def jobLeadsTo : Check.LeadsTo W where
  name := "every committed pending job leads to attempted or given-up"
  p w := pendingJob w job
  q w := attempted w || givenUp w

set_option compiler.extract_closed false in
def lassoReport (name : String) (f : Faults) (callsMax : Nat := 8) : String × Bool :=
  let r := Check.live (withFaultsBeforeLastTick f callsMax) (workerFairness true) [jobLeadsTo]
    { maxStates := 5000000 }
  (s!"{name}: {r.states} states, {r.transitions} transitions, {if r.ok then "PASS" else "FAIL"}",
   r.ok)

set_option compiler.extract_closed false in
def lassoNegativeReport : String × Bool :=
  let r := Check.live (withFaultsBeforeLastTick ⟨false, false, false⟩ 6) (workerFairness false)
    [jobLeadsTo] { maxStates := 500000 }
  let caught := match r.failure with
    | some (.starved _ _) => true
    | _ => false
  (s!"jobs lasso negative: dropping tick fairness yields a starving lasso ({r.states} states)",
   caught)

set_option compiler.extract_closed false in
/-- A crash and answers lost together, plus larger Lasso fair-liveness bounds. -/
def large (_ : Unit) : List (String × Bool) :=
  [ report "jobs: a job committed is attempted at least once, or given up, with a crash and answers lost" ⟨true, true, false⟩,
    lassoReport "jobs lasso (large): fair liveness with crash before last tick" ⟨true, false, false⟩ 6 ]

set_option compiler.extract_closed false in
def pureTasks : List (Unit → List (String × Bool)) :=
  [ fun _ => [report "jobs: a job committed is attempted at least once, with a crash until the last tick" ⟨true, false, false⟩],
    fun _ => [report "jobs: a job committed is attempted at least once, or given up, with answers lost until the last tick"
      ⟨false, true, false⟩],
    fun _ => [report "jobs: a job committed is attempted at least once, with a restart of the process until the last tick"
      ⟨false, false, true⟩],
    fun _ => [lassoReport "jobs lasso: fair liveness with crash before last tick" ⟨true, false, false⟩ 5,
              lassoReport "jobs lasso: fair liveness with restart before last tick" ⟨false, false, true⟩ 4,
              lassoNegativeReport],
    fun _ => [lassoReport "jobs lasso: fair liveness with lost store answers before last tick" ⟨false, true, false⟩ 4] ]

set_option compiler.extract_closed false in
def tests (_ : Unit) : List (String × Bool) :=
  (pureTasks.map Task.spawn).flatMap Task.get

end LanesTests.JobContract
