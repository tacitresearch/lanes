/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lanes.Semantics.JobContract
import Tests.Worker

/-!
The contract of jobs (`Lanes/Semantics/JobContract.lean`) checked on the worker beside the store's
model and a service that honours keys: a job committed at the start is attempted, or given up
with its attempts spent. Until the last tick the worker may crash, in one check, or the store
may lose answers, in the other; the service may answer an attempt or never. From the last tick
on neither happens, as the contract assumes from `n₀` on. A run ends when nothing is in flight
and no answer of the store is to come. The large version (`Tests/Large.lean`) starts with two
jobs, or with one and the application enqueueing another beside the worker.
-/

namespace Tests.JobContract

open Lanes Lanes.Db Lanes.Db.Jobs Tests.Worker

/-- The table with `n` jobs due at 0, ids from 100: above the ids the application's calls take. -/
def startWith (n : Nat) : Db :=
  match ((List.range n).mapM fun i => queue.enqueue (100 + Int64.ofNat i) s!"k{i}" s!"k{i}" 0).run start with
  | .ok (_, db) => db
  | .error _ => start

/-- The job every run starts with. -/
def job : Int64 := 100

/-- Ticks a lease apart, so that a lease taken at one has run out by the next: two after a crash,
three for a job to be given up after two answers lost, and `more` after them, for the places
that attempts not answered hold to be freed. -/
def ticks (crash : Bool) (more : Nat) : List Int64 :=
  (List.range ((if crash then 2 else 3) + more)).map fun i => 100 * Int64.ofNat i

def worldLive (crash : Bool) (more jobs : Nat) (keys : List String) : Outside wsig D :=
  ((driver (ticks crash more) keys).both (Db.outside { calls_max := 8 } handler (startWith jobs) Worker.storePort (Db.ownIds handler))
    fun x => x matches .tick .. | .submit _).both service fun x => !(x matches .ran ..)

/-- The store loses answers, if `losses`, while ticks are to come, and not after. -/
def samplesLive (losses : Bool) (d : D) : List WIn :=
  d.1.1.ticks.head?.toList.map (.tick · 0) ++ d.1.1.keys.map .submit
    ++ Db.samples handler Worker.storePort false (losses && !d.1.1.ticks.isEmpty) d.1.2 (Db.ownIds handler)
    ++ d.1.1.attempts.map fun (id, lease) => .ran id lease (.answer true)

/-- Nothing is in flight and no answer of the store is to come. -/
def ended (w : W) : Bool :=
  w.driver.1.1.ticks.isEmpty && w.state.net.isEmpty && w.state.outbox.isEmpty
    && w.driver.1.2.worlds.all fun world => world.pending.isEmpty && world.done.isEmpty && world.refused.isEmpty

/-- The worker took the last tick and kept what it made of it: it did not crash after it. -/
def steady (crash : Bool) (more : Nat) (w : W) : Bool :=
  w.state.up () && (w.state.state ()).now_ms == (ticks crash more).getLast?.getD 0

def attemptedJob (w : W) (k : Int64) : Bool := w.driver.1.1.attempts.any (·.1 == k)

def givenUpJob (w : W) (k : Int64) : Bool :=
  w.driver.1.2.worlds.all fun world => Contract.givenUpIn queue (config).jobs k world.db

def attempted (w : W) : Bool := attemptedJob w job

def attemptedAt (w : W) (lease : Int64) : Bool := w.driver.1.1.attempts.contains (job, lease)

def givenUp (w : W) : Bool := givenUpJob w job

/-- A run that ended steady has each job it started with attempted, or given up. -/
def atLeastOnce (crash : Bool) (more jobs : Nat) (w : W) : Bool :=
  !(ended w && steady crash more w) || (List.range jobs).all fun i =>
    let k := 100 + Int64.ofNat i
    attemptedJob w k || givenUpJob w k

def always (crash : Bool) (more jobs : Nat) : List (Check.Property W) :=
  [ .always "a job committed is attempted, or given up with its attempts spent" (atLeastOnce crash more jobs),
    .always "every attempt is of a job of every database the store may hold" committedOnly,
    .always "no two effects under the key of one run of a job" onceEach ]

def atFirst (crash : Bool) (more : Nat) : Check.Property W :=
  .sometimes "a run ends steady with the job attempted at its first claim" fun w =>
    ended w && steady crash more w && attemptedAt w 1

/-- With a crash of the worker and no answer of the store lost. -/
def crashWitnesses (more : Nat) : List (Check.Property W) :=
  [ atFirst true more,
    .sometimes "a run ends steady with the job attempted at a later claim, after a crash" fun w =>
      ended w && steady true more w && w.crashes == 1 && attempted w && !attemptedAt w 1 ]

/-- With answers of the store lost and no crash. -/
def lossWitnesses (more : Nat) : List (Check.Property W) :=
  [ atFirst false more,
    .sometimes "a run ends steady with the job attempted at a later claim, after a lost answer" fun w =>
      ended w && steady false more w && attempted w && !attemptedAt w 1,
    .sometimes "a run ends steady with the job given up, never attempted" fun w =>
      ended w && steady false more w && givenUp w && !attempted w ]

set_option compiler.extract_closed false in
/-- `jobs` jobs committed at the start, the application enqueueing `keys`, a crash or answers
lost until the last tick, and `more` ticks. -/
def check (jobs : Nat) (keys : List String) (crash : Bool) (more : Nat) (maxStates : Nat) :=
  Check.system (worker 1000)
    { env := { mayCrash := fun _ => crash }
      driver := (worldLive crash more jobs keys).driver (samplesLive !crash)
      maxCrashes := if crash then 1 else 0 }
    (always crash more jobs ++ if crash then crashWitnesses more else lossWitnesses more) { maxStates }

set_option compiler.extract_closed false in
/-- One job committed and the application enqueueing a second beside it, with a tick more: an
attempt not answered holds a place until a tick past its lease. -/
def large (_ : Unit) : List (String × Bool) :=
  let crashed := check 1 ["a"] true 1 20000000
  let lost := check 1 ["a"] false 1 20000000
  [ (Tests.Worker.report "jobs: a job committed and one enqueued beside, a tick more, with a crash" crashed,
      crashed.ok && crashed.witnesses.length == 2),
    (Tests.Worker.report "jobs: a job committed and one enqueued beside, a tick more, with answers lost" lost,
      lost.ok && lost.witnesses.length == 3) ]

set_option compiler.extract_closed false in
def tests (_ : Unit) : List (String × Bool) :=
  let crashed := check 1 [] true 0 1000000
  let lost := check 1 [] false 0 1000000
  [ (Tests.Worker.report "jobs: a job committed is attempted at least once, with a crash until the last tick" crashed,
      crashed.ok && crashed.witnesses.length == 2),
    (Tests.Worker.report "jobs: a job committed is attempted at least once, or given up, with answers lost until the last tick" lost,
      lost.ok && lost.witnesses.length == 3) ]

end Tests.JobContract
