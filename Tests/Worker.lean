/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lanes
import Lanes.Services.Postgres
import Lanes.Lib.Mail.Outbox
import Tests.PostgresLive
import Tests.Fake

/-!
The jobs table and its worker (`Lanes/Db/Jobs.lean`, `Lanes/Db/Worker.lean`) without a server:
what the transactions do on small tables, and model checks of the worker beside the store's
model (`Lanes/Db/Model.lean`), whose answers may be lost and whose lost `COMMIT`s may take
effect late, and beside a service that honours idempotency keys (`Idempotent.server`), which
may answer an attempt, fail it, or not answer. The application's transactions (`submit`, an
`enqueue`) run on the same database at any moment; the worker crashes, and the process
restarts. Then a claim that keeps its place and a batch the store failed, two workers beside one
store, an attempt over HTTP (`Jobs.http`) against a local
service, and the worker on a PostgreSQL when `LANES_POSTGRES` names one.
-/

namespace Tests.Worker

open Lanes Lanes.Db Lanes.Db.Jobs

def payload : Payload String := { encode := id, decode := some, decode_encode := fun _ => rfl }

def queue : Queue String := { name := "outbox", payload }

def start : Db := Db.empty [queue.table]

def jobsOf (db : Db) : List (Job String) := (db.rows queue.name).filterMap queue.ofRow

/-! ## The transactions -/

def natPayload : Payload Nat where
  encode n := toString n
  decode s := s.toNat?
  decode_encode n := by simp

/-- A listing, then a claim of each job listed. -/
def claimDue (cfg : Jobs.Config) (now_ms : Int64) (limit : Nat) : Txn (List (Job String)) := do
  let ids ← (queue.listDue now_ms limit).txn
  return (← ids.mapM (queue.claim cfg · now_ms)).filterMap id

def outbox : KeyName := ⟨"outbox", by decide⟩

def transactionTests : List (String × Bool) :=
  let cfg : Jobs.Config := { batch_max := 2, attempts_max := 2, lease_ms := 100 }
  let enqueued := (do
    let a ← queue.enqueue 0 "a" "mail a" 10
    let b ← queue.enqueue 1 "b" "mail b" 5
    let c ← queue.enqueue 2 "a" "mail again" 1
    pure [a, b, c]).run start
  let claimed := (do
    let _ ← queue.enqueue 0 "a" "mail a" 10
    let _ ← queue.enqueue 1 "b" "mail b" 5
    let _ ← queue.enqueue 2 "c" "mail c" 50
    let first ← claimDue cfg 20 10
    let ok ← queue.finish cfg 1 1 21 .ok
    let again ← queue.finish cfg 1 1 21 .ok
    let retry ← queue.finish cfg 0 1 22 (.retry "busy")
    let stale ← queue.finish cfg 0 1 23 .ok
    pure (first.map (fun (j : Job String) => j.id), ok, again, retry, stale)).run start
  let spent := (do
    let _ ← queue.enqueue 0 "a" "mail a" 0
    let one ← claimDue cfg 0 10
    let two ← claimDue cfg 1000 10
    let three ← claimDue cfg 2000 10
    pure (one.length, two.length, three.length)).run start
  let recurring := (do
    let _ ← queue.enqueue 0 "tick" "sweep" 0 (every_ms := 500)
    let _ ← claimDue cfg 0 10
    let _ ← queue.finish cfg 0 1 7 .ok
    queue.find "tick").run start
  let runs := (do
    let _ ← queue.enqueue 0 "tick" "sweep" 0 (every_ms := 500)
    let first ← queue.claim cfg 0 0
    let _ ← queue.finish cfg 0 1 7 (.retry "busy")
    let retry ← queue.claim cfg 0 2000
    let _ ← queue.finish cfg 0 3 2001 .ok
    let next ← queue.claim cfg 0 3000
    pure ([first, retry, next].map fun (j : Option (Job String)) => j.map Job.run)).run start
  let cancelled := (do
    let _ ← queue.enqueue 0 "a" "mail a" 0
    let first ← claimDue cfg 0 10
    let c ← queue.cancel "a"
    let late ← queue.finish cfg 0 1 5 .ok
    let next ← claimDue cfg 10000 10
    pure (first.length, c, late, next.length)).run start
  let twoWorkers := (do
    let _ ← queue.enqueue 0 "a" "mail a" 0
    let listedByOne ← (queue.listDue 5 10).txn
    let listedByOther ← (queue.listDue 6 10).txn
    let one ← queue.claim cfg 0 5
    let other ← queue.claim cfg 0 6
    let afterLease ← queue.claim cfg 0 105
    let lease (j : Option (Job String)) := j.map Job.lease
    pure (listedByOne, listedByOther, lease one, lease other, lease afterLease)).run start
  let batch := (do
    let _ ← queue.enqueue 0 "a" "mail a" 0
    let _ ← queue.enqueue 1 "b" "mail b" 0
    let _ ← claimDue cfg 0 10
    queue.finishAll cfg 5 [⟨0, 1, .ok⟩, ⟨1, 7, .ok⟩, ⟨9, 1, .ok⟩, ⟨1, 1, .ok⟩, ⟨0, 1, .ok⟩]).run start
  let keys : Keys Nat := { name := "done_keys", payload := natPayload }
  let once := (do
    let first ← keys.once "charge-1" (do discard <| queue.enqueue 0 "charge-1" "charge" 0; pure 7)
    let again ← keys.once "charge-1" (do discard <| queue.enqueue 1 "charge-1b" "charge" 0; pure 8)
    pure (first, again)).run (Db.empty [queue.table, keys.table])
  [ ("acts once: a second run under a key answers the first's and runs nothing",
      match once with
      | .ok ((7, 7), db) => (jobsOf db).length == 1
      | _ => false),
    ("jobs: a key already held makes an enqueue a no-op",
      match enqueued with
      | .ok (r, db) => r == [.added 0, .added 1, .already 0] && (jobsOf db).length == 2
      | .error _ => false),
    ("jobs: a listing gives the jobs due, earliest first, and a claim takes each; only the current attempt's answer counts",
      match claimed with
      | .ok ((ids, ok, again, retry, stale), db) =>
        ids == [1, 0] && ok && !again && retry && !stale
          && (jobsOf db).map (fun (j : Job String) => (j.id, j.status)) == [(0, .pending), (1, .done), (2, .pending)]
      | .error _ => false),
    ("jobs: a job two workers listed is claimed by one, and by the other once its lease has run out",
      match twoWorkers with
      | .ok (r, _) => r == ([0], [0], some 1, none, some 2)
      | .error _ => false),
    ("jobs: a batch records each answer that counts, past a stale one, one of no job and a second one",
      match batch with
      | .ok (counted, db) =>
        counted == [true, false, false, true, false] && (jobsOf db).all (·.status == .done)
      | .error _ => false),
    ("jobs: a claim of an id the table does not hold answers none",
      match (queue.claim cfg 7 5).run start with
      | .ok (none, db) => db == start
      | _ => false),
    ("jobs: a job whose attempts are spent is failed by the next claim",
      match spent with
      | .ok ((1, 1, 0), db) => (jobsOf db).map (·.status) == [.failed]
      | _ => false),
    ("jobs: a recurring job is due again after its period, its attempts counted afresh",
      match recurring with
      | .ok (some j, _) => j.status == .pending && j.due_ms == 507 && j.attempts == 0
      | _ => false),
    ("jobs: a claim and a failure keep a job's run, and a success of a recurring job ends it",
      match runs with
      | .ok (r, _) => r == [some ⟨0, 0⟩, some ⟨0, 0⟩, some ⟨0, 1⟩]
      | .error _ => false),
    ("jobs: two runs of a job have two keys, and a run's key is its job's id and its number",
      (⟨7, 0⟩ : Run).key outbox == "outbox:7:0" && (⟨7, 1⟩ : Run).key outbox == "outbox:7:1"
        && (⟨-3, 12⟩ : Run).key ⟨"", by decide⟩ == ":-3:12"),
    ("jobs: a name with a colon is no name of a key, so no name and job read as another name's",
      (KeyName.of? "jobs:2").isNone && (KeyName.of? "jobs2").isSome
        && (⟨7, 0⟩ : Run).key ⟨"jobs2", by decide⟩ != (⟨27, 0⟩ : Run).key ⟨"jobs", by decide⟩),
    ("jobs: a cancelled job is not claimed, and its attempt's answer is not counted",
      match cancelled with
      | .ok ((1, true, false, 0), _) => true
      | _ => false) ]

/-! ## The worker beside the store and a service -/

/-- The application enqueues a job under the key it is given, its work the key, its id the
call's own (`Db.ownIds`). -/
def app : Handler String Queue.Enqueued where
  ids := 1
  txnAt c key := queue.enqueue (c.id 0) key key 0

/-- The checks tick at 0 and 200: with the default `claim_ms` no call to the store times out. -/
def config (claim_ms : Nat := 1000) : Worker.Config Bool :=
  { jobs := { batch_max := 2, attempts_max := 2, lease_ms := 100, backoff_ms := 10 }
    attempt_ms := 50, claim_ms
    classify := fun ok => if ok then .ok else .retry "refused" }

abbrev wsig := Worker.sig String Queue.Enqueued String Bool

instance : wsig.Inspect := {}
abbrev worker (claim_ms : Nat := 1000) : System wsig :=
  Worker.system (Q := String) (A := Queue.Enqueued) (W := String) (config claim_ms)

instance (claim_ms : Nat) : (worker claim_ms).Inspect := {}

abbrev Handled := Handler (String ⊕ Req) (Queue.Enqueued ⊕ Ans String)

def handler : Handled := beside app (queue.handler (config).jobs)

/-- A service that may answer any attempt: `true` if it took it. -/
def inner : Rpc.Server Unit String Bool Unit where
  init := ()
  receive _ _ := ()
  answer _ _ _ := some ()

abbrev Service := Rpc.State (Idempotent.State Run String Bool Unit)

def service : Outside wsig Service :=
  Rpc.outside Worker.runPort (Idempotent.server inner fun _ => false)

/-- The clock and the application: the times still to tick, the keys still to enqueue, and the
attempts the worker made, which the service may answer. -/
structure Driver where
  ticks : List Int64
  keys : List String
  attempts : List (Int64 × Int64) := []
  deriving DecidableEq, Hashable

instance : BEq Driver := instBEqOfDecidableEq

def driver {R : Type} [DecidableEq R] (ticks : List Int64) (keys : List String) :
    Outside (Worker.sig String Queue.Enqueued String R) Driver where
  init := { ticks, keys }
  allow d
    | .tick t _ => if d.ticks.head? = some t then some { d with ticks := d.ticks.tail } else none
    | .submit k => if k ∈ d.keys then some { d with keys := d.keys.erase k } else none
    | _ => none
  observe d
    | .run run lease _ _ =>
      if (run.job, lease) ∈ d.attempts then d else { d with attempts := d.attempts ++ [(run.job, lease)] }
    | _ => d

abbrev D := (Driver × Db.State (String ⊕ Req) (Queue.Enqueued ⊕ Ans String)) × Service

def world (ticks : List Int64) (keys : List String) : Outside wsig D :=
  ((driver ticks keys).both (Db.outside {} handler start Worker.storePort (Db.ownIds handler))
    fun x => x matches .tick .. | .submit _).both service fun x => !(x matches .ran ..)

def samples (losses : Bool) (d : D) : List (Worker.In String Queue.Enqueued String Bool) :=
  d.1.1.ticks.head?.toList.map (.tick · 0) ++ d.1.1.keys.map .submit
    ++ Db.samples handler Worker.storePort false losses d.1.2 (Db.ownIds handler)
    ++ d.1.1.attempts.flatMap fun (id, lease) =>
      [.ran id lease (.answer true), .ran id lease (.answer false), .ran id lease .unknown]

abbrev W (claim_ms : Nat := 1000) := Lanes.World (worker claim_ms) D

abbrev WIn := Worker.In String Queue.Enqueued String Bool

def slots {c : Nat} (w : W c) : List (Idempotent.Slot Run String Bool) := w.driver.2.server.slots

/-- Every attempt the service may have had is of a run of a job, its work that job's, in every
database the store may hold, and a job that runs once is at that run: no effect is sent for a
transaction that did not commit. -/
def committedOnly {c : Nat} (w : W c) : Bool :=
  (slots w).all fun slot => w.driver.1.2.worlds.all fun world =>
    (jobsOf world.db).any fun j => slot.key.any fun run =>
      j.id == run.job && j.work == slot.request && (0 < j.every_ms || j.runs == run.number)

/-- No two effects the service may have had are under the key of one run of a job. -/
def onceEach {c : Nat} (w : W c) : Bool :=
  let keys := (slots w).filterMap (·.key)
  keys.eraseDups.length == keys.length

/-- A job done in some database the store may hold had an attempt the service took. -/
def doneTaken {c : Nat} (w : W c) : Bool :=
  w.driver.1.2.worlds.all fun world => (jobsOf world.db).all fun j =>
    j.status != .done || (slots w).any fun slot => slot.key == some j.run && slot.result == some true

def bounded {c : Nat} (w : W c) : Bool := (w.state.state ()).running.length ≤ (config).jobs.batch_max

def retried {c : Nat} : Check.Property (W c) :=
  .sometimes "a job is attempted again under its key" fun w =>
    w.driver.1.1.attempts.any fun (_, lease) => lease ≥ 3

/-- An answer the store recorded and did not count: its job's lease had moved on, by an earlier
record of the same answer or by a later claim. -/
def notCounted {c : Nat} : Check.Property (W c) :=
  .sometimes "an answer recorded again, or late, is not counted" fun w =>
    w.driver.1.2.worlds.any fun world => world.done.any fun (_, a) => a == .inr (.finished [false])

/-- A batch of two answers is on its way to the store, in some world. -/
def batchOfTwo {c : Nat} (w : W c) : Bool :=
  w.driver.1.2.worlds.any fun world => world.pending.any fun c =>
    match c.request with
    | .inr (.finish _ (_ :: _ :: _)) => true
    | _ => false

def check (ticks : List Int64) (keys : List String) (losses : Bool) (maxCrashes : Nat)
    (maxRestarts : Nat := 0) (claim_ms : Nat := 1000)
    (sometimes : List (Check.Property (W claim_ms)) := [retried]) :=
  Check.system (worker claim_ms)
    { env := { mayCrash := fun _ => true, mayRestart := true }
      driver := (world ticks keys).driver (samples losses)
      maxCrashes, maxRestarts }
    ([ .always "every attempt is of a job of every database the store may hold" committedOnly,
      .always "no two effects under the key of one run of a job" onceEach,
      .always "a job done had an attempt the service took" doneTaken,
      .always "no more attempts out than batch_max" bounded,
      .sometimes "a job is done" fun w => w.driver.1.2.worlds.any fun world =>
        (jobsOf world.db).any (·.status == .done) ] ++ sometimes)
    {}

set_option compiler.extract_closed false in
/-- Two jobs and one tick: both answers go to the store in one transaction, and both jobs are
done by it. -/
def batched (_ : Unit) := check [0] ["a", "b"] false 0 0 1000
  [ .sometimes "two answers are recorded in one transaction" batchOfTwo,
    .sometimes "both jobs are done" fun w => w.driver.1.2.worlds.any fun world =>
      (jobsOf world.db).length == 2 && (jobsOf world.db).all (·.status == .done) ]

set_option compiler.extract_closed false in
/-- A batch not answered by `claim_ms`, here 50, is written again at the next tick: two
transactions with its answer are on their way. -/
def late (_ : Unit) := check [0, 200] ["a"] false 0 0 50
  [ .sometimes "a batch not answered in time is written again" fun w =>
      w.driver.1.2.worlds.any fun world =>
        (world.pending.filter fun c => c.request matches .inr (.finish ..)).length == 2,
    notCounted ]

def report {sys : System wsig} {D : Type} (name : String)
    (r : Check.Report (Lanes.World sys D) (Event wsig)) : String :=
  match r.failure with
  | none => s!"{name}: PASS ({if r.ok then "complete" else "bounded"}, {r.states} states)"
  | some (.violated p t) =>
    s!"{name}: FAIL \"{p}\" after {t.steps.length} steps:\n" ++
      "\n".intercalate (t.steps.map fun (e, _) => "  " ++ Event.render e)
  | some (.unreached ps) => s!"{name}: FAIL never reached {ps}"
  | some (.deadlock _) => s!"{name}: FAIL deadlock"

/-! ## A claim keeps its place, and a failed batch is written again -/

/-- An outside, and what `note` makes of each input it allows, from what it remembered before. -/
def noting {σ : Signature} {D T : Type} [BEq T] (o : Outside σ D) (note : D → σ.In → List T) :
    Outside σ (D × List T) where
  init := (o.init, [])
  allow d x := (o.allow d.1 x).map fun d' => (d', d.2 ++ (note d.1 x).filter (!d.2.contains ·))
  observe d out := (o.observe d.1 out, d.2)

/-- The table with `jobs` jobs due, enqueued before either worker starts. -/
def start2 (jobs : Nat) : Db :=
  match ((List.range jobs).mapM fun n => queue.enqueue (Int64.ofNat n) s!"{n}" s!"{n}" 0).run start with
  | .ok (_, db) => db
  | .error _ => start

/-- One place, and a claim given up on at 50, before its lease runs out at 100. -/
def config1 : Worker.Config Bool :=
  { jobs := { batch_max := 1, attempts_max := 2, lease_ms := 100, backoff_ms := 10 }
    attempt_ms := 50, claim_ms := 50
    classify := fun ok => if ok then .ok else .retry "refused" }

abbrev worker1 : System wsig := Worker.system (Q := String) (A := Queue.Enqueued) (W := String) config1

instance : worker1.Inspect := {}

def handler1 : Handled := beside app (queue.handler config1.jobs)

/-- A job the store answered as claimed, under which lease, and the ticks still to come then. -/
abbrev Claimed := Int64 × Int64 × Nat

abbrev D1 := (Driver × Db.State (String ⊕ Req) (Queue.Enqueued ⊕ Ans String)) × List Claimed

def world1 (jobs : Nat) (ticks : List Int64) : Outside wsig D1 :=
  noting ((driver ticks []).both (Db.outside {} handler1 (start2 jobs) Worker.storePort)
      fun x => x matches .tick .. | .submit _)
    fun d x => match x with
      | .store ⟨_, .committed (.inr (.claimed (some j)))⟩ => [(j.id, j.lease, d.1.ticks.length)]
      | _ => []

def samples1 (d : D1) : List WIn :=
  d.1.1.ticks.head?.toList.map (.tick · 0) ++ Db.samples handler1 Worker.storePort false false d.1.2

abbrev W1 := Lanes.World worker1 D1

/-- A job the store answered as claimed is attempted, or the answer is on its way to the
worker: no committed claim is thrown away. -/
def claimsHeld (w : W1) : Bool :=
  w.driver.2.all fun (id, lease, _) =>
    w.driver.1.1.attempts.contains (id, lease)
      || w.state.outbox.any (fun
        | .run run lease' _ _ => run.job == id && lease' == lease
        | _ => false)
      || w.state.net.any fun e => match e.msg with
        | .store ⟨_, .committed (.inr (.claimed (some j)))⟩ => j.id == id && j.lease == lease
        | _ => false

def within1 (w : W1) : Bool := Worker.held (w.state.state ()) ≤ config1.jobs.batch_max

set_option compiler.extract_closed false in
/-- Two jobs and one place. The claim of the first is given up on at the tick at 60: before the
fix of `Worker.claimed` the worker listed again, claimed the second, and dropped whichever
answer came last. -/
def held (_ : Unit) := Check.system worker1 { driver := (world1 2 [0, 60]).driver samples1 }
  [ .always "a job the store answered as claimed is attempted" claimsHeld,
    .always "the places taken are within batch_max" within1,
    .sometimes "a claim given up on keeps its place: the tick lists nothing" fun w =>
      let s := w.state.state ()
      s.now_ms == 60 && s.claims.length == 1 && s.listing.isNone,
    .sometimes "a claim answered after it was given up on is attempted" fun w =>
      w.driver.2.any fun (id, lease, ticks) => ticks == 0 && w.driver.1.1.attempts.contains (id, lease) ]
  {}

abbrev DF := D × List Outcome

/-- The worker beside the store, with `jobs` jobs due at the start, and the service, noting the
answers of each batch the store failed. -/
def worldF (jobs : Nat) (ticks : List Int64) : Outside wsig DF :=
  noting (((driver ticks []).both (Db.outside {} handler (start2 jobs) Worker.storePort)
    fun x => x matches .tick .. | .submit _).both service fun x => !(x matches .ran ..)) fun d x => match x with
    | .store ⟨id, .failed _⟩ => d.1.2.worlds.flatMap fun world => world.pending.flatMap fun c =>
      match c.request with
      | .inr (.finish _ outcomes) => if c.id == id then outcomes else []
      | _ => []
    | _ => []

/-- The store may fail any call not taken effect; an attempt is answered `true`. -/
def samplesF (d : DF) : List WIn :=
  d.1.1.1.ticks.head?.toList.map (.tick · 0) ++ Db.samples handler Worker.storePort true false d.1.1.2
    ++ d.1.1.1.attempts.map fun (id, lease) => .ran id lease (.answer true)

abbrev WF := Lanes.World (worker 1000) DF

/-- An answer of a batch the store failed is still the worker's to write, or the failure is on
its way to the worker, or the job's lease has moved on in every database the store may hold. -/
def failedKept (w : WF) : Bool :=
  let s := w.state.state ()
  w.driver.2.all fun o =>
    s.answers.contains o || s.sent.contains o
      || w.state.net.any (fun e => e.msg matches .store ⟨_, .failed _⟩)
      || w.driver.1.1.2.worlds.all fun world =>
        (jobsOf world.db).any fun j => j.id == o.id && j.lease != o.lease

/-- A batch the store failed is on its way again. -/
def writtenAgain (w : WF) : Bool :=
  w.driver.2.any fun o => w.driver.1.1.2.worlds.any fun world => world.pending.any fun c =>
    match c.request with
    | .inr (.finish _ outcomes) => outcomes.contains o
    | _ => false

set_option compiler.extract_closed false in
def failed (_ : Unit) := Check.system (worker 1000) { driver := (worldF 1 [0, 50]).driver samplesF }
  [ .always "an answer of a batch the store failed is not lost" failedKept,
    .sometimes "a batch the store failed is written again" writtenAgain,
    .sometimes "a job whose batch failed is done" fun w =>
      !w.driver.2.isEmpty && w.driver.1.1.2.worlds.any fun world =>
        (jobsOf world.db).any (·.status == .done) ]
  {}

/-! ## A schedule runs again, under another key -/

/-- The table with one job that runs again 5 after each success. -/
def startSchedule : Db :=
  match (queue.enqueue 0 "sweep" "sweep" 0 (every_ms := 5)).run start with
  | .ok (_, db) => db
  | .error _ => start

def worldSchedule (ticks : List Int64) : Outside wsig D :=
  ((driver ticks []).both (Db.outside {} handler startSchedule Worker.storePort)
    fun x => x matches .tick .. | .submit _).both service fun x => !(x matches .ran ..)

/-- Whether the service took an attempt of the schedule's run `number`. -/
def tookRun (w : W) (number : Int64) : Bool :=
  (slots w).any fun slot => slot.key == some ⟨0, number⟩ && slot.result == some true

def scheduleProps : List (Check.Property W) :=
  [ .always "every attempt is of a job of every database the store may hold" committedOnly,
    .always "no two effects under the key of one run of a job" onceEach,
    .always "a run is attempted only once the run before it took effect" fun w =>
      (slots w).all fun slot => slot.key.all fun run => run.number == 0 || tookRun w (run.number - 1),
    .always "a job's run number is counted by its database: the run before it took effect" fun w =>
      w.driver.1.2.worlds.all fun world => (jobsOf world.db).all fun j =>
        j.runs == 0 || tookRun w (j.runs - 1),
    .sometimes "the schedule takes effect at its first run and again at its second" fun w =>
      tookRun w 0 && tookRun w 1,
    .sometimes "a run refused is attempted again under its key" fun w =>
      (slots w).any fun slot => slot.key == some ⟨0, 0⟩ && slot.result == some false ]

set_option compiler.extract_closed false in
/-- A schedule beside a service that honours keys, answers lost and attempts refused or not
answered, with no crash: each run takes effect at most once, and the second run takes effect
after the first. It reaches 63,424 states; the bound turns a worker whose state space has no end
into a failure, not a run that hangs. -/
def scheduledNoCrash (_ : Unit) :=
  Check.system (worker 1000) { driver := (worldSchedule [0, 10, 20]).driver (samples true) } scheduleProps
    { maxStates := 100000 }

set_option compiler.extract_closed false in
/-- The same with a crash of the worker and a restart of the process, and no answer of the store
lost. A crash loses the answer the worker holds, and the run is attempted again, under its key,
once its lease has run out. -/
def scheduledCrashNoLoss (_ : Unit) :=
  Check.system (worker 1000)
    { env := { mayCrash := fun _ => true, mayRestart := true }
      driver := (worldSchedule [0, 200]).driver (samples false)
      maxCrashes := 1, maxRestarts := 1 }
    (scheduleProps ++
      [ .sometimes "after a crash a run is attempted again under its key, which the service took once" fun w =>
          w.crashes == 1 && w.driver.1.1.attempts.contains (0, 2)
            && (slots w).all (fun slot => slot.key == some ⟨0, 0⟩) && tookRun w 0,
        .sometimes "the second run takes effect after a crash" fun w => w.crashes == 1 && tookRun w 1 ])
    {}

set_option compiler.extract_closed false in
def placeTests (_ : Unit) : List (String × Bool) :=
  let held := held ()
  let failed := failed ()
  let scheduledNoCrash := scheduledNoCrash ()
  let scheduledCrashNoLoss := scheduledCrashNoLoss ()
  [ (s!"worker: a claim holds its place until it is answered, and every job the store answered "
        ++ s!"as claimed is attempted ({held.states} states)",
      held.ok && held.witnesses.length == 2),
    (s!"worker: a batch of answers the store failed is kept and written again "
        ++ s!"({failed.states} states)",
      failed.ok && failed.witnesses.length == 2),
    (s!"worker: a schedule takes effect once at each run, its second run under another key, "
        ++ s!"with answers lost and no crash ({scheduledNoCrash.states} states)",
      scheduledNoCrash.ok && scheduledNoCrash.witnesses.length == 2),
    (s!"worker: the same with a crash and a restart and no answer lost: a run attempted again "
        ++ s!"after a crash is under its key ({scheduledCrashNoLoss.states} states)",
      scheduledCrashNoLoss.ok && scheduledCrashNoLoss.witnesses.length == 4) ]

/-! ## Two workers on one table

Two workers beside one store, as two instances of an application are. Each has room for one job,
lists the jobs due and claims one. With one salt both choose the same job of a listing, so their
claims collide; with two they choose different jobs. -/

def config2 : Worker.Config Bool :=
  { jobs := { batch_max := 1, attempts_max := 2, lease_ms := 100, backoff_ms := 10 }
    attempt_ms := 50, claim_ms := 50, spread := 2
    classify := fun ok => if ok then .ok else .retry "refused" }

abbrev worker2 : System wsig := Worker.system (Q := String) (A := Queue.Enqueued) (W := String) config2

instance : worker2.Inspect := {}

abbrev wsig2 := joinSig wsig wsig

abbrev workers : System wsig2 := System.join worker2 worker2

instance : wsig2.Inspect := .join
instance : workers.Inspect := .join

def handler2 : Handled := beside app (queue.handler config2.jobs)

/-- The store as two workers see it: the left one's calls are the even ones. -/
def port2 : Db.Port wsig2 (String ⊕ Req) (Queue.Enqueued ⊕ Ans String) where
  call
    | .inl (.store c) => some ⟨2 * c.id, c.request⟩
    | .inr (.store c) => some ⟨2 * c.id + 1, c.request⟩
    | _ => none
  reply r := if r.id % 2 = 0 then .inl (.store ⟨r.id / 2, r.result⟩) else .inr (.store ⟨r.id / 2, r.result⟩)
  replied
    | .inl (.store r) => some ⟨2 * r.id, r.result⟩
    | .inr (.store r) => some ⟨2 * r.id + 1, r.result⟩
    | _ => none

/-- Each worker's clock and salt, the attempts each made, and those not yet answered. -/
structure Driver2 where
  left : List Int64
  right : List Int64
  salts : Nat × Nat
  attempts : List (Bool × Int64 × Int64) := []
  unanswered : List (Bool × Int64 × Int64) := []
  deriving DecidableEq, Hashable

instance : BEq Driver2 := instBEqOfDecidableEq

def Driver2.ran (d : Driver2) (side : Bool) (id lease : Int64) : Driver2 :=
  if (side, id, lease) ∈ d.attempts then d
  else { d with attempts := d.attempts ++ [(side, id, lease)], unanswered := d.unanswered ++ [(side, id, lease)] }

def Driver2.answered (d : Driver2) (side : Bool) (id lease : Int64) : Option Driver2 :=
  if (side, id, lease) ∈ d.unanswered then some { d with unanswered := d.unanswered.erase (side, id, lease) }
  else none

def driver2 (left right : List Int64) (salts : Nat × Nat) : Outside wsig2 Driver2 where
  init := { left, right, salts }
  allow d
    | .inl (.tick t salt) =>
      if d.left.head? = some t ∧ salt = d.salts.1 then some { d with left := d.left.tail } else none
    | .inr (.tick t salt) =>
      if d.right.head? = some t ∧ salt = d.salts.2 then some { d with right := d.right.tail } else none
    | .inl (.ran id lease _) => d.answered false id lease
    | .inr (.ran id lease _) => d.answered true id lease
    | _ => none
  observe d
    | .inl (.run run lease _ _) => d.ran false run.job lease
    | .inr (.run run lease _ _) => d.ran true run.job lease
    | _ => d

abbrev D2 := Driver2 × Db.State (String ⊕ Req) (Queue.Enqueued ⊕ Ans String)

def world2 (jobs : Nat) (left right : List Int64) (salts : Nat × Nat) : Outside wsig2 D2 :=
  (driver2 left right salts).both (Db.outside {} handler2 (start2 jobs) port2)
    fun x => !(x matches .inl (.store _) | .inr (.store _))

def samples2 (d : D2) : List (WIn ⊕ WIn) :=
  d.1.left.head?.toList.map (fun t => .inl (.tick t d.1.salts.1))
    ++ d.1.right.head?.toList.map (fun t => .inr (.tick t d.1.salts.2))
    ++ Db.samples handler2 port2 false false d.2
    ++ d.1.unanswered.map fun (side, id, lease) =>
      if side then .inr (.ran id lease (.answer true)) else .inl (.ran id lease (.answer true))

abbrev W2 := Lanes.World workers D2

/-- No attempt, a job under one lease, is made by both workers. -/
def oneWorkerEach (w : W2) : Bool :=
  w.driver.1.attempts.all fun (side, id, lease) => !w.driver.1.attempts.contains (!side, id, lease)

/-- Every attempt is of a job, under a lease no later than the job's, in every database the
store may hold. -/
def attemptsHeld (w : W2) : Bool :=
  w.driver.1.attempts.all fun (_, id, lease) => w.driver.2.worlds.all fun world =>
    (jobsOf world.db).any fun j => j.id == id && lease ≤ j.lease

/-- A claim answered no job: the job listed was no longer due. -/
def claimedNone (w : W2) : Bool :=
  w.driver.2.worlds.any fun world => world.done.any fun (_, a) => a == .inr (.claimed none)

def bothRan (w : W2) : Bool :=
  w.driver.1.attempts.any (·.1) && w.driver.1.attempts.any (!·.1)

def allDone (w : W2) : Bool :=
  w.driver.2.worlds.any fun world => (jobsOf world.db).all (·.status == .done)

def check2 (jobs : Nat) (left right : List Int64) (salts : Nat × Nat)
    (properties : List (Check.Property W2)) :=
  Check.system workers
    { driver := (world2 jobs left right salts).driver samples2 }
    ([ .always "no attempt is made by both workers" oneWorkerEach,
       .always "every attempt is of a job of every database the store may hold" attemptsHeld ]
      ++ properties)
    {}

set_option compiler.extract_closed false in
def collide (_ : Unit) := check2 2 [0] [0] (0, 0)
  [ .sometimes "a claim finds its job taken by the other worker" claimedNone,
    .sometimes "each worker makes an attempt" bothRan,
    .sometimes "every job is done" allDone ]

set_option compiler.extract_closed false in
def apart (_ : Unit) := check2 2 [0] [0] (0, 1)
  [ .always "no claim finds its job taken" (!claimedNone ·),
    .sometimes "each worker makes an attempt" bothRan,
    .sometimes "every job is done" allDone ]

set_option compiler.extract_closed false in
def again (_ : Unit) := check2 1 [0] [200] (0, 0)
  [ .sometimes "a job is attempted by the other worker once its lease has run out" fun w =>
      w.driver.1.attempts.any fun (side, id, lease) =>
        lease == 2 && w.driver.1.attempts.contains (!side, id, 1) ]

set_option compiler.extract_closed false in
def twoWorkerTests (_ : Unit) : List (String × Bool) :=
  let collide := collide ()
  let apart := apart ()
  let again := again ()
  [ (s!"two workers: with one salt their claims collide and no attempt is made by both "
        ++ s!"({collide.states} states)",
      collide.ok && collide.witnesses.length == 3),
    (s!"two workers: with two salts each claims another job and no claim finds its job taken "
        ++ s!"({apart.states} states)",
      apart.ok && apart.witnesses.length == 2),
    (s!"two workers: a job whose lease ran out is attempted again, under a new lease "
        ++ s!"({again.states} states)",
      again.ok && again.witnesses.length == 1) ]

/-! ## Beside an SMTP relay, which takes no key

The worker sending email from an outbox through SMTP, in the email model (`Smtp.Answer.modelled`,
through `Worker.callPort`), in which every send is an effect of its own. With one attempt per
job, no message is sent twice, with a crash, a restart and lost answers, and a job whose attempt
had no answer is failed. With two, a message whose answer was lost may be sent twice. -/

abbrev msig := Worker.sig String Queue.Enqueued String Smtp.Answer

instance : msig.Inspect := {}

def mailConfig (attempts : Nat) : Worker.Config Smtp.Answer :=
  { jobs := { batch_max := 2, attempts_max := attempts, lease_ms := 100, backoff_ms := 10 }
    attempt_ms := 50, claim_ms := 1000, classify := Smtp.classify }

abbrev mailer (attempts : Nat) : System msig :=
  Worker.system (Q := String) (A := Queue.Enqueued) (W := String) (mailConfig attempts)

instance (attempts : Nat) : (mailer attempts).Inspect := {}

def mailHandler (attempts : Nat) : Handled := beside app (queue.handler (mailConfig attempts).jobs)

abbrev Relay := Rpc.State (Effects.Model Empty Smtp.Ref Email.Status String)

abbrev MD := (Driver × Db.State (String ⊕ Req) (Queue.Enqueued ⊕ Ans String)) × Relay

instance : BEq Relay := instBEqOfDecidableEq

def mailWorld (attempts : Nat) (ticks : List Int64) (keys : List String) : Outside msig MD :=
  ((driver ticks keys).both (Db.outside {} (mailHandler attempts) start Worker.storePort)
    fun x => x matches .tick .. | .submit _).both
      ((Worker.callPort (W := String) id).outside Smtp.Answer.modelled)
    fun x => !(x matches .ran ..)

def mailSamples (attempts : Nat) (losses : Bool) (d : MD) :
    List (Worker.In String Queue.Enqueued String Smtp.Answer) :=
  d.1.1.ticks.head?.toList.map (.tick · 0) ++ d.1.1.keys.map .submit
    ++ Db.samples (mailHandler attempts) Worker.storePort false losses d.1.2
    ++ d.1.1.attempts.flatMap fun (id, lease) =>
      [.ran id lease (.answer (.sent ⟨250, []⟩)),
        .ran id lease (.answer (.failed (.tls "reset"))),
        .ran id lease (.answer (.uncertain "no reply to the end")), .ran id lease .unknown]

/-- The messages the relay may have sent, one for each send. -/
def sends (w : Lanes.World (mailer n) MD) : List String :=
  w.driver.2.server.slots.map (·.request)

def failedIn (w : Lanes.World (mailer n) MD) : Bool :=
  w.driver.1.2.worlds.any fun world => (jobsOf world.db).any (·.status == .failed)

def mailCheck (attempts : Nat) (losses : Bool) (maxCrashes : Nat) (maxRestarts : Nat)
    (properties : List (Check.Property (Lanes.World (mailer attempts) MD))) :=
  Check.system (mailer attempts)
    { env := { mayCrash := fun _ => true, mayRestart := true }
      driver := (mailWorld attempts [0, 200] ["a"]).driver (mailSamples attempts losses)
      maxCrashes, maxRestarts }
    properties {}

set_option compiler.extract_closed false in
def mailTests (_ : Unit) : List (String × Bool) :=
  let onceProps : List (Check.Property (Lanes.World (mailer 1) MD)) :=
    [ .always "no message sent twice" fun w => (sends w).length ≤ 1,
      .sometimes "a job is done" fun w => w.driver.1.2.worlds.any fun world =>
        (jobsOf world.db).any (·.status == .done),
      .sometimes "a job failed: its attempt had no answer" failedIn ]
  let crashed := mailCheck 1 false 1 1 onceProps
  let lost := mailCheck 1 true 0 0 onceProps
  let twice := mailCheck 2 false 0 0
    [ .sometimes "a message sent twice" fun w => (sends w).length == 2 ]
  [ (s!"worker beside smtp: with one attempt a job's message is sent at most once, with a crash "
        ++ s!"and a restart, and a job not answered is failed ({crashed.states} states)",
      crashed.ok && crashed.witnesses.length == 2),
    (s!"worker beside smtp: the same when the store loses answers and lost commits take effect "
        ++ s!"late ({lost.states} states)",
      lost.ok && lost.witnesses.length == 2),
    (s!"worker beside smtp: with two attempts a message whose answer was lost may be sent twice "
        ++ s!"({twice.states} states)",
      twice.ok && twice.witnesses.length == 1) ]

/-! ## One step at a time -/

/-- The worker stepped on `inputs` from `s`: its state and the effects of the last step. -/
def stepAll (cfg : Worker.Config Bool) (s : Worker.State) (inputs : List WIn) :
    Worker.State × List (Worker.Eff String Queue.Enqueued String Bool) :=
  inputs.foldl (fun (s, _) i => Worker.step cfg s i) (s, [])

/-- The calls to the store among `effects`. -/
def storeCalls (effects : List (Worker.Eff String Queue.Enqueued String Bool)) : List (Db.Call (String ⊕ Req)) :=
  effects.filterMap fun
    | .emit (.store c) => some c
    | _ => none

def listings (effects : List (Worker.Eff String Queue.Enqueued String Bool)) : Nat :=
  (storeCalls effects).countP (·.request matches .inr (.due ..))

def jobOf (id : Int64) : Job String :=
  { id, key := "k", work := "w", due_ms := 0, status := .pending, attempts := 1, lease := 1 }

def stepTests : List (String × Bool) :=
  let c := config
  let answer (id : Nat) (a : Ans String) : WIn := .store ⟨id, .committed (.inr a)⟩
  let roomless : Worker.State := { claims := [(0, 0), (1, 0)], listed := [7] }
  let (afterFull, _) := stepAll c roomless [answer 0 (.claimed (some (jobOf 5)))]
  [ ("worker step: each call to the store has a number of its own",
      (storeCalls (stepAll c {} [.submit "a"]).2).map (·.id) == [Worker.callNumber 0 0]
        && (storeCalls (stepAll c {} [.submit "a", .submit "b"]).2).map (·.id) == [Worker.callNumber 0 1]),
    ("worker step: a reply to a call of the process before a restart answers no call of the process "
      ++ "after it, which drew another salt, and a crash keeps the salt",
      let stale := (storeCalls (stepAll c {} [.tick 0 1]).2).map (·.id)
      let (after, _) := stepAll c {} [.tick 0 2]
      let (s, _) := stepAll c after (stale.map fun id => answer id (.due [5]))
      let crashed := ((Worker.actor (Q := String) (A := Queue.Enqueued) (W := String) c).recover
        { salt := some 3, nextCall := 2 }).1
      stale == [Worker.callNumber 1 0] && s.listing.isSome && s.claims.isEmpty
        && crashed.callId == Worker.callNumber 3 2),
    ("worker step: an attempt answer arriving after a restart before the first tick waits for the tick, "
      ++ "and flushes under its salt",
      let (held, before) := stepAll c {} [.ran 1 1 (.answer true)]
      let (_, flushed) := stepAll c held [.tick 10 2]
      (storeCalls before).isEmpty
        && ((storeCalls flushed).filter (·.request matches .inr (.finish ..))).map (·.id)
          == [Worker.callNumber 2 0]),
    ("worker step: a listing not answered in `claim_ms` is given up on at `claim_ms`, not before",
      listings (stepAll c {} [.tick 0 0]).2 == 1
        && listings (stepAll c {} [.tick 0 0, .tick 999 0]).2 == 0
        && listings (stepAll c {} [.tick 0 0, .tick 1000 0]).2 == 1),
    ("worker step: a listing that failed is over, and the next tick lists again",
      listings (stepAll c {} [.tick 0 0, .store ⟨Worker.callNumber 0 0, .failed .unavailable⟩, .tick 1 0]).2 == 1),
    ("worker step: `finish_max` answers are a batch, written while an attempt is still out",
      let one : Worker.Config Bool := { c with finish_max := 1 }
      let busy : Worker.State := { salt := some 0, running := [⟨1, 1, 0⟩, ⟨2, 1, 0⟩] }
      (storeCalls (stepAll one busy [.ran 1 1 (.answer true)]).2).any
        (·.request matches .inr (.finish ..))),
    ("worker step: a batch recorded is over: its answers leave, and its place is free",
      let out : Worker.State := { finish := some (0, 0), sent := [⟨1, 1, .ok⟩], nextCall := 1 }
      let (s, _) := stepAll c out [answer 0 (.finished [true])]
      s.finish.isNone && s.sent.isEmpty),
    ("worker step: a batch is tried again after a conflict, an unavailable store or no answer, never after it committed, aborted or met an error",
      let again (r : Db.Result (Queue.Enqueued ⊕ Ans String)) : Bool := Lanes.Db.Worker.again r
      again (.failed .conflict) && again (.failed .unavailable) && again .unknown
        && !again (.committed (.inr (.claimed none))) && !again (.failed (.aborted "no"))
        && !again (.failed (.error "23505"))),
    ("worker step: a job chosen when there is no room is dropped, not claimed later",
      afterFull.listed.isEmpty
        && (storeCalls (stepAll c afterFull [answer 1 (.claimed none)]).2).isEmpty) ]

set_option compiler.extract_closed false in
def tests (_ : Unit) : List (String × Bool) :=
  let batched := batched ()
  let late := late ()
  let plain := check [0, 200] ["a"] false 1 1
  let lost := check [0, 200] ["a"] true 0 0 1000 [retried, notCounted]
  transactionTests ++ mailTests () ++ twoWorkerTests () ++ placeTests () ++ stepTests ++
  [ (s!"worker: only jobs that committed are attempted, each under its key once at the service, "
        ++ s!"a job done was taken; with a crash and a restart ({plain.states} states)",
      plain.ok && plain.witnesses.length == 2),
    (s!"worker: the same when the store loses answers and lost commits take effect late, and a "
        ++ s!"batch whose result is unknown is written again ({lost.states} states)",
      lost.ok && lost.witnesses.length == 3),
    (s!"worker: the answers of two attempts are recorded in one transaction ({batched.states} states)",
      batched.ok && batched.witnesses.length == 3),
    (s!"worker: a batch not answered in time is written again, and the second record is not "
        ++ s!"counted ({late.states} states)",
      late.ok && late.witnesses.length == 3) ]

/-! ## An attempt over HTTP -/

open Std.Async Lanes.Postgres

/-- `Jobs.http` against a local service: the run's key after its name, or the key the
application names with the run's number after the first run, in place of any the call carries;
and the attempt's deadline or the client's timeout, whichever is shorter. -/
def overHttp : Async (List (String × Bool)) := do
  let keys ← IO.mkRef ([] : List (List String))
  let (server, port) ← Checks.Fake.serve fun r => do
    keys.modify (· ++ [(r.headers.filter (·.1 == "idempotency-key")).map (·.2)])
    if r.target == "/slow" then return none
    return some (Checks.Fake.text 200 "ok")
  let call (path : String) (key : Option String := none) : Http.Client.Call :=
    { host := "127.0.0.1", port
      request := { method := .post, path := [path]
                   headers := (key.map fun k => [("idempotency-key", k)]).getD [] } }
  let attempt := Jobs.http { timeout_ms := 5000 } outbox
  let answered ← attempt ⟨7, 0⟩ 1000 (call "send")
  let named (c : Http.Client.Call) : Option KeyName :=
    (Http.headerValue? c.request.headers "idempotency-key").bind KeyName.of?
  let naming := Jobs.http { timeout_ms := 5000 } outbox (named := named)
  let own ← naming ⟨9, 0⟩ 1000 (call "send" "charge-3")
  let start ← IO.monoMsNow
  let slow ← attempt ⟨8, 2⟩ 200 (call "slow")
  let took := (← IO.monoMsNow) - start
  let replaced ← attempt ⟨9, 0⟩ 1000 (call "send" "charge-3")
  let later ← naming ⟨9, 2⟩ 1000 (call "send" "charge-3")
  let start ← IO.monoMsNow
  let impatient ← (Jobs.http { timeout_ms := 200 } outbox (header := "Idempotency-Key")) ⟨10, 0⟩ 5000
    (call "slow")
  let tookShort := (← IO.monoMsNow) - start
  server.close
  let seen ← keys.get
  return [
    ("jobs http: an attempt carries its run's key; a key the application names is sent at the first run, and with the run's number later; one in the call's header that it does not name is replaced",
      answered.any (·.status == 200) && own.any (·.status == 200) && later.any (·.status == 200)
        && replaced.any (·.status == 200)
        && seen == [["outbox:7:0"], ["charge-3"], ["outbox:8:2"], ["outbox:9:0"], ["charge-3:2"], ["outbox:10:0"]]),
    ("jobs http: an attempt with no answer is none at its deadline, not the client's longer timeout",
      slow.isNone && took < 1000),
    ("jobs http: and at the client's timeout, when it is the shorter",
      impatient.isNone && tookShort < 1000) ]

/-! ## On PostgreSQL -/

def liveQueue : Queue String := { name := "lanes_outbox", payload }

def liveConfig : Worker.Config Bool :=
  { jobs := { batch_max := 4, attempts_max := 3, lease_ms := 2000, backoff_ms := 10 }
    attempt_ms := 1000, claim_ms := 1000
    classify := fun ok => if ok then .ok else .retry "refused" }

/-- A system that asks the store and reports each result with the id it came back under. -/
inductive AskIn where
  | ask (c : Db.Call Nat)
  | answer (r : Db.Reply Nat)
  deriving DecidableEq, Repr, Hashable

inductive AskOut where
  | call (c : Db.Call Nat)
  | done (r : Db.Reply Nat)
  deriving DecidableEq, Repr, Hashable

abbrev askSig : Signature where
  Id := Unit
  Msg _ := AskIn
  In := AskIn
  Out := AskOut

abbrev asker : System askSig where
  State _ := Unit
  actor _ :=
    { init := ()
      step := fun s msg =>
        match msg with
        | .ask c => (s, [.emit (.call c)])
        | .answer r => (s, [.emit (.done r)]) }
  accept x := ⟨(), x⟩

instance : askSig.Inspect := {}
instance : asker.Inspect := {}

def askPort : Db.Port askSig Nat Nat where
  call | .call c => some c | .done _ => none
  reply r := .answer r
  replied | .answer r => some r | .ask _ => none

def tens : Db.Program Nat Nat := { schema := [], handler := { txn := fun n => .pure (10 * n) } }

/-- Calls through `Calls.handler`, each answered `10 n` for request `n`: every result comes back
under its own call's id. -/
def underIds (pool : Pool) : Async (List (String × Bool)) := do
  let .ok calls ← Db.Store.start ({ pool } : Database) tens
    | return [("jobs worker on postgres: a program with no table starts", false)]
  let done ← IO.mkRef ([] : List (Db.Reply Nat))
  let rt ← Cores.Runtime.startWith asker {} fun input out => do
    calls.handler askPort input out
    if let .done r := out then done.modify (· ++ [r])
  for n in [0:3] do rt.input (.ask ⟨n, n + 1⟩)
  let _ ← Checks.Fake.waitFor 5000 do return (← done.get).length ≥ 3
  rt.stop
  let replies ← done.get
  return [("jobs worker on postgres: the store's adapter hands each result back under its call's id",
    replies.length == 3 && replies.all fun r => r.result == .committed (10 * (r.id + 1)))]

def liveIds : Sql.Sequence := { name := "lanes_outbox_ids" }

/-- The application's enqueue, under an id of the sequence, beside the worker's transactions. -/
def liveHandler : Handler (String ⊕ Req) (Queue.Enqueued ⊕ Ans String) :=
  beside { ids := 1, txnAt := fun c key =>
      liveQueue.enqueue (c.id 0) key key 0 (every_ms := if key == "sweep" then 100 else 0) }
    (liveQueue.handler liveConfig.jobs)

def liveProgram : Db.Program (String ⊕ Req) (Queue.Enqueued ⊕ Ans String) :=
  { schema := [liveQueue.table], handler := liveHandler
    queries := besideQueries (fun _ => none) (liveQueue.queries liveConfig.jobs) }

/-- The worker on a real PostgreSQL, when `LANES_POSTGRES` names one: three effects written by
the application, one of them twice under one key, a service that refuses the first attempt
at one of them, and a job that runs again every 100 ms. -/
def onPostgres : IO (List (String × Bool)) := do
  let some (host, port) ← Tests.PostgresLive.server
    | return ← Lanes.Testing.skip "jobs worker on postgres" .postgres
  let cfg := Tests.PostgresLive.config host port "lanes_trust" none
  let .ok s ← (connect cfg).block | return [("jobs worker on postgres: connects", false)]
  discard <| (s.exec (.statement { sql := "DROP TABLE IF EXISTS lanes_outbox" })).block
  discard <| (s.exec (.statement { sql := "CREATE TABLE lanes_outbox (id bigint PRIMARY KEY)" })).block
  let differs ← (Typed.prepare cfg [liveQueue.table] []).block
  for sql in ["DROP TABLE lanes_outbox", s!"DROP SEQUENCE IF EXISTS {Sql.quote liveIds.name}"] do
    discard <| (s.exec (.statement { sql })).block
  let errors ← (Typed.create s [liveQueue.table] [liveIds]).block
  (s.close).block
  unless errors.isEmpty do return [(s!"jobs worker on postgres: the table is created: {errors}", false)]
  let agrees ← (Typed.prepare cfg [liveQueue.table] [] [liveIds]).block
  let otherBlock ← (Typed.prepare cfg [liveQueue.table] [] [{ liveIds with block := 8 }]).block
  let noSequence ← (Typed.prepare cfg [liveQueue.table] [] [{ name := "lanes_no_such_ids" }]).block
  let pool ← Pool.new cfg
  let ids ← (underIds pool).block
  let db : Database := { pool, source := some (← Typed.Source.new liveIds) }
  let .ok store ← (Db.Store.start db liveProgram).block
    | return [("jobs worker on postgres: the program starts on the database", false)]
  let reader : Typed.Driver Unit (List (Job String)) :=
    { pool, handler := { txn := fun _ => liveQueue.rows.scan { table := liveQueue.table, limit := 100 } } }
  let mut enqueued := []
  for key in ["a", "b", "flaky", "a"] do
    enqueued := enqueued ++ [← (store.call (.inl key)).block]
  discard <| (store.call (.inl "sweep")).block
  let performed ← IO.mkRef ([] : List (Run × String))
  let deadlines ← IO.mkRef ([] : List Nat)
  let perform (run : Run) (deadline_ms : Nat) (work : String) : Async (Option Bool) := do
    deadlines.modify (· ++ [deadline_ms])
    let seen ← performed.modifyGet fun l => ((l.countP (·.2 == work)), l ++ [(run, work)])
    return some (work != "flaky" || seen ≥ 1)
  let worker ← (Db.Worker.start liveConfig liveQueue store rfl perform (poll_ms := 50)).block
  let mut jobs := []
  for _ in [0:100] do
    if let .committed js ← (reader.call ()).block then
      jobs := js.filter (·.every_ms == 0)
      let swept := (← performed.get).any fun (run, work) => work == "sweep" && run.number == 1
      if jobs.length == 3 && jobs.all (·.status == .done) && swept then break
    IO.sleep 50
  (worker.stop).block
  let sweeps := (← performed.get).filter (·.2 == "sweep")
  let seen := (← performed.get).filter (·.2 != "sweep")
  let given ← deadlines.get
  let idOf (key : String) : Option Int64 := (jobs.find? (·.key == key)).map (·.id)
  return [
    ("jobs worker on postgres: prepare refuses a table that differs from the one declared",
      !differs.isEmpty && agrees.isEmpty),
    ("jobs worker on postgres: prepare refuses a sequence of another increment, and one that is not there",
      otherBlock.length == 1 && noSequence.length == 1),
    ("jobs worker on postgres: a key enqueued twice is one job",
      enqueued.getLast? == some (.committed (.inl (.already 1))) && jobs.length == 3),
    ("jobs worker on postgres: every job is done", jobs.all (·.status == .done)),
    ("jobs worker on postgres: each attempt is under its job's first run, with its work",
      seen.all fun (run, work) => idOf work == some run.job && run.number == 0),
    ("jobs worker on postgres: a refused attempt is made again, under the same key",
      seen.countP (·.2 == "flaky") == 2 && seen.length == 4),
    ("jobs worker on postgres: a schedule's second run is another run of its job, and no run is attempted twice",
      (sweeps.map (·.1.number)).take 2 == [0, 1] && (sweeps.map (·.1)).eraseDups.length == sweeps.length
        && (sweeps.map (·.1.job)).eraseDups.length == 1),
    ("jobs worker on postgres: each attempt is given the attempt's deadline",
      !given.isEmpty && given.all (· == liveConfig.attempt_ms)) ] ++ ids

def live : IO (List (String × Bool)) := do
  return (← overHttp.block) ++ (← onPostgres)

end Tests.Worker
