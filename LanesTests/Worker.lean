/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lanes
import Lanes.Check
import Lanes.Services.Postgres
import LanesTests.PostgresLive
import LanesTests.Fake
import Lanes.Testing.Unstored
import LanesTests.Standalone

/-! The jobs transactions on small tables, an attempt over HTTP (`Jobs.http`), and the lease worker on the memory store and on PostgreSQL. -/

namespace LanesTests.Worker

open Lanes Lanes.Db Lanes.Db.Jobs

def payload : Payload String := .text

abbrev JDb := LanesTests.Standalone.JobsDb "outbox"
def jRef : TableRef JDb Int64 JobRow := LanesTests.Standalone.jobsRef "outbox"
def queue : Queue JDb String := { ref := jRef, payload }

def start : JDb := ∅

def jobsOf (db : JDb) : List (Job String) := db.jobs.rows.filterMap queue.decodeJobRow

/-! ## The `DbM` transactions -/

def natPayload : Payload Nat := .nat

def claimDue (cfg : Jobs.Config) (now_ms : Int64) (limit : Nat) : TxnM JDb String (List (Job String)) := do
  let ids ← queue.listDue now_ms limit
  return (← ids.mapM (queue.claim cfg (fun _ => pure ()) · now_ms)).filterMap id

def outbox : KeyName := ⟨"outbox", by decide⟩

def runTxn0 {α : Type} (t : TxnM JDb String α) (db : JDb := start) (m : Moment := {}) :
    Except String (α × JDb) :=
  (t.run m (fun i => Int64.ofNat i) 0 db).map fun (a, db', _) => (a, db')

structure OnceJobsDb where
  jobs : TableMap Int64 JobRow := TableMap.empty
  keys : TableMap String IdempotencyKeys.Entry := TableMap.empty
  deriving DecidableEq, Repr

instance : DbState OnceJobsDb := .vacuous _

def onceJobsRef : TableRef OnceJobsDb Int64 JobRow where
  codec := jRef.codec
  getMap := (·.jobs)
  setMap db m := { db with jobs := m }
  get_set _ _ := rfl
  set_get _ := rfl
  set_set _ _ _ := rfl
  stores_get _ _ h := h.elim
  stores_set _ _ _ _ h _ _ _ := h.elim

def onceQueue : Queue OnceJobsDb String := { ref := onceJobsRef, payload }

def enq (jobId : Int64) (key work : String) (due_ms : Int64) (every_ms : Int64 := 0)
    (created_at_ms : Int64 := 0) : TxnM JDb String Queue.Enqueued :=
  queue.enqueueWithId { id := jobId, key, work, due_ms, every_ms, created_at_ms } reprStr

def transactionTests : List (String × Bool) :=
  let cfg : Jobs.Config := { batch_max := 2, attempts_max := 2, lease_ms := 100 }
  let enqueued := runTxn0 (do
    let a ← enq 0 "a" "mail a" 10
    let b ← enq 1 "b" "mail b" 5
    let c ← enq 2 "a" "mail again" 1
    pure [a, b, c])
  let claimed := runTxn0 (do
    let _ ← enq 0 "a" "mail a" 10
    let _ ← enq 1 "b" "mail b" 5
    let _ ← enq 2 "c" "mail c" 50
    let first ← claimDue cfg 20 10
    let ok ← queue.finishWith cfg (fun _ => pure ()) 1 1 21 .ok
    let again ← queue.finishWith cfg (fun _ => pure ()) 1 1 21 .ok
    let retry ← queue.finishWith cfg (fun _ => pure ()) 0 1 22 (.retry "busy")
    let stale ← queue.finishWith cfg (fun _ => pure ()) 0 1 23 .ok
    pure (first.map (fun (j : Job String) => j.id), ok, again, retry, stale))
  let spent := runTxn0 (do
    let _ ← enq 0 "a" "mail a" 0
    let one ← claimDue cfg 0 10
    let two ← claimDue cfg 1000 10
    let three ← claimDue cfg 2000 10
    pure (one.length, two.length, three.length))
  let recurring := runTxn0 (do
    let _ ← enq 0 "tick" "sweep" 0 (every_ms := 500)
    let _ ← claimDue cfg 0 10
    let _ ← queue.finishWith cfg (fun _ => pure ()) 0 1 7 .ok
    queue.find "tick")
  let runs := runTxn0 (do
    let _ ← enq 0 "tick" "sweep" 0 (every_ms := 500)
    let first ← queue.claim cfg (fun _ => pure ()) 0 0
    let _ ← queue.finishWith cfg (fun _ => pure ()) 0 1 7 (.retry "busy")
    let retry ← queue.claim cfg (fun _ => pure ()) 0 2000
    let _ ← queue.finishWith cfg (fun _ => pure ()) 0 3 2001 .ok
    let next ← queue.claim cfg (fun _ => pure ()) 0 3000
    pure ([first, retry, next].map fun (j : Option (Job String)) => j.map Job.run))
  let cancelled := runTxn0 (do
    let _ ← enq 0 "a" "mail a" 0
    let first ← claimDue cfg 0 10
    let c ← queue.cancel (fun _ => pure ()) "a"
    let late ← queue.finishWith cfg (fun _ => pure ()) 0 1 5 .ok
    let next ← claimDue cfg 10000 10
    pure (first.length, c, late, next.length))
  let twoWorkers := runTxn0 (do
    let _ ← enq 0 "a" "mail a" 0
    let listedByOne ← queue.listDue 5 10
    let listedByOther ← queue.listDue 6 10
    let one ← queue.claim cfg (fun _ => pure ()) 0 5
    let other ← queue.claim cfg (fun _ => pure ()) 0 6
    let afterLease ← queue.claim cfg (fun _ => pure ()) 0 105
    let lease (j : Option (Job String)) := j.map Job.lease
    pure (listedByOne, listedByOther, lease one, lease other, lease afterLease))
  let keysRef : TableRef OnceJobsDb String IdempotencyKeys.Entry :=
    { codec := IdempotencyKeys.Entry.tableCodec "done_keys"
      getMap := (·.keys), setMap := fun db m => { db with keys := m }
      get_set := fun _ _ => rfl, set_get := fun _ => rfl, set_set := fun _ _ _ => rfl
      stores_get := fun _ _ h => h.elim, stores_set := fun _ _ _ _ h _ _ _ => h.elim }
  let keys : IdempotencyKeys OnceJobsDb Nat := { ref := keysRef, payload := natPayload }
  let once := ((do
    let first ← keys.once "charge-1" "h1" (do discard <| onceQueue.enqueueWithId { id := 0, key := "charge-1", work := "charge", due_ms := 0 } reprStr; pure 7) "mismatch"
    let again ← keys.once "charge-1" "h1" (do discard <| onceQueue.enqueueWithId { id := 1, key := "charge-1b", work := "charge", due_ms := 0 } reprStr; pure 8) "mismatch"
    let stored ← keysRef.get "charge-1"
    pure (first, again, stored) : TxnM OnceJobsDb String _).run { now_ms := 1234 } (fun i => Int64.ofNat i) 0 {})
  [ ("acts once: a second run under a key answers the first's, runs nothing, and keeps created_at_ms",
      match once with
      | .ok ((7, 7, some e), db, _) =>
        e.key == "charge-1" && e.answer == "7" && e.created_at_ms == 1234 && db.jobs.rows.length == 1
      | _ => false),
    ("jobs: a key already held makes an enqueue a no-op",
      match enqueued with
      | .ok (r, db) => r == [Queue.Enqueued.added 0, .added 1, .already 0] && (jobsOf db).length == 2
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
    ("jobs: a claim of an id the table does not hold answers none",
      match runTxn0 (queue.claim cfg (fun _ => pure ()) 7 5) with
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
      | _ => false),
    ("jobs: a periodic job at Int64.maxValue runs fails cleanly without wrapping",
      let maxJob : Job String :=
        { id := 0, key := "max", work := "sweep", due_ms := 0, status := .pending, attempts := 1,
          lease := 1, every_ms := 500, runs := Int64.maxValue, created_at_ms := 42 }
      let after := cfg.finished 100 maxJob .ok
      after.status == .failed && after.runs == Int64.maxValue && after.lease == 2
        && after.created_at_ms == 42),
    ("jobs: created_at_ms is recorded on enqueue and preserved across claim, finish, and cancel",
      let res := runTxn0 (do
        let _ ← enq 0 "k" "work" 10 (every_ms := 500) (created_at_ms := 12345)
        let j1 ← queue.claim cfg (fun _ => pure ()) 0 10
        let _ ← queue.finishWith cfg (fun _ => pure ()) 0 1 11 (.retry "busy")
        let j2 ← queue.claim cfg (fun _ => pure ()) 0 5000
        let _ ← queue.finishWith cfg (fun _ => pure ()) 0 3 5001 .ok
        let j3 ← queue.find "k"
        let _ ← queue.cancel (fun _ => pure ()) "k"
        let j4 ← queue.find "k"
        pure ([j1, j2, j3, j4].map fun (j : Option (Job String)) => j.map Job.created_at_ms))
      match res with
      | .ok (ts, _) => ts == [some 12345, some 12345, some 12345, some 12345]
      | .error _ => false) ]

/-! ## The jobs and keys tables keep their columns -/

example : JobRow.table "jobs" =
    { name := "jobs", key := 1, indexes := [byKey, byDue],
      columns := [{ name := "id", ty := .int }, { name := "key", ty := .text },
        { name := "work", ty := .text }, { name := "due_ms", ty := .int },
        { name := "status", ty := .int }, { name := "attempts", ty := .int },
        { name := "lease", ty := .int }, { name := "every_ms", ty := .int },
        { name := "note", ty := .text }, { name := "created_at_ms", ty := .int },
        { name := "runs", ty := .int }] } := rfl

example : IdempotencyKeys.Entry.table "once_keys" =
    { name := "once_keys", key := 1, indexes := [IdempotencyKeys.Entry.byCreated],
      columns := [{ name := "key", ty := .text }, { name := "request_hash", ty := .text },
        { name := "answer", ty := .text }, { name := "created_at_ms", ty := .int }] } := rfl

/-! ## Endings: what `onEnd` is told -/

def tag : Ending String → String
  | .done _ => "done"
  | .failed _ => "failed"
  | .cancelled _ => "cancelled"
  | .unreadable _ => "unreadable"

/-- Aborts with the ending's name, so the run's result says which ending it was told of. -/
def tell (e : Ending String) : TxnM JDb String Unit := DbM.abort (tag e)

def quiet (_ : Ending String) : TxnM JDb String Unit := pure ()

def told {α : Type} (t : TxnM JDb String α) : String :=
  match runTxn0 t with
  | .error why => why
  | .ok _ => "untold"

def natQueue : Queue JDb Nat := { ref := jRef, payload := natPayload }

def endingTests : List (String × Bool) :=
  let cfg : Jobs.Config := { attempts_max := 2, lease_ms := 100 }
  let once : Jobs.Config := { attempts_max := 1, lease_ms := 100 }
  let finish (cfg : Jobs.Config) (v : Verdict) (every_ms : Int64 := 0) : String := told do
    let _ ← enq 0 "a" "mail a" 0 (every_ms := every_ms)
    let _ ← queue.claim cfg quiet 0 0
    queue.finishWith cfg tell 0 1 1 v
  [ ("onEnd: a finish recorded ok is told done", finish cfg .ok == "done"),
    ("onEnd: a fatal finish is told failed", finish cfg (.fatal "no") == "failed"),
    ("onEnd: a retry with attempts left is told nothing", finish cfg (.retry "busy") == "untold"),
    ("onEnd: a retry with no attempts left is told failed", finish once (.retry "busy") == "failed"),
    ("onEnd: a periodic job's success is told nothing", finish cfg .ok (every_ms := 50) == "untold"),
    ("onEnd: a claim is told nothing", told (do
      let _ ← enq 0 "a" "mail a" 0
      queue.claim cfg tell 0 0) == "untold"),
    ("onEnd: a claim of a job with its attempts spent is told failed", told (do
      let _ ← enq 0 "a" "mail a" 0
      let _ ← queue.claim once quiet 0 0
      queue.claim once tell 0 200) == "failed"),
    ("onEnd: a claim of a row whose payload does not read is told unreadable", told (do
      let _ ← enq 0 "a" "not a number" 0
      natQueue.claim cfg (fun e => DbM.abort (match e with
        | .unreadable _ => "unreadable"
        | .done _ | .failed _ | .cancelled _ => "readable")) 0 0) == "unreadable"),
    ("onEnd: a cancel is told cancelled", told (do
      let _ ← enq 0 "a" "mail a" 0
      queue.cancel tell "a") == "cancelled"),
    ("onEnd: a cancel of a finished job is told nothing", told (do
      let _ ← enq 0 "a" "mail a" 0
      let _ ← queue.claim cfg quiet 0 0
      let _ ← queue.finishWith cfg quiet 0 1 1 .ok
      queue.cancel tell "a") == "untold") ]

/-! ## A lease worker's configuration is checked when it is built -/

/--
error: could not synthesize default value for field 'attempt_lt_lease' of 'Lanes.Db.Lease.Config' using tactics
---
error: Tactic `decide` proved that the proposition
  10000 < { lease_ms := 5000 }.lease_ms
is false
-/
#guard_msgs in
example : Lease.Config Bool := { jobs := { lease_ms := 5000 }, classify := fun _ => .ok }

/-! ## `Lease.record`: which finishes are sent again -/

/-- Answers every transaction of `p` with `o` and counts them, up to `fuel`. -/
def feed (o : (β : Type) → Outcome String β) :
    Nat → Workflow JDb String (Lease.Call String) Bool (Lease.Result String) →
      Nat × Option (Lease.Result String)
  | 0, _ => (0, none)
  | _, .done r => (0, some r)
  | n + 1, .txn (β := β) _ k => let (c, r) := feed o n (k (o β)); (c + 1, r)
  | _, .query .. | _, .watch .. | _, .call .. => (0, none)

def recordTests : List (String × Bool) :=
  let cfg : Lease.Config Bool := { jobs := { lease_ms := 100 }, attempt_ms := 50, classify := fun _ => .ok }
  let job : Job String :=
    { id := 0, key := "a", work := "w", due_ms := 0, status := .pending, attempts := 1, lease := 1 }
  let sent (o : (β : Type) → Outcome String β) :=
    feed o 10 (Lease.record queue cfg quiet job .ok 3)
  [ ("record: a refused finish is sent once", sent (fun _ => .failed (.refused "schema")) == (1, some .abandoned)),
    ("record: a finish the store rejects is sent once", sent (fun _ => .failed (.error "54000")) == (1, some .abandoned)),
    ("record: an aborted finish is sent once", sent (fun _ => .aborted "no") == (1, some .abandoned)),
    ("record: a conflicted finish is sent again, up to its tries", sent (fun _ => .failed .conflict) == (3, some .abandoned)),
    ("record: a finish the store could not serve is sent again", sent (fun _ => .failed .unavailable) == (3, some .abandoned)),
    ("record: a finish whose commit is unknown is sent again", sent (fun _ => .unknown "lost") == (3, some .abandoned)),
    ("record: a committed finish ends with its count",
      Lease.again (E := String) (W := String) (.ok true) == some (.finished true)) ]

def pureTasks : List (Unit → List (String × Bool)) :=
  [fun _ => transactionTests, fun _ => endingTests, fun _ => recordTests]

/-! ## An attempt over HTTP -/

open Std.Async Lanes.Postgres

def ok200 : Rpc.Reply Http.Response → Bool
  | .answer r => r.status == 200
  | .unknown => false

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
  let answered ← attempt ⟨⟨7, 0⟩, call "send"⟩ 1000
  let named (c : Http.Client.Call) : Option KeyName :=
    (Http.headerValue? c.request.headers "idempotency-key").bind KeyName.of?
  let naming := Jobs.http { timeout_ms := 5000 } outbox (named := named)
  let own ← naming ⟨⟨9, 0⟩, call "send" "charge-3"⟩ 1000
  let start ← IO.monoMsNow
  let slow ← attempt ⟨⟨8, 2⟩, call "slow"⟩ 200
  let took := (← IO.monoMsNow) - start
  let replaced ← attempt ⟨⟨9, 0⟩, call "send" "charge-3"⟩ 1000
  let later ← naming ⟨⟨9, 2⟩, call "send" "charge-3"⟩ 1000
  let start ← IO.monoMsNow
  let impatient ← (Jobs.http { timeout_ms := 200 } outbox (header := "Idempotency-Key"))
    ⟨⟨10, 0⟩, call "slow"⟩ 5000
  let tookShort := (← IO.monoMsNow) - start
  server.close
  let seen ← keys.get
  return [
    ("jobs http: an attempt carries its run's key; a key the application names is sent at the first run, and with the run's number later; one in the call's header that it does not name is replaced",
      ok200 answered && ok200 own && ok200 later && ok200 replaced
        && seen == [["outbox:7:0"], ["charge-3"], ["outbox:8:2"], ["outbox:9:0"], ["charge-3:2"], ["outbox:10:0"]]),
    ("jobs http: an attempt with no answer is unknown at its deadline, not the client's longer timeout",
      slow == .unknown && took < 1000),
    ("jobs http: and at the client's timeout, when it is the shorter",
      impatient == .unknown && tookShort < 1000) ]

/-! ## The lease worker on a store (`Worker.start`) -/

abbrev LiveDb := LanesTests.Standalone.JobsDb "lanes_outbox"
def liveRef : TableRef LiveDb Int64 JobRow := LanesTests.Standalone.jobsRef "lanes_outbox"
def liveQueue : Queue LiveDb String := { ref := liveRef, payload }

def liveConfig : Lease.Config Bool :=
  { jobs := { batch_max := 4, attempts_max := 3, lease_ms := 2000, backoff_ms := 10 }
    attempt_ms := 1000
    classify := fun ok => if ok then .ok else .retry "refused" }

def liveIds : Sql.Sequence := { name := "lanes_outbox_ids" }

/-- The store in memory, a transaction of a kind `failTxn` names failing with a conflict. -/
def onMemory {S : Type} [DbState S] (mem : Db.Memory.Database)
    (failTxn : String → BaseIO Bool := fun _ => pure false) : Store S String :=
  let store := mem.store S String
  { store with onRunner := { store.onRunner with txn := fun id moment (kind, t) onDone => do
      if ← failTxn kind then onDone (.failed .conflict) else store.onRunner.txn id moment (kind, t) onDone } }

def onPostgres : IO (List (String × Bool)) := do
  let some (host, port) ← LanesTests.PostgresLive.server
    | return ← Lanes.Testing.skip "jobs worker on postgres" .postgres
  let cfg := LanesTests.PostgresLive.config host port "lanes_trust" none
  let after (texts : List String) (then_ : Script (List String)) : IO (List String) :=
    (Database.once cfg do
      for sql in texts do discard <| Script.statement { sql }
      then_).block
  let prepare (sequences : List Sql.Sequence) : IO (List String) :=
    (Database.once cfg (Postgres.prepare [liveQueue.table] [] sequences)).block
  let made ← after ["DROP TABLE IF EXISTS lanes_outbox", "CREATE TABLE lanes_outbox (id bigint PRIMARY KEY)"]
    (pure [])
  unless made.isEmpty do return [("jobs worker on postgres: connects", false)]
  let differs ← prepare []
  let errors ← after ["DROP TABLE lanes_outbox", s!"DROP SEQUENCE IF EXISTS {Sql.quote liveIds.name}"]
    (Postgres.create [liveQueue.table] [liveIds])
  unless errors.isEmpty do return [(s!"jobs worker on postgres: the table is created: {errors}", false)]
  let agrees ← prepare [liveIds]
  let otherBlock ← prepare [{ liveIds with block := 8 }]
  let noSequence ← prepare [{ name := "lanes_no_such_ids" }]
  let src : Postgres.Source := ⟨liveIds⟩
  let db ← Database.open { pool := ← Pool.new cfg, source := some src }
  let mut enqueued : List (Db.Outcome String Queue.Enqueued) := []
  for key in ["a", "b", "flaky", "a"] do
    enqueued := enqueued ++ [← ((db.store _ _).txn "txn" (← Moment.read) (liveQueue.enqueue key key 0 (onErr := reprStr))).block]
  discard <| ((db.store _ _).txn "txn" (← Moment.read) (liveQueue.enqueue "sweep" "sweep" 0 (every_ms := 100) (onErr := reprStr))).block
  let performed ← IO.mkRef ([] : List (Run × String))
  let deadlines ← IO.mkRef ([] : List Nat)
  let perform (call : Lease.Call String) (deadline_ms : Nat) : Async (Rpc.Reply Bool) := do
    deadlines.modify (· ++ [deadline_ms])
    let seen ← performed.modifyGet fun l => ((l.countP (·.2 == call.work)), l ++ [(call.run, call.work)])
    return .answer (call.work != "flaky" || seen ≥ 1)
  let worker ← (Db.Worker.start liveConfig.jobs
    (Lease.workflow liveQueue liveConfig (fun _ => pure ()) ·) (db.store LiveDb String) perform
    (poll_ms := 50)).block
  let mut jobs : List (Job String) := []
  for _ in [0:100] do
    if let .ok rows ← ((db.store _ _).query "query" (← Moment.read) (liveRef.scanWhere (E := String) WhereClause.true_ (limit := 100))).block then
      let js := rows.filterMap liveQueue.decodeJobRow
      jobs := js.filter (·.every_ms == 0)
      let swept := (← performed.get).any fun (run, work) => work == "sweep" && run.number == 1
      if jobs.length == 3 && jobs.all (·.status == .done) && swept then break
    IO.sleep 50
  (worker.stop).block
  let sweeps := (← performed.get).filter (·.2 == "sweep")
  let seen := (← performed.get).filter (·.2 != "sweep")
  let given ← deadlines.get
  let idOf (key : String) : Option Int64 := (jobs.find? (·.key == key)).map (·.id)
  let page := (← db.counts.mapM (·.metrics)).map Metrics.render |>.getD ""
  db.close.block
  return [
    ("jobs worker on postgres: prepare refuses a table that differs from the one declared",
      !differs.isEmpty && agrees.isEmpty),
    ("jobs worker on postgres: prepare refuses a sequence of another increment, and one that is not there",
      otherBlock.length == 1 && noSequence.length == 1),
    ("jobs worker on postgres: a key enqueued twice is one job",
      (match enqueued.getLast? with | some (.ok (.already _)) => true | _ => false) && jobs.length == 3),
    ("jobs worker on postgres: every job is done", jobs.all (·.status == .done)),
    ("jobs worker on postgres: each attempt is under its job's first run, with its work",
      seen.all fun (run, work) => idOf work == some run.job && run.number == 0),
    ("jobs worker on postgres: a refused attempt is made again, under the same key",
      seen.countP (·.2 == "flaky") == 2 && seen.length == 4),
    ("jobs worker on postgres: a schedule's second run is another run of its job, and no run is attempted twice",
      (sweeps.map (·.1.number)).take 2 == [0, 1] && (sweeps.map (·.1)).eraseDups.length == sweeps.length
        && (sweeps.map (·.1.job)).eraseDups.length == 1),
    ("jobs worker on postgres: each attempt is given the attempt's deadline",
      !given.isEmpty && given.all (· == liveConfig.attempt_ms)),
    ("jobs worker on postgres: its store calls are counted as jobs.claim and jobs.finish",
      db.counts.isNone || (page.contains "kind=\"jobs.claim\"" && page.contains "kind=\"jobs.finish\"")) ]

def stopLeavesAttempts : IO (List (String × Bool)) := do
  let mem ← Db.Memory.Database.new
  let .ok () ← mem.declareSchema [liveQueue.table]
    | return [("jobs worker stop: declares schema on memory store", false)]
  let enq ← ((mem.store _ String).txn "txn" (← Moment.read) (liveQueue.enqueue "left" "left" 0 (onErr := reprStr))).block
  let started ← IO.Promise.new
  let release ← IO.mkRef false
  let perform (_ : Lease.Call String) (_ : Nat) : Async (Rpc.Reply Bool) := do
    started.resolve ()
    for _ in [0:500] do
      if ← release.get then break
      Std.Async.sleep 10
    return .answer true
  let worker ← (Db.Worker.start liveConfig.jobs
    (Lease.workflow liveQueue liveConfig (fun _ => pure ()) ·) (onMemory mem) perform
    (poll_ms := 60000)).block
  for _ in [0:250] do
    if ← started.isResolved then break
    IO.sleep 20
  unless ← started.isResolved do
    (worker.stop).block
    return [("jobs worker: the job a round claimed is attempted", false)]
  let t0 ← IO.monoMsNow
  (worker.stop).block
  let stop_ms := (← IO.monoMsNow) - t0
  let status : IO (Option Status) := do
    match ← ((mem.store _ _).query "query" (← Moment.read) (liveQueue.find (E := String) "left")).block with
    | .ok (some j) => return some j.status
    | _ => return none
  let atStop ← status
  release.set true
  for _ in [0:100] do
    if (← status) == some .done then break
    IO.sleep 20
  return [
    ("jobs worker: stop returns within a long poll_ms without waiting for the attempt in flight, whose job stays leased",
      (match enq with | .ok (.added _) => true | _ => false) && stop_ms < 2000 && atStop == some .pending),
    ("jobs worker: an attempt answered after the stop is still recorded under its lease",
      (← status) == some .done) ]

def finishConflictRetried : IO (List (String × Bool)) := do
  let mem ← Db.Memory.Database.new
  let .ok () ← mem.declareSchema [liveQueue.table]
    | return [("jobs worker conflict: declares schema on memory store", false)]
  discard <| ((mem.store _ String).txn "txn" (← Moment.read) (liveQueue.enqueue "kept" "kept" 0 (onErr := reprStr))).block
  let attempts ← IO.mkRef 0
  let perform (_ : Lease.Call String) (_ : Nat) : Async (Rpc.Reply Bool) := do
    attempts.modify (· + 1)
    return .answer true
  -- The lease outlasts the test, so only the finish sent again can end the job.
  let cfg : Lease.Config Bool := { liveConfig with jobs := { liveConfig.jobs with lease_ms := 600000 }, attempt_lt_lease := by decide }
  let finishes ← IO.mkRef 0
  let failFirst (kind : String) : BaseIO Bool :=
    if kind == "jobs.finish" then finishes.modifyGet fun n => (n == 0, n + 1) else pure false
  let worker ← (Db.Worker.start cfg.jobs (Lease.workflow liveQueue cfg (fun _ => pure ()) ·)
    (onMemory mem failFirst) perform (poll_ms := 20)).block
  let status : IO (Option Status) := do
    match ← ((mem.store _ _).query "query" (← Moment.read) (liveQueue.find (E := String) "kept")).block with
    | .ok (some j) => return some j.status
    | _ => return none
  for _ in [0:150] do
    if (← status) == some .done then break
    IO.sleep 20
  let ended ← status
  (worker.stop).block
  let finished ← finishes.get
  let attempted ← attempts.get
  return [
    ("jobs worker: a finish that met a serialization conflict is sent again, and its job is done after one attempt",
      ended == some .done && finished ≥ 2 && attempted == 1) ]

lanes_data structure SagaOrder where
  id : String
  state : String
  deriving DecidableEq, Repr
  table saga_orders key id

structure SagaDb where
  orders : TableMap String SagaOrder := TableMap.empty
  jobs : TableMap Int64 JobRow := TableMap.empty
  deriving DecidableEq, Repr

instance : DbState SagaDb := .vacuous _

def sagaOrdersRef : TableRef SagaDb String SagaOrder where
  codec := saga_orders
  getMap := (·.orders)
  setMap db m := { db with orders := m }
  get_set _ _ := rfl
  set_get _ := rfl
  set_set _ _ _ := rfl
  stores_get _ _ h := h.elim
  stores_set _ _ _ _ h _ _ _ := h.elim

def sagaJobsRef : TableRef SagaDb Int64 JobRow where
  codec := liveRef.codec
  getMap := (·.jobs)
  setMap db m := { db with jobs := m }
  get_set _ _ := rfl
  set_get _ := rfl
  set_set _ _ _ := rfl
  stores_get _ _ h := h.elim
  stores_set _ _ _ _ h _ _ _ := h.elim

def sagaQueue : Queue SagaDb String := { ref := sagaJobsRef, payload }

def onEndAtomicSaga : IO (List (String × Bool)) := do
  let mem ← Db.Memory.Database.new
  let .ok () ← mem.declareSchema [liveQueue.table, saga_orders.table]
    | return [("jobs worker onEnd: declares schema", false)]
  let enqueueOrder (orderId work : String) : TxnM SagaDb String Unit := do
    discard <| sagaOrdersRef.upsert { id := orderId, state := "charging" }
    discard <| sagaQueue.enqueue orderId work 0 (onErr := reprStr)
  discard <| ((mem.store _ _).txn "txn" (← Moment.read) (enqueueOrder "ord-ok" "charge-ok")).block
  discard <| ((mem.store _ _).txn "txn" (← Moment.read) (enqueueOrder "ord-abort" "charge-abort")).block
  let onEnd : Ending String → TxnM SagaDb String Unit
    | .done job =>
      if job.work == "charge-abort" then
        DbM.abort "simulated saga constraint failure"
      else
        discard <| sagaOrdersRef.upsert { id := job.key, state := "paid" }
    | .failed _ | .cancelled _ | .unreadable _ => pure ()
  let ranCount ← IO.mkRef 0
  let perform (_ : Lease.Call String) (_ : Nat) : Async (Rpc.Reply Bool) := do
    ranCount.modify (· + 1)
    return .answer true
  let worker ← (Db.Worker.start liveConfig.jobs (Lease.workflow sagaQueue liveConfig onEnd ·)
    (onMemory mem) perform (poll_ms := 30)).block
  for _ in [0:100] do
    if (← ranCount.get) ≥ 2 then break
    IO.sleep 20
  IO.sleep 60
  (worker.stop).block
  let res ← ((mem.store _ _).query "query" (← Moment.read) (show QueryM SagaDb String _ from do
    let jOk ← sagaQueue.find "ord-ok"
    let jAb ← sagaQueue.find "ord-abort"
    let oOk ← sagaOrdersRef.get "ord-ok"
    let oAb ← sagaOrdersRef.get "ord-abort"
    return (jOk, jAb, oOk, oAb))).block
  let atomicOk := match res with
    | .ok (some jOk, some jAb, some oOk, some oAb) =>
      jOk.status == .done && jAb.status == .pending && oOk.state == "paid" && oAb.state == "charging"
    | _ => false
  return [
    ("jobs worker: atomic onEnd commits domain update with job .done and rolls back job on abort",
      atomicOk) ]

def onAnswerFencedSaga : IO (List (String × Bool)) := do
  let mem ← Db.Memory.Database.new
  let .ok () ← mem.declareSchema [liveQueue.table, saga_orders.table]
    | return [("jobs worker onAnswer: declares schema", false)]
  let store := onMemory mem
  let enqueueOrder (orderId work : String) : TxnM SagaDb String Unit := do
    discard <| sagaOrdersRef.upsert { id := orderId, state := "charging" }
    discard <| sagaQueue.enqueue orderId work 0 (onErr := reprStr)
  discard <| (store.txn "txn" { now_ms := 100 } (enqueueOrder "ord-1" "charge-1")).block
  let answerCfg : Lease.Config String :=
    { jobs := { lease_ms := 100 }, attempt_ms := 40, classify := fun _ => .ok }
  let onAnswer (job : Job String) (receipt : String) (_ : Verdict) : TxnM SagaDb String Unit :=
    if receipt == "abort" then DbM.abort "onAnswer rollback"
    else discard <| sagaOrdersRef.upsert { id := job.key, state := s!"receipt:{receipt}" }
  let .ok [claimed1] ← (store.txn "claim1" { now_ms := 100 }
      (Lease.claimDue sagaQueue answerCfg.jobs (fun _ => pure ()) 1)).block
    | return [("jobs worker onAnswer: claims first lease", false)]
  -- Lease expires at t=200; a second worker reclaims under lease 2.
  let .ok [claimed2] ← (store.txn "claim2" { now_ms := 250 }
      (Lease.claimDue sagaQueue answerCfg.jobs (fun _ => pure ()) 1)).block
    | return [("jobs worker onAnswer: reclaims expired lease", false)]
  -- Stale worker 1 finishes late with "pi_stale": counted = false, so onAnswer is fenced out.
  let staleFin ← (store.txn "stale" { now_ms := 260 }
    (Lease.finish sagaQueue answerCfg.jobs (fun _ => pure ()) claimed1 .ok (some "pi_stale") onAnswer)).block
  let afterStale ← (store.query "q" { now_ms := 260 } (sagaOrdersRef.get (E := String) "ord-1")).block
  -- Active worker 2 aborts inside onAnswer: job stays pending and order stays "charging".
  let abortFin ← (store.txn "abort" { now_ms := 265 }
    (Lease.finish sagaQueue answerCfg.jobs (fun _ => pure ()) claimed2 .ok (some "abort") onAnswer)).block
  let afterAbort ← (store.query "q" { now_ms := 265 } (show QueryM SagaDb String _ from do
    return (← sagaQueue.find "ord-1", ← sagaOrdersRef.get "ord-1"))).block
  -- Active worker 2 finishes cleanly with "pi_live": job is .done and order records "receipt:pi_live".
  let liveFin ← (store.txn "live" { now_ms := 270 }
    (Lease.finish sagaQueue answerCfg.jobs (fun _ => pure ()) claimed2 .ok (some "pi_live") onAnswer)).block
  let afterLive ← (store.query "q" { now_ms := 270 } (show QueryM SagaDb String _ from do
    return (← sagaQueue.find "ord-1", ← sagaOrdersRef.get "ord-1"))).block
  let fencedOk := staleFin == .ok false && afterStale == .ok (some { id := "ord-1", state := "charging" })
  let rollbackOk := match abortFin, afterAbort with
    | .aborted "onAnswer rollback", .ok (some j, some o) => j.status == .pending && o.state == "charging"
    | _, _ => false
  let persistedOk := match liveFin, afterLive with
    | .ok true, .ok (some j, some o) => j.status == .done && o.state == "receipt:pi_live"
    | _, _ => false
  return [
    ("jobs worker: stale lease finish returns false without running onAnswer", fencedOk),
    ("jobs worker: onAnswer abort rolls back job finish atomically", rollbackOk),
    ("jobs worker: counted finish persists typed answer via onAnswer", persistedOk) ]

def live : IO (List (String × Bool)) := do
  return (← overHttp.block) ++ (← stopLeavesAttempts) ++ (← finishConflictRetried) ++
    (← onEndAtomicSaga) ++ (← onAnswerFencedSaga) ++ (← onPostgres)

end LanesTests.Worker
