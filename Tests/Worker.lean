/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lanes
import Lanes.Services.Postgres
import Lanes.Services.Aws
import Tests.PostgresLive
import Tests.Aws.Fake

/-!
The jobs table and its worker (`Lanes/Db/Jobs.lean`, `Lanes/Db/Worker.lean`) without a server:
what the transactions do on small tables, and model checks of the worker beside the store's
model (`Lanes/Db/Model.lean`), whose answers may be lost and whose lost `COMMIT`s may take
effect late, and beside a service that honours idempotency keys (`Idempotent.server`), which
may answer an attempt, fail it, or not answer. The application's transactions (`submit`, an
`enqueue`) run on the same database at any moment; the worker crashes, and the process
restarts. Then an attempt over HTTP (`Jobs.http`) against a local service, and the worker on a
PostgreSQL when `LANES_POSTGRES` names one.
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
    let first ← queue.claim cfg 20 10
    let ok ← queue.finish cfg 1 1 21 .ok
    let again ← queue.finish cfg 1 1 21 .ok
    let retry ← queue.finish cfg 0 1 22 (.retry "busy")
    let stale ← queue.finish cfg 0 1 23 .ok
    pure (first.map (fun (j : Job String) => j.id), ok, again, retry, stale)).run start
  let spent := (do
    let _ ← queue.enqueue 0 "a" "mail a" 0
    let one ← queue.claim cfg 0 10
    let two ← queue.claim cfg 1000 10
    let three ← queue.claim cfg 2000 10
    pure (one.length, two.length, three.length)).run start
  let recurring := (do
    let _ ← queue.enqueue 0 "tick" "sweep" 0 (every_ms := 500)
    let _ ← queue.claim cfg 0 10
    let _ ← queue.finish cfg 0 1 7 .ok
    queue.find "tick").run start
  let cancelled := (do
    let _ ← queue.enqueue 0 "a" "mail a" 0
    let first ← queue.claim cfg 0 10
    let c ← queue.cancel "a"
    let late ← queue.finish cfg 0 1 5 .ok
    let next ← queue.claim cfg 10000 10
    pure (first.length, c, late, next.length)).run start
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
    ("jobs: a claim takes the jobs due, earliest first; only the current attempt's answer counts",
      match claimed with
      | .ok ((ids, ok, again, retry, stale), db) =>
        ids == [1, 0] && ok && !again && retry && !stale
          && (jobsOf db).map (fun (j : Job String) => (j.id, j.status)) == [(0, .pending), (1, .done), (2, .pending)]
      | .error _ => false),
    ("jobs: a job whose attempts are spent is failed by the next claim",
      match spent with
      | .ok ((1, 1, 0), db) => (jobsOf db).map (·.status) == [.failed]
      | _ => false),
    ("jobs: a recurring job is due again after its period, its attempts counted afresh",
      match recurring with
      | .ok (some j, _) => j.status == .pending && j.due_ms == 507 && j.attempts == 0
      | _ => false),
    ("jobs: a cancelled job is not claimed, and its attempt's answer is not counted",
      match cancelled with
      | .ok ((1, true, false, 0), _) => true
      | _ => false) ]

/-! ## The worker beside the store and a service -/

/-- The application enqueues a job under the key it is given, its work the key, its id the
call's: 0 at the one context the checks below give the store's model. -/
def app : Handler String Queue.Enqueued where
  ids := 1
  txnAt c key := queue.enqueue (c.id 0) key key 0

def config : Worker.Config Bool :=
  { jobs := { batch_max := 2, attempts_max := 2, lease_ms := 100, backoff_ms := 10 }
    attempt_ms := 50, claim_ms := 50
    classify := fun ok => if ok then .ok else .retry "refused" }

abbrev wsig := Worker.sig String Queue.Enqueued String Bool

instance : wsig.Inspect := {}
abbrev worker : System wsig := Worker.system (Q := String) (A := Queue.Enqueued) (W := String) config

instance : worker.Inspect := {}

abbrev Handled := Handler (String ⊕ Req) (Queue.Enqueued ⊕ Ans String)

def handler : Handled := beside app (queue.handler config.jobs)

/-- A service that may answer any attempt: `true` if it took it. -/
def inner : Rpc.Server Unit String Bool Unit where
  init := ()
  receive _ _ := ()
  answer _ _ _ := some ()

abbrev Service := Rpc.State (Idempotent.State Int64 String Bool Unit)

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
    | .tick t => if d.ticks.head? = some t then some { d with ticks := d.ticks.tail } else none
    | .submit k => if k ∈ d.keys then some { d with keys := d.keys.erase k } else none
    | _ => none
  observe d
    | .run id lease _ _ => if (id, lease) ∈ d.attempts then d else { d with attempts := d.attempts ++ [(id, lease)] }
    | _ => d

abbrev D := (Driver × Db.State (String ⊕ Req) (Queue.Enqueued ⊕ Ans String)) × Service

def world (ticks : List Int64) (keys : List String) : Outside wsig D :=
  ((driver ticks keys).both (Db.outside {} handler start Worker.storePort)
    fun x => x matches .tick _ | .submit _).both service fun x => !(x matches .ran ..)

def samples (losses : Bool) (d : D) : List (Worker.In String Queue.Enqueued String Bool) :=
  d.1.1.ticks.head?.toList.map .tick ++ d.1.1.keys.map .submit
    ++ Db.samples handler Worker.storePort false losses d.1.2
    ++ d.1.1.attempts.flatMap fun (id, lease) =>
      [.ran id lease (.answer true), .ran id lease (.answer false), .ran id lease .unknown]

abbrev W := Lanes.World worker D

def slots (w : W) : List (Idempotent.Slot Int64 String Bool) := w.driver.2.server.slots

/-- Every attempt the service may have had is of a job, its work that job's, in every database
the store may hold: no effect is sent for a transaction that did not commit. -/
def committedOnly (w : W) : Bool :=
  (slots w).all fun slot => w.driver.1.2.worlds.all fun world =>
    (jobsOf world.db).any fun j => some j.id == slot.key && j.work == slot.request

/-- No two effects the service may have had are under one job's key. -/
def onceEach (w : W) : Bool :=
  let keys := (slots w).filterMap (·.key)
  keys.eraseDups.length == keys.length

/-- A job done in some database the store may hold had an attempt the service took. -/
def doneTaken (w : W) : Bool :=
  w.driver.1.2.worlds.all fun world => (jobsOf world.db).all fun j =>
    j.status != .done || (slots w).any fun slot => slot.key == some j.id && slot.result == some true

def bounded (w : W) : Bool := (w.state.state ()).running.length ≤ config.jobs.batch_max

def check (ticks : List Int64) (keys : List String) (losses : Bool) (maxCrashes : Nat)
    (maxRestarts : Nat := 0) :=
  Check.system worker
    { env := { mayCrash := fun _ => true, mayRestart := true }
      driver := (world ticks keys).driver (samples losses)
      maxCrashes, maxRestarts }
    [ .always "every attempt is of a job of every database the store may hold" committedOnly,
      .always "no two effects under one job's key" onceEach,
      .always "a job done had an attempt the service took" doneTaken,
      .always "no more attempts out than a claim takes" bounded,
      .sometimes "a job is done" fun w => w.driver.1.2.worlds.any fun world =>
        (jobsOf world.db).any (·.status == .done),
      .sometimes "a job is attempted again under its key" fun w =>
        w.driver.1.1.attempts.any fun (_, lease) => lease ≥ 3 ]
    {}

def report (name : String) (r : Check.Report W (Event wsig)) : String :=
  match r.failure with
  | none => s!"{name}: PASS ({if r.ok then "complete" else "bounded"}, {r.states} states)"
  | some (.violated p t) =>
    s!"{name}: FAIL \"{p}\" after {t.steps.length} steps:\n" ++
      "\n".intercalate (t.steps.map fun (e, _) => "  " ++ Event.render e)
  | some (.unreached ps) => s!"{name}: FAIL never reached {ps}"
  | some (.deadlock _) => s!"{name}: FAIL deadlock"

/-! ## Beside SES, which takes no key

The worker sending email from an outbox through SES's model (`Aws.Ses.outside`, through
`Worker.callPort`), in which every send is an effect of its own. With one attempt per job, no
message is sent twice, with a crash, a restart and lost answers, and a job whose attempt had no
answer is failed. With two, a message may be sent twice. -/

abbrev ssig := Worker.sig String Queue.Enqueued String Aws.Ses.Answer

instance : ssig.Inspect := {}

def sesConfig (attempts : Nat) : Worker.Config Aws.Ses.Answer :=
  { jobs := { batch_max := 2, attempts_max := attempts, lease_ms := 100, backoff_ms := 10 }
    attempt_ms := 50, claim_ms := 50, classify := Aws.Ses.classify }

abbrev mailer (attempts : Nat) : System ssig :=
  Worker.system (Q := String) (A := Queue.Enqueued) (W := String) (sesConfig attempts)

instance (attempts : Nat) : (mailer attempts).Inspect := {}

def sesHandler (attempts : Nat) : Handled := beside app (queue.handler (sesConfig attempts).jobs)

abbrev Ses := Rpc.State (Effects.Model Empty Aws.Ses.Ref Email.Status Aws.Ses.Message)

abbrev SD := (Driver × Db.State (String ⊕ Req) (Queue.Enqueued ⊕ Ans String)) × Ses

instance : BEq Ses := instBEqOfDecidableEq

def sesWorld (attempts : Nat) (render : String → Aws.Ses.Message) (ticks : List Int64)
    (keys : List String) : Outside ssig SD :=
  ((driver ticks keys).both (Db.outside {} (sesHandler attempts) start Worker.storePort)
    fun x => x matches .tick _ | .submit _).both (Aws.Ses.outside (Worker.callPort render))
    fun x => !(x matches .ran ..)

def sesSamples (attempts : Nat) (losses : Bool) (d : SD) : List (Worker.In String Queue.Enqueued String Aws.Ses.Answer) :=
  d.1.1.ticks.head?.toList.map .tick ++ d.1.1.keys.map .submit
    ++ Db.samples (sesHandler attempts) Worker.storePort false losses d.1.2
    ++ d.1.1.attempts.flatMap fun (id, lease) =>
      [.ran id lease (.answer (.sent s!"m-{id}-{lease}")), .ran id lease .unknown]

/-- The messages SES may have sent, one for each send. -/
def sends (w : Lanes.World (mailer n) SD) : List Aws.Ses.Message :=
  w.driver.2.server.slots.map (·.request)

def failedIn (w : Lanes.World (mailer n) SD) : Bool :=
  w.driver.1.2.worlds.any fun world => (jobsOf world.db).any (·.status == .failed)

def sesCheck (attempts : Nat) (render : String → Aws.Ses.Message) (losses : Bool) (maxCrashes : Nat)
    (maxRestarts : Nat) (properties : List (Check.Property (Lanes.World (mailer attempts) SD))) :=
  Check.system (mailer attempts)
    { env := { mayCrash := fun _ => true, mayRestart := true }
      driver := (sesWorld attempts render [0, 200] ["a"]).driver (sesSamples attempts losses)
      maxCrashes, maxRestarts }
    properties {}

def sesTests : List (String × Bool) :=
  match Aws.Ses.Message.of? "noreply@example.com" ["a@example.com"] "Hello" (.text "Hello") with
  | .error _ => [("worker beside ses: the message", false)]
  | .ok m =>
    let render (_ : String) := m
    let onceProps : List (Check.Property (Lanes.World (mailer 1) SD)) :=
      [ .always "no message sent twice" fun w => (sends w).length ≤ 1,
        .sometimes "a job is done" fun w => w.driver.1.2.worlds.any fun world =>
          (jobsOf world.db).any (·.status == .done),
        .sometimes "a job failed: its attempt had no answer" failedIn ]
    let crashed := sesCheck 1 render false 1 1 onceProps
    let lost := sesCheck 1 render true 0 0 onceProps
    let twice := sesCheck 2 render false 0 0
      [ .sometimes "a message sent twice" fun w => (sends w).length == 2 ]
    [ (s!"worker beside ses: with one attempt a job's message is sent at most once, with a crash "
          ++ s!"and a restart, and a job not answered is failed ({crashed.states} states)",
        crashed.ok && crashed.witnesses.length == 2),
      (s!"worker beside ses: the same when the store loses answers and lost commits take effect "
          ++ s!"late ({lost.states} states)",
        lost.ok && lost.witnesses.length == 2),
      (s!"worker beside ses: with two attempts a message may be sent twice ({twice.states} states)",
        twice.ok && twice.witnesses.length == 1) ]

def tests : List (String × Bool) :=
  let plain := check [0, 200] ["a"] false 1 1
  let lost := check [0, 200] ["a"] true 0
  transactionTests ++ sesTests ++
  [ (s!"worker: only jobs that committed are attempted, each under its key once at the service, "
        ++ s!"a job done was taken; with a crash and a restart ({plain.states} states)",
      plain.ok && plain.witnesses.length == 2),
    (s!"worker: the same when the store loses answers and lost commits take effect late "
        ++ s!"({lost.states} states)",
      lost.ok && lost.witnesses.length == 2) ]

/-! ## An attempt over HTTP -/

open Std.Async Lanes.Postgres

/-- `Jobs.http` against a local service: the job's id under the key's prefix, or the key the
call had instead, and the attempt's deadline or the client's timeout, whichever is shorter. -/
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
  let attempt := Jobs.http { timeout_ms := 5000 } "outbox-"
  let answered ← attempt 7 1000 (call "send")
  let own ← attempt 9 1000 (call "send" "charge-3")
  let start ← IO.monoMsNow
  let slow ← attempt 8 200 (call "slow")
  let took := (← IO.monoMsNow) - start
  let start ← IO.monoMsNow
  let impatient ← Jobs.http { timeout_ms := 200 } "outbox-" (header := "Idempotency-Key") 10 5000
    (call "slow")
  let tookShort := (← IO.monoMsNow) - start
  server.close
  let seen ← keys.get
  return [
    ("jobs http: an attempt carries its job's id under the prefix, or the key its call had",
      answered.any (·.status == 200) && own.any (·.status == 200)
        && seen == [["outbox-7"], ["charge-3"], ["outbox-8"], ["outbox-10"]]),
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

/-- Calls through `Typed.handler`, each answered `10 n` for request `n`: every result comes back
under its own call's id. -/
def underIds (pool : Pool) : Async (List (String × Bool)) := do
  let store : Typed.Store Nat Nat := { pool, handler := { txn := fun n => .pure (10 * n) } }
  let done ← IO.mkRef ([] : List (Db.Reply Nat))
  let rt ← Runtime.startWith asker {} fun rt out => do
    Typed.handler askPort store rt out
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
  beside { ids := 1, txnAt := fun c key => liveQueue.enqueue (c.id 0) key key 0 }
    (liveQueue.handler liveConfig.jobs)

/-- The worker on a real PostgreSQL, when `LANES_POSTGRES` names one: three effects written by
the application, one of them twice under one key, and a service that refuses the first attempt
at one of them. -/
def onPostgres : IO (List (String × Bool)) := do
  let some (host, port) ← Tests.PostgresLive.server
    | return [("jobs worker on postgres: skipped, LANES_POSTGRES is not set", true)]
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
  let store : Typed.Store (String ⊕ Req) (Queue.Enqueued ⊕ Ans String) :=
    { pool, handler := liveHandler, ids := ← Typed.Source.new liveIds }
  let reader : Typed.Store Unit (List (Job String)) :=
    { pool, handler := { txn := fun _ => liveQueue.rows.scan { table := liveQueue.table, limit := 100 } } }
  let mut enqueued := []
  for key in ["a", "b", "flaky", "a"] do
    enqueued := enqueued ++ [← (store.call (.inl key)).block]
  let performed ← IO.mkRef ([] : List (Int64 × String))
  let deadlines ← IO.mkRef ([] : List Nat)
  let perform (id : Int64) (deadline_ms : Nat) (work : String) : Async (Option Bool) := do
    deadlines.modify (· ++ [deadline_ms])
    let seen ← performed.modifyGet fun l => ((l.countP (·.2 == work)), l ++ [(id, work)])
    return some (work != "flaky" || seen ≥ 1)
  let worker ← (Typed.Worker.start liveConfig store perform (poll_ms := 50)).block
  let mut jobs := []
  for _ in [0:100] do
    if let .committed js ← (reader.call ()).block then
      jobs := js
      if js.length == 3 && js.all (·.status == .done) then break
    IO.sleep 50
  (worker.stop).block
  let seen ← performed.get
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
    ("jobs worker on postgres: each attempt is under its job's id, with its work",
      seen.all fun (id, work) => idOf work == some id),
    ("jobs worker on postgres: a refused attempt is made again, under the same key",
      seen.countP (·.2 == "flaky") == 2 && seen.length == 4),
    ("jobs worker on postgres: each attempt is given the attempt's deadline",
      !given.isEmpty && given.all (· == liveConfig.attempt_ms)) ] ++ ids

def live : IO (List (String × Bool)) := do
  return (← overHttp.block) ++ (← onPostgres)

end Tests.Worker
