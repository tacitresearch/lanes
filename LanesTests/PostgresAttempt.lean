/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lanes
import Lanes.Check
import Lanes.Services.Postgres
import LanesTests.PostgresLiveStore

/-! One PostgreSQL `DbM` attempt (`Postgres.LiveStage`) under every reply to every request. -/

namespace LanesTests.PostgresAttempt

open Lanes Lanes.Db Lanes.Postgres Lanes.Check LanesTests.PostgresLiveStore

/-- An attempt after some replies and ids. -/
structure Walk (eff : Effect) (α : Type) where
  step : LiveStage.Step eff PgLiveDb String α
  inTx : Bool := false
  commitAnswered : Bool := false

def sqlstate (code : String) : Reply := .error [{ code := 'C'.toNat.toUInt8, value := code }]

def replies : List (String × Reply) :=
  [("a row", found ["1", "a"]), ("a count", found ["1"]), ("a snapshot", found ["10:12:10"]),
   ("no row", empty), ("two answers", .batchRows [{ rows := [[some "1", some "a"]] }, { rows := [] }]),
   ("no rows", .batchRows [{ rows := [] }, { rows := [] }]),
   ("one answer", .batchRows [{ rows := [] }]),
   ("one batch committed", .batchCommitted [{ rows := [[some "1", some "a"]] }]),
   ("empty batch committed", .batchCommitted [{ rows := [] }]),
   ("two batch committed", .batchCommitted [{ rows := [] }, { rows := [] }]),
   ("committed", .committed),
   ("rolled back", .rolledBack), ("a conflict", sqlstate "40001"), ("a lost server", sqlstate "08006"),
   ("an error", sqlstate "22000"), ("too large", .tooLarge), ("no reply", .unknown)]

/-- A machine to walk: how its attempts start and what they track. -/
structure Machine (eff : Effect) (α : Type) where
  liveTables : List String
  trackChanges : Bool
  trackSpans : Bool
  start : LiveStage.Step eff PgLiveDb String α

/-- The attempt after one more reply, numbered in `replies`, or the id it asked for. -/
def Machine.answer {eff : Effect} {α : Type} (mc : Machine eff α) (w : Walk eff α) (i : Nat) :
    Walk eff α :=
  match w.step with
  | .done _ => w
  | .needId slot k inTx changed seen spans version =>
    { w with
      step := LiveStage.advance (isolationOf eff) {} mc.liveTables mc.trackChanges inTx (slot + 1)
        changed seen spans version (k 7)
      commitAnswered := false }
  | .send _ stage =>
    let reply := (replies[i]?.map (·.2)).getD .unknown
    { step := stage.next (isolationOf eff) {} mc.liveTables mc.trackChanges mc.trackSpans reply
      inTx := true
      commitAnswered := stage.isCommit && (reply matches .committed || reply matches .batchCommitted _) }

def Machine.walk {eff : Effect} {α : Type} (mc : Machine eff α) (path : List Nat) : Walk eff α :=
  path.foldl mc.answer { step := mc.start }

/-- Every reply to the request an attempt waits on, a state being the replies so far. -/
def Machine.model {eff : Effect} {α : Type} (mc : Machine eff α) : Check.Machine (List Nat) String where
  init := [[]]
  next path :=
    match (mc.walk path).step with
    | .done _ => []
    | .needId .. => [("an id", path ++ [0])]
    | .send .. => replies.zipIdx.map fun ((name, _), i) => (name, path ++ [i])

def begins (iso : Isolation) : Request → Bool
  | .beginThen i _ => i == iso
  | .batch tx _ => tx.isolation? == some iso
  | .begin _ | .statement _ | .commit | .rollback => false

def props {eff : Effect} {α : Type} (mc : Machine eff α) : List (Property (List Nat)) :=
  let on (p : Walk eff α → Bool) (path : List Nat) : Bool := p (mc.walk path)
  [ .always "an attempt ends committed only by the reply committed to its COMMIT" <| on fun w =>
      !(w.step matches .done (.committed _)) || w.commitAnswered,
    .always "no stage waits for the ROLLBACK of an attempt that committed" <| on fun w =>
      !(w.step matches .send _ (.rollback (.committed _))),
    .always "the first request opens the transaction at the attempt's isolation, and no other does" <|
      on fun w => match w.step with
        | .send request _ => begins (isolationOf eff) request == !w.inTx
        | .needId .. | .done _ => true,
    .sometimes "an attempt commits" <| on fun w => w.step matches .done (.committed _),
    .sometimes "a conflict ends an attempt" <| on fun w => w.step matches .done .conflict,
    .sometimes "a COMMIT that is not answered ends an attempt unknown" <| on fun w =>
      w.step matches .done .unknown ]

/-- Two reads in one batch, an abort of the domain, an id, two pipelined writes and their announcement. -/
def move : TxnM PgLiveDb String Unit := do
  let (one, _) ← DbM.liftQuery (DbM.both (PgLiveDb.notesRef.get 1) (PgLiveDb.notesRef.get 2))
  if one.isNone then DbM.abort "no note"
  let id ← DbM.freshId
  discard <| DbM.both (PgLiveDb.notesRef.upsert { id, body := "b" }) (PgLiveDb.notesRef.delete 1)

def live : List String := [notes.table.name]

def writes : Machine .write Unit :=
  { liveTables := live, trackChanges := true, trackSpans := false
    start := LiveStage.begin (isolationOf .write) {} live move }

def queries : Machine .read (Option PgNoteRow) :=
  { liveTables := [], trackChanges := false, trackSpans := false
    start := LiveStage.begin (isolationOf .read) {} [] (readQ 1) }

def watches : Machine .read (Option PgNoteRow) :=
  { liveTables := live, trackChanges := false, trackSpans := true
    start := LiveStage.beginWatch (readQ 1) }

def write := Check.search writes.model (props writes ++ [
  .sometimes "an abort of the domain is rolled back" fun path =>
    (writes.walk path).step matches .send .rollback (.rollback (.aborted _)),
  .sometimes "a write is announced coalesced with its COMMIT" fun path =>
    (writes.walk path).step matches .send (.batch .commit [_]) (.announce ..),
  .sometimes "an id is asked for inside the transaction" fun path =>
    (writes.walk path).step matches .needId _ _ true .. ])

def query := Check.search queries.model (props queries)

def watch := Check.search watches.model (props watches ++ [
  .sometimes "a live query answers its snapshot's version" fun path =>
    (watches.walk path).step matches .done (.committed (_, some _, _)) ])

/-- The SQL of the first message of the request an attempt starts with. -/
def firstSql {eff : Effect} {α : Type} : LiveStage.Step eff PgLiveDb String α → Option String
  | .send request _ =>
    match Conn.Request.messages request with
    | .parse _ sql _ :: _ => some sql
    | _ => none
  | .needId .. | .done _ => none

/-- `n + 1` reads side by side. -/
def reads : Nat → QueryM PgLiveDb String Unit
  | 0 => discard (PgLiveDb.notesRef.get 0)
  | n + 1 => discard (DbM.both (reads n) (PgLiveDb.notesRef.get (Int64.ofNat (n + 1))))

/-- `n + 1` writes side by side in `TxnM`. -/
def writeChain : Nat → TxnM PgLiveDb String Unit
  | 0 => PgLiveDb.notesRef.upsert_ { id := 0, body := "n0" }
  | n + 1 => discard (DbM.both (writeChain n)
      (PgLiveDb.notesRef.upsert_ { id := Int64.ofNat (n + 1), body := s!"n{n + 1}" }))

/-- Number of SQL ops in the first frontier batch (either `batch` or `finalBatch`). -/
def frontierLen {eff : Effect} {α : Type} (t : DbM eff PgLiveDb String α) : Nat :=
  match DbFrontier.collect {} t with
  | .batch ops _ | .finalBatch ops _ => ops.length
  | .done _ | .needId _ => 0

/-- Whether the first frontier is a `finalBatch` of `k` ops. -/
def isFinalBatchOf {eff : Effect} {α : Type} (t : DbM eff PgLiveDb String α) (k : Nat) : Bool :=
  match DbFrontier.collect {} t with
  | .finalBatch ops _ => ops.length == k
  | .batch .. | .done _ | .needId _ => false

/-- How many operations the first batch of `n` reads side by side holds. -/
def firstBatch (n : Nat) : Nat :=
  frontierLen (reads (n - 1))

/-- How many operations the first batch of `n` reads lifted into `TxnM` via `DbM.liftQuery` holds. -/
def firstTxnBatch (n : Nat) : Nat :=
  frontierLen (DbM.liftQuery (reads (n - 1)))

/-- How many operations the first batch of `n` writes side by side in `TxnM` holds. -/
def firstWriteBatch (n : Nat) : Nat :=
  frontierLen (writeChain (n - 1))

/-- Multi-step left branch (`get` then `upsert`) paired with a right write must NOT pipeline the
right write ahead of the left branch's continuation. -/
def nonTerminalLeft : TxnM PgLiveDb String (Bool × Bool) :=
  DbM.both
    (do
      let _ ← PgLiveDb.notesRef.get 1
      PgLiveDb.notesRef.upsert { id := 1, body := "left" })
    (PgLiveDb.notesRef.upsert { id := 1, body := "right" })

/-- Left branch drawing `freshId` must stop at `.needId` before right branch's write runs. -/
def freshIdLeft : TxnM PgLiveDb String (Bool × Bool) :=
  DbM.both
    (do
      let id ← DbM.freshId
      PgLiveDb.notesRef.upsert { id, body := "fresh" })
    (PgLiveDb.notesRef.upsert { id := 99, body := "right" })

/-- Read-then-write transaction: 2 RTTs total (`BEGIN + 2 reads`, then `2 writes + COMMIT`). -/
def readThenWrite2Rtt : TxnM PgLiveDb String (Bool × Bool) := do
  let _ ← DbM.both (PgLiveDb.notesRef.get 1) (PgLiveDb.notesRef.get 2)
  DbM.both (PgLiveDb.notesRef.upsert { id := 1, body := "a" })
           (PgLiveDb.notesRef.upsert { id := 2, body := "b" })

def tests : List (String × Bool) :=
  let write3 : TxnM PgLiveDb String (Bool × Bool × Bool) :=
    DbM.both3
      (PgLiveDb.notesRef.upsert { id := 1, body := "a" })
      (PgLiveDb.notesRef.upsert { id := 2, body := "b" })
      (PgLiveDb.notesRef.upsert { id := 3, body := "c" })
  let stepWrite3 := LiveStage.begin (isolationOf .write) {} [] write3
  let write3Is1Rtt := match stepWrite3 with
    | .send (.batch (.beginCommit .serializable) stmts) (.batchCommit pairs _ _ _) =>
      stmts.length == 3 && pairs.length == 3
    | _ => false
  let stepRtw1 := LiveStage.begin (isolationOf .write) {} [] readThenWrite2Rtt
  let rtwIs2Rtt := match stepRtw1 with
    | .send (.batch (.begin .serializable) stmts1) stage1 =>
      stmts1.length == 2 &&
        match stage1.next (isolationOf .write) {} [] false false
            (.batchRows [{ rows := [] }, { rows := [] }]) with
        | .send (.batch .commit stmts2) (.batchCommit _ _ _ _) => stmts2.length == 2
        | _ => false
    | _ => false
  [ (s!"postgres attempt: a write ends committed only by COMMIT's reply, under every reply ({write.states} states)",
      write.ok),
    (s!"postgres attempt: so does a query ({query.states} states)", query.ok),
    (s!"postgres attempt: so does a live query ({watch.states} states)", watch.ok),
    ("postgres attempt: a write's first message is BEGIN ISOLATION LEVEL SERIALIZABLE, and a query's "
        ++ "and a live query's are READ ONLY",
      firstSql writes.start
          == some "BEGIN ISOLATION LEVEL SERIALIZABLE"
        && firstSql queries.start
          == some "BEGIN ISOLATION LEVEL SERIALIZABLE READ ONLY"
        && firstSql watches.start
          == some "BEGIN ISOLATION LEVEL SERIALIZABLE READ ONLY"),
    ("postgres attempt: batch_max reads side by side go out as one batch, and of one more the last waits",
      firstBatch (DbFrontier.batch_max - 1) == DbFrontier.batch_max - 1
        && firstBatch DbFrontier.batch_max == DbFrontier.batch_max
        && firstBatch (DbFrontier.batch_max + 1) == DbFrontier.batch_max),
    ("postgres attempt: DbM.liftQuery preserves DbM.both pipelining inside TxnM in a single batch",
      firstTxnBatch 4 == 4 && firstTxnBatch DbFrontier.batch_max == DbFrontier.batch_max),
    ("postgres attempt: DbM.both pipelines terminal writes in TxnM up to batch_max",
      isFinalBatchOf (writeChain 2) 3
        && firstWriteBatch (DbFrontier.batch_max - 1) == DbFrontier.batch_max - 1
        && firstWriteBatch DbFrontier.batch_max == DbFrontier.batch_max
        && firstWriteBatch (DbFrontier.batch_max + 1) == DbFrontier.batch_max),
    ("postgres attempt: non-terminal left branch in TxnM does not reorder right writes ahead of left's continuation",
      frontierLen nonTerminalLeft == 1),
    ("postgres attempt: freshId in left branch of DbM.both stops at needId before right writes",
      match DbFrontier.collect {} freshIdLeft with | .needId _ => true | _ => false),
    ("postgres attempt: tail COMMIT coalescing runs 3-write TxnM in 1 RTT and read-then-write TxnM in 2 RTTs",
      write3Is1Rtt && rtwIs2Rtt) ]

end LanesTests.PostgresAttempt
