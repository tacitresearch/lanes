/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lanes
import Lanes.Services.Postgres
import LanesTests.PostgresLive
import LanesTests.Oracle.Service.Wire

/-!
The typed store's driver (`Lanes/Services/Postgres/IO/Core.lean`) on a real PostgreSQL, when
`LANES_POSTGRES` names one. At `SERIALIZABLE` a call that conflicts with a transaction that
is committing is rolled back, and the driver waits (`Retry.backoff_ms`) before it tries again,
so that the other has committed. Tried again at once, every attempt meets it still committing,
and the call spends its attempts in a few milliseconds and fails: a request answered `503` while
nothing was wrong.

The other transaction here read one row and wrote another, and is prepared (`PREPARE
TRANSACTION`, which `scripts/postgres-test-server` allows), so PostgreSQL can no longer cancel
it: the call, which reads the row it wrote and writes the row it read, is the one rolled back.

The driver's counts (`Db.Counts`) are read after two calls at once that both read one row
before either writes it, so that one commits and a serialization failure rolls the other back:
once with attempts to spare, and once with one attempt each.

A transaction with no operation is answered without a connection: the store's pool here names
a port where nothing listens, and stays empty.

A call whose first statement the server refuses, sent with `BEGIN`, fails with the server's
SQLSTATE, and the next call on the pool commits.

A store whose `queries` names a request runs it in a read-only transaction. `modes` is a view of
one row that holds the server's `transaction_read_only`, so a `get` of it answers the access mode
of the transaction that asks: `on` for a request that is a query, `off` for the same read as a
request that is not. A write sent in a transaction begun as a query's is refused by the server
(`25006`); it is sent on a session, since no query holds one.

A call whose second statement passes `message_max` is not sent it: the call fails with `54000`
after one attempt, which is rolled back, and the next call on the pool's one connection commits.
A call whose reply passes `replyBytes_max` fails the same way.

An update is run in a `SERIALIZABLE` transaction and `pg_locks` read before it ends: `marks` has
two unique indexes, and the update holds a predicate lock on one only when it changes that
index's value.

A store on a pool of two connections holds what is left of two blocks of ids. Its calls, one
after another, take from the two in turn, each id once (`Ids.Supply`).
-/

namespace LanesTests.PostgresStore

open Lanes Lanes.Db Lanes.Postgres Std.Async

lanes_data structure Tally where
  name : String
  count : Int64
  deriving DecidableEq, Repr
  table tallies key name

lanes_data structure Mode where
  name : String
  readOnly : String
  deriving DecidableEq, Repr
  table modes key name

lanes_data structure Missing where
  name : String
  deriving DecidableEq, Repr
  table missingTallies key name

lanes_data structure Blob where
  name : String
  body : ByteArray
  deriving DecidableEq, Repr
  table blobs key name

lanes_data structure Mark where
  id : Int64
  name : String
  code : String
  note : String
  deriving DecidableEq, Repr
  table marks key id
    unique index byName on name
    unique index byCode on code

lanes_data schema PgStoreDb where
  tallies
  modes
  blobs
  marks

lanes_data schema MissingDb where
  missing : missingTallies

/-- `a` set to one more than `b`. -/
def followTxn : TxnM PgStoreDb String Int64 := do
  let b := ((← PgStoreDb.talliesRef.get "b").map (·.count)).getD 0
  discard <| PgStoreDb.talliesRef.upsert { name := "a", count := b + 1 }
  return b + 1

/-- A statement the test sends, on a script's connection. -/
def sql (text : String) : Script Reply :=
  Script.statement { sql := text }

/-- A connection the test holds, beside the store's: the oracles' (`Oracle.Service.Wire`). -/
def other (cfg : Client.Config) : IO Oracle.Service.Wire :=
  Oracle.Service.Wire.connect cfg.host cfg.port

/-- A database on `pool`, its runner holding all of its connections, its calls tried as `flow`
says. -/
def openOn (pool : Pool) (source : Option Postgres.Source := none) (counts : Option Counts := none)
    (flow : CallFlow.Config := {}) (checkout_ms : Nat := 10000) : IO Database :=
  Database.open { pool, runner_max := pool.policy.max, source, counts, checkout_ms,
                  attempts_max := flow.attempts_max,
                  backoff_ms := flow.backoff_ms, backoff_max_ms := flow.backoff_max_ms }

/-- How long the other transaction stays prepared: less than the driver's first waits together. -/
def held_ms : Nat := 30

/-- `followTxn` while a transaction that read `a` and wrote `b` is prepared, as a transaction is
while its `COMMIT` is written to disk, and committed `held_ms` later: the call's outcome, and
whether the other committed; `none` if the server allows no prepared transactions. -/
def againstCommitting (cfg : Client.Config) (db : Database) :
    Async (Option (Outcome String Int64 × Bool)) := do
  let other ← other cfg
  discard <| other.exec (.begin .serializable)
  discard <| other.sql "SELECT count FROM tallies WHERE name = 'a'"
  discard <| other.sql "UPDATE tallies SET count = 7 WHERE name = 'b'"
  unless (← other.sql "PREPARE TRANSACTION 'lanes_store_test'") matches .rows _ do
    other.close
    return none
  let call ← async (PostgresLive.run db "follow" followTxn)
  Std.Async.sleep (.ofNat held_ms)
  let committed := (← other.sql "COMMIT PREPARED 'lanes_store_test'") matches .rows _
  other.close
  return some (← await call, committed)

/-- One more in `a`, which `followTxn` left at 8: it reads the row, then writes it. -/
def addTxn : TxnM PgStoreDb String Int64 := do
  let a := ((← PgStoreDb.talliesRef.get "a").map (·.count)).getD 0
  discard <| PgStoreDb.talliesRef.upsert { name := "a", count := a + 1 }
  return a + 1

/-- Two calls of `addTxn` at once, each of which has read `a` before either writes it: another
session holds the row until both wait for it, then lets go. The first to write commits, and the
other's write is a serialization failure. -/
def together (cfg : Client.Config) (db : Database) (kind : String) :
    Async (List (Outcome String Int64)) := do
  let other ← other cfg
  discard <| other.exec (.begin .readCommitted)
  discard <| other.sql "SELECT count FROM tallies WHERE name = 'a' FOR UPDATE"
  let calls ← [(), ()].mapM fun () => async (PostgresLive.run db kind addTxn)
  for _ in [0:500] do
    if let .rows waiting ← other.sql "SELECT count(*) >= 2 FROM pg_locks WHERE NOT granted" then
      if waiting.rows == [[some "t"]] then break
    Std.Async.sleep 10
  discard <| other.exec .rollback
  other.close
  calls.mapM (await ·)

def countQuery : QueryM PgStoreDb String String := do
  return s!"{((← PgStoreDb.talliesRef.get "a").map (·.count)).getD 0}"

def modeQuery : QueryM PgStoreDb String String := do
  return ((← PgStoreDb.modesRef.get "now").map (·.readOnly)).getD ""

def modeTxn : TxnM PgStoreDb String String :=
  DbM.liftQuery modeQuery

def isolationQuery : QueryM PgStoreDb String String := do
  return ((← PgStoreDb.modesRef.get "iso").map (·.readOnly)).getD ""

def isolationTxn : TxnM PgStoreDb String String :=
  DbM.liftQuery isolationQuery

/-- Classic write-skew check through `Postgres.Database`: two concurrent `TxnM` calls each read
`ws_a` and `ws_b` and clear their own row only when `ws_a + ws_b ≥ 2`. Under `SERIALIZABLE`
(PostgreSQL SSI), `ws_a + ws_b ≥ 1` holds after every round. -/
def writeSkew (db : Database) : Async Bool := do
  let initTxn : TxnM PgStoreDb String Unit := do
    discard <| PgStoreDb.talliesRef.upsert { name := "ws_a", count := 1 }
    discard <| PgStoreDb.talliesRef.upsert { name := "ws_b", count := 1 }
  let clearIfBoth (mine : String) : TxnM PgStoreDb String Unit := do
    let a : Int64 := ((← PgStoreDb.talliesRef.get "ws_a").map (·.count)).getD 0
    let b : Int64 := ((← PgStoreDb.talliesRef.get "ws_b").map (·.count)).getD 0
    if a + b ≥ (2 : Int64) then
      discard <| PgStoreDb.talliesRef.upsert { name := mine, count := 0 }
  let sumQuery : QueryM PgStoreDb String Int64 := do
    let a : Int64 := ((← PgStoreDb.talliesRef.get "ws_a").map (·.count)).getD 0
    let b : Int64 := ((← PgStoreDb.talliesRef.get "ws_b").map (·.count)).getD 0
    return a + b
  let mut ok := true
  for _ in [0:10] do
    unless (← PostgresLive.run db "ws_init" initTxn) == .ok () do ok := false
    let t1 ← async (PostgresLive.run db "ws" (clearIfBoth "ws_a"))
    let t2 ← async (PostgresLive.run db "ws" (clearIfBoth "ws_b"))
    let _ ← await t1
    let _ ← await t2
    match ← PostgresLive.run db "ws_sum" sumQuery with
    | .ok s => if s < 1 then ok := false
    | _ => ok := false
  return ok

/-- The SQLSTATE the server answers a write with, in a transaction begun as a query's. -/
def writeInQuery (db : Database) : Async (Option String) := do
  let written ← db.script do
    discard <| Script.exec (.begin (Postgres.isolationOf .read))
    let reply ← Script.statement (Sql.sqlOpStatement (.upsert tallies.table (tallies.toRow ⟨"a", 0⟩)))
    discard <| Script.exec .rollback
    return reply
  match written with
  | .ok (.error fields) => return some (Sql.sqlstate fields)
  | _ => return none

/-- Calls of transactions that have no operation, on a pool that can open no connection: the
outcomes, and whether the pool stayed empty. -/
def unsent : Async (List (String × Bool)) := do
  let pool ← Pool.new { host := "127.0.0.1", port := 1, sslmode := .disable, timeout_ms := 500
                        conn := { user := "lanes", database := "lanes_test" } }
  let counts ← Lanes.Db.Counts.new
  let db ← openOn pool (counts := some counts) (checkout_ms := 500)
  let r1 ← PostgresLive.run db "all" (pure (5 : Int64) : TxnM PgStoreDb String Int64)
  let r2 ← PostgresLive.run db "all" (DbM.abort "no" : TxnM PgStoreDb String Int64)
  let empty := (← db.connections) == 0
  db.close
  let counted ← counts.read
  return [("postgres store: a transaction with no operation is answered without a connection, and counted",
    [r1, r2] == [.ok 5, .aborted "no"] && empty
      && counted.get "all" == { calls := 2, attempts := 2, committed := 1, aborted := 1 })]

/-- A `get` of a table the database does not have, then `addTxn`, on one database. -/
def refusedFirst (db : Database) : Async (Outcome String Bool × Outcome String Int64) := do
  let missingTxn : TxnM MissingDb String Bool := do
    return (← MissingDb.missingRef.get "a").isSome
  let refused ← PostgresLive.run db "missing" missingTxn
  let added ← PostgresLive.run db "add" addTxn
  return (refused, added)

/-- Read `a`, then insert a body of `size` bytes under its size: whether the name was free. -/
def keepTxn (size : Nat) : TxnM PgStoreDb String Bool := do
  let _ ← PgStoreDb.talliesRef.get "a"
  PgStoreDb.blobsRef.insert { name := s!"{size}", body := ⟨Array.replicate size 0⟩ }

/-- Calls of `keepTxn` one after another on a pool of one connection whose replies hold at most
`replyBytes_max` bytes, and their counts. -/
def kept (cfg : Client.Config) (replyBytes_max : Nat) (sizes : List Nat) :
    Async (List (Outcome String Bool) × Lanes.Db.Tally) := do
  let counts ← Lanes.Db.Counts.new
  let db ← openOn (← Pool.new { cfg with conn := { cfg.conn with replyBytes_max } } { max := 1 })
    (counts := some counts)
  let results ← sizes.mapM fun sz => PostgresLive.run db "all" (keepTxn sz)
  db.close
  return (results, (← counts.read).get "all")

def ids : Sql.Sequence := { name := "lanes_store_test_ids", block := 4 }

/-- Two fresh ids. Its transaction has no SQL operation, so the call only touches the sequence source. -/
def givenTxn : TxnM PgStoreDb String (List Int64) := do
  let id0 ← DbM.freshId
  let id1 ← DbM.freshId
  return [id0, id1]

/-- What eight calls, one after another, are given on a pool of two connections. -/
def inTurn (cfg : Client.Config) : Async (List (Outcome String (List Int64))) := do
  let db ← openOn (← Pool.new cfg { max := 2 }) (some ⟨ids⟩)
  let given ← (List.range 8).mapM fun _ => PostgresLive.run db "ids" givenTxn
  db.close
  return given

/-- An update of mark 1 to `name`, `code` and a new note, in a transaction of its own that is
rolled back: whether it wrote, and the predicate locks it then held on each unique index. -/
def updateLocks (name code : String) : Script (Option (Bool × String × String)) := do
  let locks (index : Nat) :=
    let name := Sql.quote (marks.table.name ++ "_" ++ ((marks.table.indexes[index]?.map (·.name)).getD ""))
    s!"SELECT count(*) FROM pg_locks WHERE pid = pg_backend_pid() AND mode = 'SIReadLock' AND relation = '{name}'::regclass"
  discard <| Script.exec (.begin .serializable)
  let update ← Script.statement (Sql.sqlOpStatement
    (.update marks.table [.int 1, .text name, .text code, .text "noted"] false))
  let byName ← sql (locks 0)
  let byCode ← sql (locks 1)
  discard <| Script.exec .rollback
  match update, byName, byCode with
  | .rows u, .rows n, .rows c =>
    match n.rows, c.rows with
    | [[some n]], [[some c]] => return some (u.rows.length == 1, n, c)
    | _, _ => return none
  | _, _, _ => return none

/-- Mark 1 is `("a", "x")` and mark 2 `("b", "y")`: an update of mark 1 that keeps both unique
values, one that changes its name, and one that takes mark 2's code. -/
def uniqueLocks (db : Database) : Async (List (Option (Bool × String × String))) := do
  let answers ← db.script do
    discard <| sql "INSERT INTO marks (id, name, code, note) VALUES (1, 'a', 'x', ''), (2, 'b', 'y', '')"
    [("a", "x"), ("c", "x"), ("a", "y")].mapM fun (name, code) => updateLocks name code
  match answers with
  | .ok answers => return answers
  | _ => return []

def reset (cfg : Client.Config) : Async (List String) :=
  Database.once cfg do
    for text in ["ROLLBACK PREPARED 'lanes_store_test'", "DROP TABLE IF EXISTS tallies",
        "DROP TABLE IF EXISTS blobs", "DROP TABLE IF EXISTS marks", "DROP VIEW IF EXISTS modes",
        s!"DROP SEQUENCE IF EXISTS {Sql.quote ids.name}",
        "CREATE VIEW modes AS SELECT 'now'::text AS name, current_setting('transaction_read_only') AS read_only UNION ALL SELECT 'iso'::text AS name, current_setting('transaction_isolation') AS read_only"] do
      discard <| sql text
    let errors ← Postgres.create [tallies.table, blobs.table, marks.table] [ids]
    discard <| sql "INSERT INTO tallies (name, count) VALUES ('a', 0), ('b', 0)"
    return errors

lanes_data structure Widget where
  id : Int64
  tag : String
  score : Int64
  raw : ByteArray
  note : Option String := none
  deriving DecidableEq, Repr
  table widgets key id
    index byTag on tag, id

lanes_data structure WidgetCode where
  id : Int64
  code : String
  grp : String
  deriving DecidableEq, Repr
  table widget_codes key id
    unique index byCode on code

lanes_data schema WidgetDb where
  widgets
  codes : widget_codes

inductive WidgetErr where
  | rejected (code : Nat)
  deriving DecidableEq, Repr

def widgetSeq : Sql.Sequence := { name := "lanes_widget_ids", block := 4 }

/-- Live `DbM` / `Db.Store` suite against real PostgreSQL 16:
`DbM.both` 1-RTT pipelining, `NULLS FIRST/LAST`, unique secondary-index guards on all writes
including `updateWhere`, duplicate-col `SetClause`, `LIKE`/`ILIKE` `ESCAPE ''`, typed abort `E`,
`RETURNING`, `= ANY`, tuple keyset scan, aggregates, non-deadlocking
`freshId` refill with `Pool.Config.max = 1`, `bytea_output=hex`,
`pg_constraint` FK verification, and the runner's slice. -/
def dbmLive (cfg : Client.Config) : Async (List (String × Bool)) := do
  let pool ← Pool.new cfg { max := 2, waiting_max := 8 }
  let src : Postgres.Source := ⟨widgetSeq⟩
  let counts ← Lanes.Db.Counts.new
  let db ← openOn pool (some src) (some counts)
  let setup ← db.problems do
    discard <| sql "DROP TABLE IF EXISTS widget_codes; DROP TABLE IF EXISTS widgets; DROP SEQUENCE IF EXISTS lanes_widget_ids"
    Postgres.create [widgets.table, widget_codes.table] [widgetSeq]
  unless setup.isEmpty do
    db.close
    return [("postgres dbm: schema created", false)]
  let w := WidgetDb.widgetsRef
  let wc := WidgetDb.codesRef
  -- 1. freshId + insert + bytea_output=hex round-trip + = ANY with quotes/braces/empty.
  let seedTxn : TxnM WidgetDb String (Int64 × Int64 × Int64) := do
    let id1 ← DbM.freshId
    let id2 ← DbM.freshId
    let id3 ← DbM.freshId
    let _ ← w.insert { id := id1, tag := "a\"b,c{d}", score := 10, raw := ⟨#[0, 1, 255, 0xde, 0xad]⟩, note := some "n1" }
    let _ ← w.insert { id := id2, tag := "vip", score := 30, raw := ⟨#[0x41, 0x42]⟩, note := none }
    let _ ← w.insert { id := id3, tag := "vip\\", score := 50, raw := .empty, note := some "n3" }
    return (id1, id2, id3)
  let seeded ← PostgresLive.run db "seed" seedTxn
  let .ok (id1, id2, id3) := seeded
    | do db.close; return [("postgres dbm: freshId + insert + bytea committed", false)]
  let idsDistinct := id1 != id2 && id2 != id3 && id1 != id3 && 0 < id1 && 0 < id2 && 0 < id3
  let minId := min id1 (min id2 id3)
  let afterMin := ([id1, id2, id3].filter (· != minId)).mergeSort (· ≤ ·)
  let top2Ids := ([id1, id2, id3].mergeSort (· ≤ ·)).take 2
  -- 2. DbM.both 1-RTT extended-query pipelining (check frontier batches 2 ops) + NULLS FIRST/LAST + LIKE trailing \.
  let pairQ : QueryM WidgetDb String (Option Widget × Option Widget) :=
    DbM.both (w.get id1) (w.get id2)
  let frontierBatched :=
    match Lanes.Postgres.DbFrontier.collect { now_ms := 0, seed := 0 } pairQ with
    | .finalBatch ops _ | .batch ops _ => ops.length == 2
    | _ => false
  let readQ : QueryM WidgetDb String
      (Option Widget × List Widget × List Widget × Nat × Bool × Int64 × Option Int64 × Option Int64
        × Option (Int64 × Nat) × List Widget × List Widget × List Widget × List Widget × List Widget) := do
    let (g1, many) ← DbM.both (w.get id1) (w.getMany [id1, id3])
    let (emptyMany, cnt) ← DbM.both (w.getMany []) (w.countWhere (widgets.col.tag.like "vip%"))
    let (ex, tot) ← DbM.both (w.existsWhere (widgets.col.score.ge 50))
      (w.sumWhere (widgets.col.tag.like "vip%") widgets.col.score)
    let (mn, mx) ← DbM.both (w.minWhere WhereClause.true_ widgets.col.score)
      (w.maxWhere WhereClause.true_ widgets.col.score)
    let (av, pg) ← DbM.both (w.avgWhere (widgets.col.tag.like "vip%") widgets.col.score)
      (w.scanKeyset WhereClause.true_ (KeysetOrder.of1 widgets.col.id .asc) (.after minId) 2)
    let (nullAsc, nullDesc) ← DbM.both
      (w.scanWhere WhereClause.true_ widgets.col.note.asc 10)
      (w.scanWhere WhereClause.true_ widgets.col.note.desc 10)
    let (likeSlash, ilikeSlash) ← DbM.both
      (w.scanWhere (widgets.col.tag.like "vip\\") widgets.col.id.asc 10)
      (w.scanWhere (widgets.col.tag.ilike "VIP\\") widgets.col.id.asc 10)
    return (g1, many, emptyMany, cnt, ex, tot, mn, mx, av, pg, nullAsc, nullDesc, likeSlash, ilikeSlash)
  let readRes ← PostgresLive.run db "read" readQ
  let readOk := match readRes with
    | .ok (g1, many, emptyMany, cnt, ex, tot, mn, mx, av, pg, nullAsc, nullDesc, likeSlash, ilikeSlash) =>
      frontierBatched && idsDistinct
        && g1 == some { id := id1, tag := "a\"b,c{d}", score := 10, raw := ⟨#[0, 1, 255, 0xde, 0xad]⟩, note := some "n1" }
        && many.length == 2 && emptyMany.isEmpty
        && cnt == 2 && ex == true && tot == 80
        && mn == some 10 && mx == some 50 && av == some (80, 2)
        && pg.map (·.id) == afterMin
        && nullAsc.map (·.id) == [id2, id1, id3]
        && nullDesc.map (·.id) == [id3, id1, id2]
        && likeSlash.map (·.id) == [id3]
        && ilikeSlash.map (·.id) == [id3]
    | _ => false
  -- 3. = ANY on text + duplicate-col SetClause + RETURNING + write-then-liftQuery(both).
  let writeTxn : TxnM WidgetDb String
      (List Widget × Option Widget × Option Widget × Option Widget × List Widget × List Widget × Option Widget × Nat) := do
    let anyText ← w.scanWhere (widgets.col.tag.anyOf ["a\"b,c{d}", "missing"]) widgets.col.id.asc 10
    let rep ← w.replaceReturning { id := id1, tag := "a\"b,c{d}", score := 15, raw := ⟨#[0, 255]⟩, note := some "rep" }
    -- Duplicate-column SetClause (score set twice, last write wins: 35)
    let pat ← w.patchReturning id2
      (widgets.col.score.setCol 1 ++ widgets.col.score.setCol 35 ++ widgets.col.note.setCol (some "patched"))
    -- Read after write via liftQuery (both ...) must observe the updated row!
    let (seenAfterWrite, _) ← DbM.liftQuery (DbM.both (w.get id2) DbM.nowMs)
    let upd ← w.updateWhere (widgets.col.tag.like "vip%")
      (widgets.col.tag.setCol "temp" ++ widgets.col.tag.setCol "gold")
    let locked ← w.scanWhere (widgets.col.score.ge 15) widgets.col.id.asc 2
    let del ← w.deleteReturning id3
    let delCnt ← w.deleteWhereCount (widgets.col.score.le 15)
    return (anyText, rep, pat, seenAfterWrite, upd, locked, del, delCnt)
  let writeRes ← PostgresLive.run db "write" writeTxn
  let writeOk := match writeRes with
    | .ok (anyText, rep, pat, seenAfterWrite, upd, locked, del, delCnt) =>
      anyText.map (·.id) == [id1]
        && rep.map (·.score) == some 15
        && pat.map (·.score) == some 35
        && pat.map (·.note) == some (some "patched")
        && seenAfterWrite == pat
        && upd.length == 2 && upd.all (·.tag == "gold")
        && locked.map (·.id) == top2Ids
        && del.map (·.id) == some id3
        && delCnt == 1
    | _ => false
  -- 4. Unique secondary index conflict on insert, upsert, replace, patch, updateWhere (1 attempt, zero 23505 retries!)
  let uniqTxn : TxnM WidgetDb String (Bool × Bool × Bool × Bool × Bool × List WidgetCode × Nat) := do
    let ok1 ← wc.insert { id := 1, code := "C1", grp := "g" }
    let ok2 ← wc.insert { id := 2, code := "C2", grp := "g" }
    let insClash ← wc.insert { id := 3, code := "C1", grp := "g" }
    let upClash ← wc.upsert { id := 2, code := "C1", grp := "g" }
    let repClash ← wc.replace { id := 2, code := "C1", grp := "g" }
    let patClash ← wc.patch 2 (widget_codes.col.code.setCol "C1")
    let uwClash ← wc.updateWhere (widget_codes.col.grp.eq "g") (widget_codes.col.code.setCol "DUP")
    let uwCntClash ← wc.updateWhereCount (widget_codes.col.grp.eq "g") (widget_codes.col.code.setCol "DUP")
    return (ok1 && ok2, insClash, upClash, repClash, patClash, uwClash, uwCntClash)
  let uniqRes ← PostgresLive.run db "uniq" uniqTxn
  let uniqTally := (← counts.read).get "uniq"
  let uniqOk := (match uniqRes with
      | .ok (true, false, false, false, false, [], 0) => true
      | _ => false)
    && uniqTally.attempts == 1 && uniqTally.conflicts == 0
  -- 5. Typed abort E rolls back earlier write cleanly on PostgreSQL 16
  let abortTxn : TxnM WidgetDb WidgetErr Unit := do
    discard <| w.patch id2 (widgets.col.score.setCol 99999)
    DbM.abort (.rejected 42)
  let abortRes ← PostgresLive.run db "abortE" abortTxn
  let afterAbort ← PostgresLive.run db "afterAbort"
    (w.get id2 : QueryM WidgetDb String (Option Widget))
  let abortOk := abortRes == .aborted (.rejected 42)
    && (match afterAbort with | .ok (some row) => row.score == 35 | _ => false)
  -- 5b. Pipelined writes in TxnM (`DbM.both` / `both3`) with 1-RTT tail COMMIT coalescing,
  --     left-to-right read-after-write ordering, and atomic rollback on domain abort.
  let pipeWriteTxn : TxnM WidgetDb String (Bool × Bool × Option Widget) :=
    DbM.both3
      (w.insert { id := 7001, tag := "pw1", score := 11, raw := .empty, note := some "p1" })
      (w.insert { id := 7002, tag := "pw2", score := 22, raw := .empty, note := some "p2" })
      (w.get 7001)
  let pipeWriteRes ← PostgresLive.run db "pipeWrite" pipeWriteTxn
  let pipeAbortTxn : TxnM WidgetDb WidgetErr Unit := do
    let _ ← DbM.both
      (w.patch 7001 (widgets.col.score.setCol 8888))
      (w.patch 7002 (widgets.col.score.setCol 9999))
    DbM.abort (.rejected 7)
  let pipeAbortRes ← PostgresLive.run db "pipeAbort" pipeAbortTxn
  let pipeLeftAbortTxn : TxnM WidgetDb WidgetErr (Unit × Bool) :=
    DbM.both
      (do
        discard <| w.patch 7001 (widgets.col.score.setCol 7777)
        DbM.abort (.rejected 8))
      (w.patch 7002 (widgets.col.score.setCol 6666))
  let pipeLeftAbortRes ← PostgresLive.run db "pipeLeftAbort" pipeLeftAbortTxn
  let afterPipe ← PostgresLive.run db "afterPipe"
    (DbM.both (w.get 7001) (w.get 7002) : QueryM WidgetDb String (Option Widget × Option Widget))
  let pipeWriteOk :=
    (match pipeWriteRes with
      | .ok (true, true, some row1) => row1.score == 11 && row1.tag == "pw1"
      | _ => false)
    && pipeAbortRes == .aborted (.rejected 7)
    && pipeLeftAbortRes == .aborted (.rejected 8)
    && (match afterPipe with
      | .ok (some r1, some r2) => r1.score == 11 && r2.score == 22
      | _ => false)
  -- 7. freshId refill with Pool.Config.max = 1 and block = 2 does NOT deadlock + source = none fails closed!
  let pool1 ← Pool.new cfg { max := 1, waiting_max := 4 }
  let seqSmall : Sql.Sequence := { name := "lanes_widget_small_ids", block := 2 }
  let srcSmall : Postgres.Source := ⟨seqSmall⟩
  let small ← openOn pool1 (some srcSmall)
  discard <| small.script do
    discard <| sql "DROP SEQUENCE IF EXISTS lanes_widget_small_ids"
    discard <| Script.statement seqSmall.create
  let fiveIdsTxn : TxnM WidgetDb String (List Int64) := do
    let a ← DbM.freshId
    discard <| w.insert { id := a, tag := "s1", score := 1, raw := .empty }
    let b ← DbM.freshId
    let c ← DbM.freshId
    let d ← DbM.freshId
    let e ← DbM.freshId
    discard <| w.insert { id := e, tag := "s5", score := 5, raw := .empty }
    return [a, b, c, d, e]
  let fiveRes ← PostgresLive.run small "refill1" fiveIdsTxn
  small.close
  let noSource ← openOn pool1
  let noSrcRes ← PostgresLive.run noSource "noSrc" (DbM.freshId : TxnM WidgetDb String Int64)
  noSource.close
  let freshRefillOk :=
    (match fiveRes with | .ok xs => xs.length == 5 && xs.eraseDups.length == 5 && xs.all (0 < ·) | _ => false)
    && (match noSrcRes with | .failed why => why.describe.contains "Postgres.Source" | _ => false)
  -- 7b. Concurrent ID-block allocation: 8 tasks x 10 freshIds on block=4 yields 80 distinct positive IDs
  let srcConc : Postgres.Source := ⟨{ name := "test_widgets_ids_conc", block := 4 }⟩
  let conc ← openOn pool (some srcConc)
  discard <| conc.script do
    discard <| sql "DROP SEQUENCE IF EXISTS test_widgets_ids_conc"
    discard <| sql "CREATE SEQUENCE test_widgets_ids_conc AS bigint INCREMENT BY 4 MINVALUE 1 NO CYCLE"
  let tenIdsTxn : TxnM WidgetDb String (List Int64) := do
    let mut out : List Int64 := []
    for _ in [0:10] do
      let id ← DbM.freshId
      out := id :: out
    return out
  let idTasks ← (List.range 8).mapM fun _ =>
    (PostgresLive.run conc "idConc" tenIdsTxn).asTask
  let idOuts ← idTasks.mapM fun t => Std.Async.await t
  let allConcIds := idOuts.foldl (init := []) fun acc o => match o with | .ok xs => acc ++ xs | _ => acc
  conc.close
  let freshConcOk := idOuts.all (fun o => o matches .ok _)
    && allConcIds.length == 80 && allConcIds.eraseDups.length == 80 && allConcIds.all (0 < ·)
  -- 8. The runner's slice (`runner_max = Pool.Config.max = 2`) under 4 concurrent queries.
  let maxSeen ← IO.mkRef 0
  let tasks ← (List.range 4).mapM fun _ => (do
    let r ← db.script (sql "SELECT pg_sleep(0.05)")
    let cur ← db.connections
    maxSeen.modify (max · cur)
    return r).asTask
  let concRes ← tasks.mapM fun t => Std.Async.await t
  let openedEnd ← db.connections
  let peak := max (← maxSeen.get) openedEnd
  let budgetOk := concRes.all (· matches .ok (.rows _)) && peak ≤ 2
  db.close
  return [
    ("postgres dbm: 1-RTT both pipelining, NULLS FIRST/LAST, LIKE ESCAPE '', = ANY, keyset, aggregates, freshId, bytea_output=hex",
      readOk),
    ("postgres dbm: RETURNING, duplicate-col SetClause dedup, write-then-liftQuery(both)",
      writeOk),
    ("postgres dbm: unique secondary index conflicts on insert/upsert/replace/patch/updateWhere return cleanly in 1 attempt",
      uniqOk),
    ("postgres dbm: typed abort E rolls back earlier writes and returns Outcome.aborted",
      abortOk),
    ("postgres dbm: TxnM DbM.both/both3 write pipelining preserves left-to-right order and rolls back atomically on abort",
      pipeWriteOk),
    ("postgres dbm: freshId refills across block boundaries with Pool.Config.max=1 without deadlock and fails closed when source=none",
      freshRefillOk),
    ("postgres dbm: concurrent freshId calls across block boundaries produce distinct positive IDs",
      freshConcOk),
    ("postgres dbm: the runner opens at most runner_max connections under concurrent calls",
      budgetOk) ]

def live : IO (List (String × Bool)) := do
  let unsent ← unsent.block
  let some base ← LanesTests.PostgresLive.server
    | return unsent ++ (← Lanes.Testing.skip "postgres store" .postgres)
  let cfg := base
  let errors ← (reset cfg).block
  unless errors.isEmpty do return [(s!"postgres store: the table is created: {errors}", false)]
  let pool ← Pool.new cfg
  let db ← openOn pool
  let some (followed, otherCommitted) ← (againstCommitting cfg db).block
    | do db.close.block; return unsent ++ (← Lanes.Testing.skip "postgres store" .postgresPrepared)
  let counts ← Lanes.Db.Counts.new
  let countedDb ← openOn pool (counts := some counts)
  let onceDb ← openOn pool (counts := some counts) (flow := { attempts_max := 1 })
  let retried ← (together cfg countedDb "add").block
  let once ← (together cfg onceDb "once").block
  let a1 ← (PostgresLive.run countedDb "asked" (do return s!"{← addTxn}" : TxnM PgStoreDb String String)).block
  let a2 ← (PostgresLive.run countedDb "count" countQuery).block
  let a3 ← (PostgresLive.run countedDb "asked" modeQuery).block
  let a4 ← (PostgresLive.run countedDb "asked" modeTxn).block
  let isoQ ← (PostgresLive.run countedDb "iso" isolationQuery).block
  let isoT ← (PostgresLive.run countedDb "iso" isolationTxn).block
  let wsOk ← (writeSkew db).block
  let refused ← (writeInQuery db).block
  let (refusedFirst, addedAfter) ← (refusedFirst db).block
  let inTurn ← (inTurn cfg).block
  let (large, largeCounted) ←
    (kept { cfg with conn := { cfg.conn with message_max := 2048 } } cfg.conn.replyBytes_max [1500, 16, 16]).block
  let (overRow, overRowCounted) ← (kept cfg cfg.conn.replyBytes_max [600000, 17]).block
  let (long, longCounted) ← (kept cfg 8 [32, 32]).block
  let uniqueLocks ← (uniqueLocks db).block
  let dbmResults ← (dbmLive cfg).block
  let page := Metrics.render (← counts.metrics)
  let counted ← counts.read
  for d in [db, countedDb, onceDb] do d.close.block
  return unsent ++ [
    ("postgres store: a first statement the server refuses, sent with BEGIN, fails the call with its SQLSTATE, and the next call commits",
      refusedFirst == .failed (.error "42P01") && addedAfter == .ok 13),
    ("postgres store: a call that conflicts with a transaction that is committing waits, \
      and commits after it, reading what it wrote", otherCommitted && followed == .ok 8),
    ("postgres store: of two calls that conflict on a row, one is rolled back once and both commit",
      retried.contains (.ok 9) && retried.contains (.ok 10)),
    ("postgres store: the counts show both calls, their three attempts, the conflict and both commits",
      counted.get "add" == { calls := 2, attempts := 3, conflicts := 1, committed := 2 }),
    ("postgres store: with one attempt each, one commits and the other fails at the bound",
      once.contains (.ok 11) && once.contains (.failed .conflict)),
    ("postgres store: the counts show its conflict and both outcomes, under its own kind",
      counted.get "once" == { calls := 2, attempts := 2, conflicts := 1, committed := 1, conflicted := 1 }),
    ("postgres store: a query reads what a transaction wrote",
      [a1, a2] == [.ok "12", .ok "12"]),
    ("postgres store: a query's call runs in a read-only transaction, and a transaction's does not",
      [a3, a4] == [.ok "on", .ok "off"]),
    ("postgres store: both queries and transactions run at SERIALIZABLE isolation, preventing write skew",
      [isoQ, isoT] == [.ok "serializable", .ok "serializable"] && wsOk),
    ("postgres store: a query's call and its attempt are counted under its kind",
      counted.get "count" == { calls := 1, attempts := 1, committed := 1 }),
    ("postgres store: the server refuses a write in a transaction begun as a query's",
      refused == some "25006"),
    ("postgres store: calls one after another take ids of two blocks in turn, a block fetched when one is used up",
      inTurn == [[1, 5], [2, 6], [3, 7], [4, 8], [9, 13], [10, 14], [11, 15], [12, 16]].map .ok),
    ("postgres store: a statement past message_max fails its call with 54000 after one attempt, and the next call on the connection commits",
      large == [.failed (.error "54000"), .ok true, .ok false]
        && largeCounted == { calls := 3, attempts := 3, committed := 2, errors := 1 }),
    ("postgres store: a row past Table.rowBytes_max aborts before sending, and the next call commits",
      (overRow matches [.failed _, .ok true])
        && overRowCounted == { calls := 2, attempts := 2, committed := 1, errors := 1 }),
    ("postgres store: a reply past replyBytes_max fails its call with 54000 after one attempt, and the connection answers the next",
      long == [.failed (.error "54000"), .failed (.error "54000")]
        && longCounted == { calls := 2, attempts := 2, errors := 2 }),
    ("postgres store: an update that keeps its row's unique values writes and holds no predicate "
        ++ "lock on a unique index; one that changes a value holds one on that index alone",
      uniqueLocks.take 2 == [some (true, "0", "0"), some (true, "1", "0")]),
    ("postgres store: an update to a unique value another row has does not write",
      (uniqueLocks.drop 2).map (·.map (·.1)) == [some false]),
    ("postgres store: the counts are metrics for the server's page",
      page.contains "lanes_store_conflicts_total{kind=\"add\"} 1\n"
        && page.contains "lanes_store_calls_ended_total{kind=\"once\",outcome=\"conflict\"} 1\n") ]
    ++ dbmResults

end LanesTests.PostgresStore
