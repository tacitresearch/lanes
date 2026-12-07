/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lanes
import Lanes.Services.Postgres
import LanesTests.PostgresLive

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
  tallies : String => Tally := tallies
  modes : String => Mode := modes
  blobs : String => Blob := blobs
  marks : Int64 => Mark := marks

lanes_data schema MissingDb where
  missing : String => Missing := missingTallies

/-- `a` set to one more than `b`. -/
def followTxn : TxnM PgStoreDb Int64 := do
  let b := ((← PgStoreDb.talliesRef.get "b").map (·.count)).getD 0
  discard <| PgStoreDb.talliesRef.upsert { name := "a", count := b + 1 }
  return b + 1

def exec (s : Session) (sql : String) : Async Reply :=
  s.exec (.statement { sql })

/-- How long the other transaction stays prepared: less than the driver's first waits together. -/
def held_ms : Nat := 30

/-- `followTxn` while a transaction that read `a` and wrote `b` is prepared, as a transaction is
while its `COMMIT` is written to disk, and committed `held_ms` later: the call's outcome, and
whether the other committed; `none` if the server allows no prepared transactions. -/
def againstCommitting (cfg : Client.Config) (pool : Pool) :
    Async (Option (Outcome String Int64 × Bool)) := do
  let .ok other ← connect cfg | return some (.failed "unavailable", false)
  discard <| other.exec (.begin .serializable)
  discard <| exec other "SELECT count FROM tallies WHERE name = 'a'"
  discard <| exec other "UPDATE tallies SET count = 7 WHERE name = 'b'"
  unless (← exec other "PREPARE TRANSACTION 'lanes_store_test'") matches .rows _ do
    other.close
    return none
  let call ← async (Typed.runDbM pool none none "follow" {} 10000 followTxn)
  Std.Async.sleep (.ofNat held_ms)
  let committed := (← exec other "COMMIT PREPARED 'lanes_store_test'") matches .rows _
  other.close
  return some (← await call, committed)

/-- One more in `a`, which `followTxn` left at 8: it reads the row, then writes it. -/
def addTxn : TxnM PgStoreDb Int64 := do
  let a := ((← PgStoreDb.talliesRef.get "a").map (·.count)).getD 0
  discard <| PgStoreDb.talliesRef.upsert { name := "a", count := a + 1 }
  return a + 1

/-- Two calls of `addTxn` at once, each of which has read `a` before either writes it: another
session holds the row until both wait for it, then lets go. The first to write commits, and the
other's write is a serialization failure. -/
def together (cfg : Client.Config) (pool : Pool) (kind : String) (counts : Option Counts)
    (flow : CallFlow.Config := {}) : Async (List (Outcome String Int64)) := do
  let .ok other ← connect cfg | return []
  discard <| other.exec (.begin .readCommitted)
  discard <| exec other "SELECT count FROM tallies WHERE name = 'a' FOR UPDATE"
  let calls ← [(), ()].mapM fun () =>
    async (Typed.runDbM pool none counts kind flow 10000 addTxn)
  for _ in [0:500] do
    if let .rows waiting ← exec other "SELECT count(*) >= 2 FROM pg_locks WHERE NOT granted" then
      if waiting.rows == [[some "t"]] then break
    Std.Async.sleep 10
  discard <| other.exec .rollback
  other.close
  calls.mapM (await ·)

def countQuery : QueryM PgStoreDb String := do
  return s!"{((← PgStoreDb.talliesRef.get "a").map (·.count)).getD 0}"

def modeQuery : QueryM PgStoreDb String := do
  return ((← PgStoreDb.modesRef.get "now").map (·.readOnly)).getD ""

def modeTxn : TxnM PgStoreDb String :=
  DbM.liftQuery modeQuery

/-- The SQLSTATE the server answers a write with, in a transaction begun as a query's. -/
def writeInQuery (cfg : Client.Config) : Async (Option String) := do
  let .ok s ← connect cfg | return none
  discard <| s.exec (.begin (Typed.isolationOf .read))
  let reply ← s.exec (.statement (Sql.sqlOpStatement (.upsert tallies.table (tallies.toRow ⟨"a", 0⟩))))
  discard <| s.exec .rollback
  s.close
  match reply with
  | .error fields => return some (Sql.sqlstate fields)
  | _ => return none

/-- Calls of transactions that have no operation, on a pool that can open no connection: the
outcomes, and whether the pool stayed empty. -/
def unsent : Async (List (String × Bool)) := do
  let pool ← Pool.new { host := "127.0.0.1", port := 1, sslmode := .disable, timeout_ms := 500
                        conn := { user := "lanes", database := "lanes_test" } }
  let counts ← Lanes.Db.Counts.new
  let r1 ← Typed.runDbM pool none (some counts) "all" {} 500 (pure (5 : Int64) : TxnM PgStoreDb Int64)
  let r2 ← Typed.runDbM pool none (some counts) "all" {} 500 (DbM.abort "no" : TxnM PgStoreDb Int64)
  let empty := (← pool.state.get).size == 0
  return [("postgres store: a transaction with no operation is answered without a connection, and counted",
    [r1, r2] == [.ok 5, .aborted "no"] && empty
      && (← counts.read).get "all" == { calls := 2, attempts := 2, committed := 1, aborted := 1 })]

/-- A `get` of a table the database does not have, then `addTxn`, on one pool. -/
def refusedFirst (pool : Pool) : Async (Outcome String Bool × Outcome String Int64) := do
  let missingTxn : TxnM MissingDb Bool := do
    return (← MissingDb.missingRef.get "a").isSome
  let refused ← Typed.runDbM pool none none "missing" {} 10000 missingTxn
  let added ← Typed.runDbM pool none none "add" {} 10000 addTxn
  return (refused, added)

/-- Read `a`, then insert a body of `size` bytes under its size: whether the name was free. -/
def keepTxn (size : Nat) : TxnM PgStoreDb Bool := do
  let _ ← PgStoreDb.talliesRef.get "a"
  PgStoreDb.blobsRef.insert { name := s!"{size}", body := ⟨Array.replicate size 0⟩ }

/-- Calls of `keepTxn` one after another on a pool of one connection whose replies hold at most
`replyBytes_max` bytes, and their counts. -/
def kept (cfg : Client.Config) (replyBytes_max : Nat) (sizes : List Nat) :
    Async (List (Outcome String Bool) × Lanes.Db.Tally) := do
  let counts ← Lanes.Db.Counts.new
  let pool ← Pool.new { cfg with conn := { cfg.conn with replyBytes_max } } { max := 1 }
  let results ← sizes.mapM fun sz => Typed.runDbM pool none (some counts) "all" {} 10000 (keepTxn sz)
  return (results, (← counts.read).get "all")

def ids : Sql.Sequence := { name := "lanes_store_test_ids", block := 4 }

/-- Two fresh ids. Its transaction has no SQL operation, so the call only touches the sequence source. -/
def givenTxn : TxnM PgStoreDb (List Int64) := do
  let id0 ← DbM.freshId
  let id1 ← DbM.freshId
  return [id0, id1]

/-- What eight calls, one after another, are given on a pool of two connections. -/
def inTurn (cfg : Client.Config) : Async (List (Outcome String (List Int64))) := do
  let pool ← Pool.new cfg { max := 2 }
  let src ← Typed.Source.new ids
  (List.range 8).mapM fun _ => Typed.runDbM pool (some src) none "ids" {} 10000 givenTxn

/-- An update of mark 1 to `name`, `code` and a new note, in a transaction of its own that is
rolled back: whether it wrote, and the predicate locks it then held on each unique index. -/
def updateLocks (s : Session) (name code : String) : Async (Option (Bool × String × String)) := do
  let locks (index : Nat) :=
    let name := Sql.quote (marks.table.name ++ "_" ++ ((marks.table.indexes[index]?.map (·.name)).getD ""))
    s!"SELECT count(*) FROM pg_locks WHERE pid = pg_backend_pid() AND mode = 'SIReadLock' AND relation = '{name}'::regclass"
  discard <| s.exec (.begin .serializable)
  let update ← s.exec (.statement (Sql.sqlOpStatement
    (.update marks.table [.int 1, .text name, .text code, .text "noted"] false)))
  let byName ← exec s (locks 0)
  let byCode ← exec s (locks 1)
  discard <| s.exec .rollback
  match update, byName, byCode with
  | .rows u, .rows n, .rows c =>
    match n.rows, c.rows with
    | [[some n]], [[some c]] => return some (u.rows.length == 1, n, c)
    | _, _ => return none
  | _, _, _ => return none

/-- Mark 1 is `("a", "x")` and mark 2 `("b", "y")`: an update of mark 1 that keeps both unique
values, one that changes its name, and one that takes mark 2's code. -/
def uniqueLocks (cfg : Client.Config) : Async (List (Option (Bool × String × String))) := do
  let .ok s ← connect cfg | return []
  discard <| exec s "INSERT INTO marks (id, name, code, note) VALUES (1, 'a', 'x', ''), (2, 'b', 'y', '')"
  let answers ← [("a", "x"), ("c", "x"), ("a", "y")].mapM fun (name, code) => updateLocks s name code
  s.close
  return answers

def reset (cfg : Client.Config) : Async (List String) := do
  match ← connect cfg with
  | .error _ => return ["cannot connect"]
  | .ok s =>
    discard <| exec s "ROLLBACK PREPARED 'lanes_store_test'"
    discard <| exec s "DROP TABLE IF EXISTS tallies"
    discard <| exec s "DROP TABLE IF EXISTS blobs"
    discard <| exec s "DROP TABLE IF EXISTS marks"
    discard <| exec s "DROP VIEW IF EXISTS modes"
    discard <| exec s s!"DROP SEQUENCE IF EXISTS {Sql.quote ids.name}"
    discard <| exec s "CREATE VIEW modes AS SELECT 'now'::text AS name, current_setting('transaction_read_only') AS read_only"
    let errors ← Typed.create s [tallies.table, blobs.table, marks.table] [ids]
    discard <| exec s "INSERT INTO tallies (name, count) VALUES ('a', 0), ('b', 0)"
    s.close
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
  widgets : Int64 => Widget := widgets
  codes : Int64 => WidgetCode := widget_codes

inductive WidgetErr where
  | rejected (code : Nat)
  deriving DecidableEq, Repr

def widgetSeq : Sql.Sequence := { name := "lanes_widget_ids", block := 4 }

/-- Live v0.1 `DbM` / `TypedStore` suite against real PostgreSQL 16:
`DbM.both` 1-RTT pipelining, `NULLS FIRST/LAST`, unique secondary-index guards on all writes
including `updateWhere`, duplicate-col `SetClause`, `LIKE`/`ILIKE` `ESCAPE ''`, typed abort `E`,
`RETURNING`, `= ANY`, tuple keyset scan, `FOR UPDATE SKIP LOCKED`, aggregates, non-deadlocking
`freshId` refill with `Pool.Config.max = 1`, standalone read-only `RawQuery`, `bytea_output=hex`,
`pg_constraint` FK verification, and `Budget`. -/
def dbmLive (cfg : Client.Config) : Async (List (String × Bool)) := do
  let pool ← Pool.new cfg { max := 2, waiting_max := 8 }
  let setupOk ← pool.withSession 10000 fun s => do
    discard <| s.exec (.statement {
      sql := "DROP TABLE IF EXISTS widget_codes; DROP TABLE IF EXISTS widgets; DROP SEQUENCE IF EXISTS lanes_widget_ids" })
    let errs ← Typed.create s [widgets.table, widget_codes.table] [widgetSeq]
    return errs.isEmpty
  unless setupOk matches .ok true do
    pool.close
    return [("postgres dbm: schema created", false)]
  let src ← Typed.Source.new widgetSeq
  let w := WidgetDb.widgetsRef
  let wc := WidgetDb.codesRef
  let counts ← Lanes.Db.Counts.new
  -- 1. freshId + insert + bytea_output=hex round-trip + = ANY with quotes/braces/empty.
  let seedTxn : TxnM WidgetDb (Int64 × Int64 × Int64) := do
    let id1 ← DbM.freshId
    let id2 ← DbM.freshId
    let id3 ← DbM.freshId
    let _ ← w.insert { id := id1, tag := "a\"b,c{d}", score := 10, raw := ⟨#[0, 1, 255, 0xde, 0xad]⟩, note := some "n1" }
    let _ ← w.insert { id := id2, tag := "vip", score := 30, raw := ⟨#[0x41, 0x42]⟩, note := none }
    let _ ← w.insert { id := id3, tag := "vip\\", score := 50, raw := .empty, note := some "n3" }
    return (id1, id2, id3)
  let seeded ← Typed.runDbM pool (some src) (some counts) "seed" {} 10000 seedTxn
  let .ok (id1, id2, id3) := seeded
    | do pool.close; return [("postgres dbm: freshId + insert + bytea committed", false)]
  let idsDistinct := id1 != id2 && id2 != id3 && id1 != id3 && 0 < id1 && 0 < id2 && 0 < id3
  let minId := min id1 (min id2 id3)
  let afterMin := ([id1, id2, id3].filter (· != minId)).mergeSort (· ≤ ·)
  let top2Ids := ([id1, id2, id3].mergeSort (· ≤ ·)).take 2
  -- 2. DbM.both 1-RTT extended-query pipelining (check frontier batches 2 ops) + NULLS FIRST/LAST + LIKE trailing \.
  let pairQ : QueryM WidgetDb (Option Widget × Option Widget) :=
    DbM.both (w.get id1) (w.get id2)
  let frontierBatched :=
    match Lanes.Postgres.DbFrontier.collect { now_ms := 0, seed := 0 } pairQ with
    | .batch ops _ => ops.length == 2
    | _ => false
  let readQ : QueryM WidgetDb
      (Option Widget × List Widget × List Widget × Nat × Bool × Int64 × Option Int64 × Option Int64
        × Option (Int64 × Nat) × List Widget × List Widget × List Widget × List Widget × List Widget) := do
    let (g1, many) ← DbM.both (w.get id1) (w.getMany [id1, id3])
    let (emptyMany, cnt) ← DbM.both (w.getMany []) (w.countWhere (widgets.col.tag.like "vip%"))
    let (ex, tot) ← DbM.both (w.existsWhere (widgets.col.score.ge 50))
      (w.sumWhere (widgets.col.tag.like "vip%") widgets.col.score)
    let (mn, mx) ← DbM.both (w.minWhere WhereClause.true_ widgets.col.score)
      (w.maxWhere WhereClause.true_ widgets.col.score)
    let (av, pg) ← DbM.both (w.avgWhere (widgets.col.tag.like "vip%") widgets.col.score)
      (w.scanKeyset WhereClause.true_ widgets.col.id.asc (some (KeysetCursor.of1 widgets.col.id minId)) 2)
    let (nullAsc, nullDesc) ← DbM.both
      (w.scanWhere WhereClause.true_ widgets.col.note.asc 10)
      (w.scanWhere WhereClause.true_ widgets.col.note.desc 10)
    let (likeSlash, ilikeSlash) ← DbM.both
      (w.scanWhere (widgets.col.tag.like "vip\\") widgets.col.id.asc 10)
      (w.scanWhere (widgets.col.tag.ilike "VIP\\") widgets.col.id.asc 10)
    return (g1, many, emptyMany, cnt, ex, tot, mn, mx, av, pg, nullAsc, nullDesc, likeSlash, ilikeSlash)
  let readRes ← Typed.runDbM pool (some src) (some counts) "read" {} 10000 readQ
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
  -- 3. = ANY on text + duplicate-col SetClause + RETURNING + write-then-liftQuery(both) + FOR UPDATE SKIP LOCKED.
  let writeTxn : TxnM WidgetDb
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
    let locked ← w.forUpdateSkipLocked (widgets.col.score.ge 15) widgets.col.id.asc 2
    let del ← w.deleteReturning id3
    let delCnt ← w.deleteWhereCount (widgets.col.score.le 15)
    return (anyText, rep, pat, seenAfterWrite, upd, locked, del, delCnt)
  let writeRes ← Typed.runDbM pool (some src) (some counts) "write" {} 10000 writeTxn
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
  let uniqTxn : TxnM WidgetDb (Bool × Bool × Bool × Bool × Bool × List WidgetCode × Nat) := do
    let ok1 ← wc.insert { id := 1, code := "C1", grp := "g" }
    let ok2 ← wc.insert { id := 2, code := "C2", grp := "g" }
    let insClash ← wc.insert { id := 3, code := "C1", grp := "g" }
    let upClash ← wc.upsert { id := 2, code := "C1", grp := "g" }
    let repClash ← wc.replace { id := 2, code := "C1", grp := "g" }
    let patClash ← wc.patch 2 (widget_codes.col.code.setCol "C1")
    let uwClash ← wc.updateWhere (widget_codes.col.grp.eq "g") (widget_codes.col.code.setCol "DUP")
    let uwCntClash ← wc.updateWhereCount (widget_codes.col.grp.eq "g") (widget_codes.col.code.setCol "DUP")
    return (ok1 && ok2, insClash, upClash, repClash, patClash, uwClash, uwCntClash)
  let uniqRes ← Typed.runDbM pool (some src) (some counts) "uniq" {} 10000 uniqTxn
  let uniqTally := (← counts.read).get "uniq"
  let uniqOk := (match uniqRes with
      | .ok (true, false, false, false, false, [], 0) => true
      | _ => false)
    && uniqTally.attempts == 1 && uniqTally.conflicts == 0
  -- 5. Typed abort E rolls back earlier write cleanly on PostgreSQL 16
  let abortTxn : TxnME WidgetDb WidgetErr Unit := do
    discard <| w.patch id2 (widgets.col.score.setCol 99999)
    DbM.abort (.rejected 42)
  let abortRes ← Typed.runDbM pool (some src) (some counts) "abortE" {} 10000 abortTxn
  let afterAbort ← Typed.runDbM pool (some src) none "afterAbort" {} 10000
    (w.get id2 : QueryM WidgetDb (Option Widget))
  let abortOk := abortRes == .aborted (.rejected 42)
    && (match afterAbort with | .ok (some row) => row.score == 35 | _ => false)
  -- 6. Standalone RawQuery: read works AND write inside RawQuery is refused by READ ONLY (25006).
  let rawOkQ : RawQuery WidgetDb String (String × String) :=
    { tables := [widgets.table.name]
      sql := "SELECT tag, SUM(score)::text FROM widgets WHERE score >= $1 GROUP BY tag ORDER BY tag"
      params := [.int 1]
      decode := fun rows =>
        match rows with
        | [[.text tag, .text sumStr]] => .ok (tag, sumStr)
        | _ => .error s!"unexpected rawSql rows: {repr rows}"
      spec := fun _ => .ok ("gold", "35") }
  let rawRes ← Typed.runRawQuery pool (some counts) "raw" {} 10000 rawOkQ
  let rawWriteQ : RawQuery WidgetDb String Nat :=
    { tables := [widgets.table.name]
      sql := "DELETE FROM widgets"
      params := []
      decode := fun _ => .ok 0
      spec := fun _ => .ok 0 }
  let rawWriteRes ← Typed.runRawQuery pool (some counts) "rawWrite" {} 10000 rawWriteQ
  let rawOk := rawRes == .ok ("gold", "35")
    && (match rawWriteRes with | .failed why => why.contains "25006" | _ => false)
  -- 7. freshId refill with Pool.Config.max = 1 and block = 2 does NOT deadlock + source = none fails closed!
  let pool1 ← Pool.new cfg { max := 1, waiting_max := 4 }
  let seqSmall : Sql.Sequence := { name := "lanes_widget_small_ids", block := 2 }
  discard <| pool1.withSession 10000 fun s => do
    discard <| s.exec (.statement { sql := "DROP SEQUENCE IF EXISTS lanes_widget_small_ids" })
    discard <| s.exec (.statement seqSmall.create)
    return ()
  let srcSmall ← Typed.Source.new seqSmall
  let fiveIdsTxn : TxnM WidgetDb (List Int64) := do
    let a ← DbM.freshId
    discard <| w.insert { id := a, tag := "s1", score := 1, raw := .empty }
    let b ← DbM.freshId
    let c ← DbM.freshId
    let d ← DbM.freshId
    let e ← DbM.freshId
    discard <| w.insert { id := e, tag := "s5", score := 5, raw := .empty }
    return [a, b, c, d, e]
  let fiveRes ← Typed.runDbM pool1 (some srcSmall) none "refill1" {} 10000 fiveIdsTxn
  let noSrcRes ← Typed.runDbM pool1 none none "noSrc" {} 10000 (DbM.freshId : TxnM WidgetDb Int64)
  pool1.close
  let freshRefillOk :=
    (match fiveRes with | .ok xs => xs.length == 5 && xs.eraseDups.length == 5 && xs.all (0 < ·) | _ => false)
    && (match noSrcRes with | .failed why => why.contains "Postgres.Typed.Source" | _ => false)
  -- 8. Live PostgreSQL 16 pg_constraint FK verification in Typed.checkTables
  let fkParent : Table := { name := "pg_fk_p", key := 1, columns := [{ name := "id", ty := .int }] }
  let fkChild : Table :=
    { name := "pg_fk_c", key := 1,
      columns := [{ name := "id", ty := .int }, { name := "pid", ty := .int }],
      foreignKeys := [{ columns := [1], refTable := "pg_fk_p", refColumns := ["id"], onDelete := .restrict }] }
  let fkOk ← pool.withSession 10000 fun s => do
    discard <| s.exec (.statement { sql := "DROP TABLE IF EXISTS pg_fk_c; DROP TABLE IF EXISTS pg_fk_p" })
    for sql in Ddl.postgresTableStmts fkParent ++ Ddl.postgresTableStmts fkChild do
      discard <| s.exec (.statement { sql })
    let goodDiff ← Typed.checkTables s [fkParent, fkChild]
    -- Replace RESTRICT FK with ON DELETE CASCADE and verify checkTables rejects it
    discard <| s.exec (.statement { sql := "DROP TABLE pg_fk_c" })
    discard <| s.exec (.statement {
      sql := "CREATE TABLE \"pg_fk_c\" (\"id\" bigint NOT NULL, \"pid\" bigint NOT NULL, PRIMARY KEY (\"id\"), FOREIGN KEY (\"pid\") REFERENCES \"pg_fk_p\" (\"id\") ON DELETE CASCADE)" })
    let cascDiff ← Typed.checkTables s [fkParent, fkChild]
    discard <| s.exec (.statement { sql := "DROP TABLE IF EXISTS pg_fk_c; DROP TABLE IF EXISTS pg_fk_p" })
    return goodDiff.isEmpty && cascDiff.any (·.contains "foreign key mutating action")
  -- 9. Strict process-wide Budget (`Pool.Config.max = 2`) under 4 concurrent queries.
  let maxSeen ← IO.mkRef 0
  let slowQ : RawQuery WidgetDb String Int64 :=
    { tables := []
      sql := "SELECT (pg_sleep(0.05) IS NOT NULL)::int"
      params := []
      decode := fun _ => .ok 1
      spec := fun _ => .ok 1 }
  let tasks ← (List.range 4).mapM fun _ => (do
    let r ← Typed.runRawQuery pool none "conc" {} 10000 slowQ
    let cur ← pool.openConnections
    maxSeen.modify (max · cur)
    return r).asTask
  let concRes ← tasks.mapM fun t => Std.Async.await t
  let openedEnd ← pool.openConnections
  let peak := max (← maxSeen.get) openedEnd
  let budgetOk := concRes.all (· == .ok 1) && peak ≤ 2
  pool.close
  return [
    ("postgres dbm: 1-RTT both pipelining, NULLS FIRST/LAST, LIKE ESCAPE '', = ANY, keyset, aggregates, freshId, bytea_output=hex",
      readOk),
    ("postgres dbm: RETURNING, duplicate-col SetClause dedup, write-then-liftQuery(both), FOR UPDATE SKIP LOCKED",
      writeOk),
    ("postgres dbm: unique secondary index conflicts on insert/upsert/replace/patch/updateWhere return cleanly in 1 attempt",
      uniqOk),
    ("postgres dbm: typed abort E rolls back earlier writes and returns Outcome.aborted",
      abortOk),
    ("postgres dbm: standalone RawQuery runs parameterized SQL read-only and PostgreSQL refuses writes (25006)",
      rawOk),
    ("postgres dbm: freshId refills across block boundaries with Pool.Config.max=1 without deadlock and fails closed when source=none",
      freshRefillOk),
    ("postgres dbm: Typed.checkTables verifies pg_constraint FKs and rejects ON DELETE CASCADE",
      fkOk matches .ok true),
    ("postgres dbm: unified Pool Budget strictly caps concurrent connections at Pool.Config.max",
      budgetOk) ]

def live : IO (List (String × Bool)) := do
  let unsent ← unsent.block
  let some (host, port) ← LanesTests.PostgresLive.server
    | return unsent ++ (← Lanes.Testing.skip "postgres store" .postgres)
  let cfg := LanesTests.PostgresLive.config host port "lanes_trust" none
  let errors ← (reset cfg).block
  unless errors.isEmpty do return [(s!"postgres store: the table is created: {errors}", false)]
  let pool ← Pool.new cfg
  let some (followed, otherCommitted) ← (againstCommitting cfg pool).block
    | return unsent ++ (← Lanes.Testing.skip "postgres store" .postgresPrepared)
  let counts ← Lanes.Db.Counts.new
  let retried ← (together cfg pool "add" (some counts)).block
  let once ← (together cfg pool "once" (some counts) { attempts_max := 1 }).block
  let a1 ← (Typed.runDbM pool none (some counts) "asked" {} 10000 (do return s!"{← addTxn}")).block
  let a2 ← (Typed.runDbM pool none (some counts) "count" {} 10000 countQuery).block
  let a3 ← (Typed.runDbM pool none (some counts) "asked" {} 10000 modeQuery).block
  let a4 ← (Typed.runDbM pool none (some counts) "asked" {} 10000 modeTxn).block
  let refused ← (writeInQuery cfg).block
  let (refusedFirst, addedAfter) ← (refusedFirst pool).block
  let inTurn ← (inTurn cfg).block
  let (large, largeCounted) ←
    (kept { cfg with conn := { cfg.conn with message_max := 2048 } } cfg.conn.replyBytes_max [1500, 16, 16]).block
  let (overRow, overRowCounted) ← (kept cfg cfg.conn.replyBytes_max [600000, 17]).block
  let (long, longCounted) ← (kept cfg 8 [32, 32]).block
  let uniqueLocks ← (uniqueLocks cfg).block
  let dbmResults ← (dbmLive cfg).block
  let counted ← counts.read
  let page := Metrics.render (← counts.metrics)
  pool.close.block
  return unsent ++ [
    ("postgres store: a first statement the server refuses, sent with BEGIN, fails the call with its SQLSTATE, and the next call commits",
      refusedFirst == .failed (Outcome.failureMessage (.error "42P01")) && addedAfter == .ok 13),
    ("postgres store: a call that conflicts with a transaction that is committing waits, \
      and commits after it, reading what it wrote", otherCommitted && followed == .ok 8),
    ("postgres store: of two calls that conflict on a row, one is rolled back once and both commit",
      retried.contains (.ok 9) && retried.contains (.ok 10)),
    ("postgres store: the counts show both calls, their three attempts, the conflict and both commits",
      counted.get "add" == { calls := 2, attempts := 3, conflicts := 1, committed := 2 }),
    ("postgres store: with one attempt each, one commits and the other fails at the bound",
      once.contains (.ok 11) && once.contains (.failed (Outcome.failureMessage .conflict))),
    ("postgres store: the counts show its conflict and both outcomes, under its own kind",
      counted.get "once" == { calls := 2, attempts := 2, conflicts := 1, committed := 1, conflicted := 1 }),
    ("postgres store: a query reads what a transaction wrote",
      [a1, a2] == [.ok "12", .ok "12"]),
    ("postgres store: a query's call runs in a read-only transaction, and a transaction's does not",
      [a3, a4] == [.ok "on", .ok "off"]),
    ("postgres store: a query's call and its attempt are counted under its kind",
      counted.get "count" == { calls := 1, attempts := 1, committed := 1 }),
    ("postgres store: the server refuses a write in a transaction begun as a query's",
      refused == some "25006"),
    ("postgres store: calls one after another take ids of two blocks in turn, a block fetched when one is used up",
      inTurn == [[1, 5], [2, 6], [3, 7], [4, 8], [9, 13], [10, 14], [11, 15], [12, 16]].map .ok),
    ("postgres store: a statement past message_max fails its call with 54000 after one attempt, and the next call on the connection commits",
      large == [.failed (Outcome.failureMessage (.error "54000")), .ok true, .ok false]
        && largeCounted == { calls := 3, attempts := 3, committed := 2, errors := 1 }),
    ("postgres store: a row past Table.rowBytes_max aborts before sending, and the next call commits",
      (overRow matches [.failed _, .ok true])
        && overRowCounted == { calls := 2, attempts := 2, committed := 1, errors := 1 }),
    ("postgres store: a reply past replyBytes_max fails its call with 54000 after one attempt, and the connection answers the next",
      long == [.failed (Outcome.failureMessage (.error "54000")), .failed (Outcome.failureMessage (.error "54000"))]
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
