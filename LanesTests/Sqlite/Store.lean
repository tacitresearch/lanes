/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lanes.Services.Sqlite
import Lanes.Lib.Crypto.Digest
import LanesTests.MemoryStore
import LanesTests.Oracle.Service.Db
import LanesTests.Live
import LanesTests.LiveStore
import LanesTests.LiveServe

/-!
SQLite as `main` chooses it (`Lanes/Services/Sqlite/IO/Database.lean`): the tables it makes,
migrates and refuses, its lifetime, its ids over two databases on one file and over two lives of
a file, what a writer holding the file's lock does to its calls, its calls served over HTTP on
loops, in this process and in an application's (`LanesTests/SqliteChildMain.lean`), and how an attempt
off a core ended (`Offloaded.classify`).
-/

namespace LanesTests.Sqlite.Store

open Lanes Lanes.Db Lanes.Db.Sql Lanes.Http
open LanesTests.MemoryStore (StoreSchema counts addTxn readQuery failTxn router get at0)
open LanesTests.Oracle.Service.Typed (MarksDb marks markTxn)

local instance {S E : Type} [Db.DbState S] : Lanes.CmdKind (Db.TxnM S E) where
  cmdKind _ := "txn"

def tempFile (name : String) : IO String := do
  return ((← IO.FS.createTempDir) / name).toString

def prepare (store : Sqlite.Database) (s : Schema) : IO (List String) :=
  (store.prepareSchema s).block

def refused (problems : List String) : Bool := !problems.isEmpty

/-- The SQL that makes `t`, as a migration. -/
def migration (t : Table) : String := String.intercalate ";\n" (Sqlite.Sql.create t) ++ ";\n"

def tables : IO (List (String × Bool)) := do
  let memory ← Sqlite.Database.open ":memory:"
  let memProbs ← prepare memory StoreSchema.schema
  unless memProbs.isEmpty do
    return [("sqlite store: a schema starts on a database in memory, which makes its tables", false)]
  let added ← ((memory.store _ _).txn "add" (← Moment.read) addTxn).block
  let read ← ((memory.store _ _).query "read" (← Moment.read) readQuery).block
  let aborted ← ((memory.store _ _).txn "fail" (← Moment.read) failTxn).block
  let at12345 : Moment := { now_ms := 12345 }
  let nowRead ← ((memory.store _ _).query "now" at12345 (DbM.nowMs : QueryM StoreSchema String Int64)).block
  let nowTxn ← ((memory.store _ _).txn "now" at12345 (DbM.nowMs : TxnM StoreSchema String Int64)).block
  let path ← tempFile "tables.db"
  let bare ← Sqlite.Database.open path
  let missing ← prepare bare StoreSchema.schema
  let countsTbl := counts.table
  let migrated ← Sqlite.Database.open path [("0001_counts.sql", migration countsTbl)]
  let first ← prepare migrated StoreSchema.schema
  let again ← prepare migrated StoreSchema.schema
  let ranOnce ← match ← (migrated.onConnection fun s => s.ask (.statement { sql := "SELECT count(*) FROM lanes_migrations" })).block with
    | some (.rows rows) => pure (rows == #[#[.int 1]])
    | _ => pure false
  let wider := { countsTbl with columns := countsTbl.columns ++ [{ name := "extra", ty := .int }] }
  let refusedWider ← prepare migrated [wider]
  let refusedKey ← prepare migrated [{ countsTbl with key := 2 }]
  let refusedType ← prepare migrated [{ countsTbl with columns := countsTbl.columns.map ({ · with ty := .text }) }]
  let brokenPath ← tempFile "broken.db"
  let broken ← Sqlite.Database.open brokenPath [("0001_bad.sql", "CREATE TABLE x (;\n")]
  let badMigration ← prepare broken StoreSchema.schema
  let other ← Sqlite.Session.open brokenPath 0
  let lockFree ← other.ask (.begin false)
  discard <| other.ask .rollback
  -- Used after the check, so that its connection is not closed, which would roll back alone.
  let brokenAgain ← prepare broken StoreSchema.schema
  let refusedNull ← prepare migrated [{ countsTbl with columns := countsTbl.columns.map ({ · with nullable := true }) }]
  let nocase ← Sqlite.Database.open (← tempFile "nocase.db")
    [("0001_counts.sql", (migration countsTbl).replace "COLLATE BINARY" "COLLATE NOCASE")]
  let refusedCollation ← prepare nocase StoreSchema.schema
  let noStrict ← Sqlite.Database.open (← tempFile "nostrict.db")
    [("0001_counts.sql", (migration countsTbl).replace "STRICT, WITHOUT ROWID" "WITHOUT ROWID")]
  let refusedStrict ← prepare noStrict StoreSchema.schema
  let noWr ← Sqlite.Database.open (← tempFile "nowr.db")
    [("0001_counts.sql", (migration countsTbl).replace "STRICT, WITHOUT ROWID" "STRICT")]
  let refusedWr ← prepare noWr StoreSchema.schema
  let tagged : Table :=
    { name := "tagged", key := 1,
      columns := [{ name := "id", ty := .int }, { name := "tag", ty := .text }, { name := "ok", ty := .bool }],
      indexes := [{ name := "by_tag", columns := [1], unique := true }] }
  let partialDb ← Sqlite.Database.open (← tempFile "partial.db")
    [("0001_tagged.sql",
      (Sqlite.Sql.create tagged).headD "" ++ ";\n"
        ++ "CREATE UNIQUE INDEX \"tagged_by_tag\" ON \"tagged\" (\"tag\") WHERE \"id\" > 0;\n")]
  let refusedPartial ← prepare partialDb [tagged]
  let noBoolCheckDb ← Sqlite.Database.open (← tempFile "nobool.db")
    [("0001_tagged.sql",
      (migration tagged).replace " CHECK (\"ok\" IN (0, 1))" "")]
  let refusedBoolCheck ← prepare noBoolCheckDb [tagged]
  let unindexedNocase : Table :=
    { name := "notes_nc", key := 1,
      columns := [{ name := "id", ty := .int }, { name := "note", ty := .text }] }
  let unindexedDb ← Sqlite.Database.open (← tempFile "unindexed_nc.db")
    [("0001_notes.sql", (migration unindexedNocase).replace "COLLATE BINARY" "COLLATE NOCASE")]
  let refusedUnindexedNocase ← prepare unindexedDb [unindexedNocase]
  let pragmas ← (migrated.onConnection fun s => do
    let mode ← s.ask (.statement { sql := "PRAGMA journal_mode" })
    let sync ← s.ask (.statement { sql := "PRAGMA synchronous" })
    return (mode, sync)).block
  let emptyPath ← try discard <| Sqlite.Database.open ""; pure false catch _ => pure true
  for p in missing ++ refusedWider ++ refusedKey ++ refusedType do
    IO.println s!"  {p}"
  return [
    ("sqlite store: a DbM txn commits, a query reads it, and an aborted txn returns Outcome.aborted",
      added == .ok 1 && read == .ok 1 && aborted == .aborted "no"),
    ("sqlite store: a query and a transaction run at the moment their caller gives",
      nowRead == .ok 12345 && nowTxn == .ok 12345),
    ("sqlite store: :memory: is in-memory and a file path is durable",
      Sqlite.Database.memory memory.path && !Sqlite.Database.memory bare.path),
    ("sqlite store: a file without the schema's table, and no migration that makes it, is refused",
      missing == ["table missing: counts"]),
    ("sqlite store: a migration makes the table, and runs once however many times prepareSchema runs",
      first.isEmpty && again.isEmpty && ranOnce),
    ("sqlite store: a table held with another column, another key or another type is refused, as on PostgreSQL",
      refused refusedWider && refused refusedKey && refused refusedType),
    ("sqlite store: a migration that fails is refused, and its transaction is rolled back, the lock let go",
      refused badMigration && refused brokenAgain && (match lockFree with | .rows _ => true | .error .. => false)),
    ("sqlite store: a table held with a column of another nullability is refused", refused refusedNull),
    ("sqlite store: a key compared by another collation than BINARY is refused",
      refusedCollation == ["column counts.name is compared by the collation NOCASE, not BINARY"]),
    ("sqlite store: tables without STRICT, without WITHOUT ROWID, with partial unique index, without bool CHECK, or with non-indexed NOCASE TEXT are refused",
      refusedStrict == ["table counts is not STRICT"]
        && refusedWr == ["table counts is not WITHOUT ROWID"]
        && refusedPartial == ["unique index missing: tagged.by_tag (tag)"]
        && refusedBoolCheck == ["boolean column tagged.ok lacks CHECK (ok IN (0, 1))"]
        && refusedUnindexedNocase == ["column notes_nc.note is compared by the collation NOCASE, not BINARY"]),
    ("sqlite store: a file is in write-ahead logging, every commit on the disk before it is answered",
      match pragmas with
      | some (.rows mode, .rows sync) => mode == #[#[.text "wal"]] && sync == #[#[.int 2]]
      | _ => false),
    ("sqlite store: an empty path is refused", emptyPath) ]

/-- Calls at once of each of `stores`: the ids of the calls that committed with every id free. -/
def given (stores : List Sqlite.Database) (each : Nat) : IO (List Int64 × Nat) := do
  for db in stores do
    match ← prepare db MarksDb.schema with
    | [] => pure ()
    | e => throw (IO.userError s!"sqlite store ids: {e}")
  let tasks ← (stores.flatMap fun db => List.replicate each db).mapM fun db =>
    IO.asTask do ((db.store _ _).txn "ids" (← Moment.read) markTxn).block
  let results ← tasks.mapM fun t => IO.ofExcept t.get
  return (results.flatMap fun | .ok (ids, true) => ids | _ => [],
    results.countP fun | .ok (_, true) => true | _ => false)

def ids : IO (List (String × Bool)) := do
  let path ← tempFile "ids.db"
  let m := [("0001_marks.sql", migration marks)]
  let cfg : Sqlite.Config := { block := 8, attempts_max := 20 }
  let a ← Sqlite.Database.open path m (cfg := cfg)
  let b ← Sqlite.Database.open path m (cfg := cfg)
  let (once, committed) ← given [a, b] 24
  -- A life of the file after them, as a process started again is.
  let c ← Sqlite.Database.open path m (cfg := cfg)
  let (later, committedLater) ← given [c] 8
  let all := once ++ later
  let memory ← Sqlite.Database.open ":memory:" (begin := some at0)
  unless (← prepare memory MarksDb.schema).isEmpty do return [("sqlite store ids: starts in memory", false)]
  let firstInMemory ← ((memory.store _ _).txn "ids" (← Moment.read) markTxn).block
  let late ← Sqlite.Database.open ":memory:" (begin := some ⟨Memory.begin_max - 1, by decide⟩)
  unless (← prepare late MarksDb.schema).isEmpty do return [("sqlite store ids: starts in memory", false)]
  let lateIds ← ((late.store _ _).txn "ids" (← Moment.read) markTxn).block
  let one ← Sqlite.Database.open (← tempFile "one.db") m (cfg := cfg)
  unless (← prepare one MarksDb.schema).isEmpty do return [("sqlite store ids: starts on a file", false)]
  let sequential ← (List.range 5).mapM fun _ => do ((one.store _ _).txn "ids" (← Moment.read) markTxn).block
  return [
    ("sqlite store ids: 48 calls of two databases on one file commit, each under two ids that were free",
      committed == 48 && once.length == 96),
    ("sqlite store ids: 8 calls of a later life of the file commit under ids no earlier call was given",
      committedLater == 8 && all.length == 112 && all.eraseDups.length == all.length && all.all (0 < ·)),
    ("sqlite store ids: a database in memory begins its ids where it is given",
      firstInMemory == .ok ([1, 2], true)),
    ("sqlite store ids: one that begins as late as it may begins there, with ids exact as JSON numbers",
      match lateIds with
      | .ok (l, true) => l.head? == some (Int64.ofNat (1 + (Memory.begin_max - 1) * Memory.block))
          && l.all fun id => 0 < id && id < 9007199254740992
      | _ => false),
    ("sqlite store ids: calls one after another take the rest of a block, then a new one",
      sequential == [[1, 2], [3, 4], [5, 6], [7, 8], [9, 10]].map fun ids => .ok (ids, true)) ]

def locked : IO (List (String × Bool)) := do
  let path ← tempFile "locked.db"
  let db ← Sqlite.Database.open path [("0001_counts.sql", migration counts.table)]
    (cfg := { busy_ms := 0, attempts_max := 2, backoff_ms := 1, backoff_max_ms := 1 })
  unless (← prepare db StoreSchema.schema).isEmpty do return [("sqlite store: starts on a file", false)]
  let holder ← Sqlite.Session.open path 0
  discard <| holder.ask (.begin false)
  let busy ← ((db.store _ _).txn "add" (← Moment.read) addTxn).block
  let read ← ((db.store _ _).query "read" (← Moment.read) readQuery).block
  discard <| holder.ask .rollback
  let after ← ((db.store _ _).txn "add" (← Moment.read) addTxn).block
  -- What was committed is read by the next life of the file.
  let next ← Sqlite.Database.open path [("0001_counts.sql", migration counts.table)]
  unless (← prepare next StoreSchema.schema).isEmpty do return [("sqlite store: starts again on the file", false)]
  let kept ← ((next.store _ _).query "read" (← Moment.read) readQuery).block
  return [
    ("sqlite store: a call while another writer holds the lock fails as a conflict, after its attempts",
      busy == .failed .conflict),
    ("sqlite store: a query is not blocked by that writer", read == .ok 0),
    ("sqlite store: once the lock is let go the call commits", after == .ok 1),
    ("sqlite store: what a life of a file committed, the next reads", kept == .ok 1) ]

def bounds : IO (List (String × Bool)) := do
  let db ← Sqlite.Database.open (← tempFile "bounds.db") (cfg := { connections := 1, waiting_max := 1, statements_max := 1 })
  let holding ← IO.Promise.new (α := Unit)
  let release ← IO.Promise.new (α := Unit)
  let holder ← IO.asTask (prio := .dedicated) (db.onConnection fun _ => do
    holding.resolve ()
    discard <| IO.wait release.result?
    return 0).block
  discard <| IO.wait holding.result?
  let start (i : Nat) := IO.asTask (prio := .dedicated) (db.onConnection fun _ => pure i).block
  let waiters := [← start 1, ← start 2]
  -- The admitted waiter cannot end before the holder lets go, so the first to end is the one refused.
  -- A deadline, so that two waiters both admitted fail the test, not hang it.
  let stopDeadline ← IO.Promise.new
  let deadline ← IO.asTask (prio := .dedicated) (Lanes.block do
    Std.Async.Async.race (do Std.Async.sleep 10000; return some 0)
      (do discard <| Std.Async.await stopDeadline.result?; return some 0))
  let first ← IO.waitAny (waiters ++ [deadline]) (by simp [waiters])
  stopDeadline.resolve ()
  discard <| IO.wait deadline
  release.resolve ()
  let held ← IO.wait holder
  let ended ← waiters.mapM fun t => (IO.wait t : IO _)
  let texts := ["SELECT 1", "SELECT 2", "SELECT 3"]
  let answered ← (texts ++ texts).mapM fun sql => do
    match ← (db.onConnection fun s => s.ask (.statement { sql })).block with
    | some (.rows rows) => pure (some rows)
    | _ => pure none
  -- A job that throws with `query_only` left on: its connection is not the next job's.
  let poisoned (db : Sqlite.Database) : IO (Bool × Bool) := do
    let thrown ← (db.onConnection (α := Unit) fun s => do
      discard <| s.ask (.statement { sql := "PRAGMA query_only = ON", prepare := false })
      throw (IO.userError "the job failed")).block
    let after ← (db.onConnection fun s =>
      s.ask (.statement { sql := "PRAGMA query_only", prepare := false })).block
    return (thrown.isNone, after matches some (.rows #[#[.int 0]]))
  let poisonedFile ← poisoned db
  let poisonedMemory ← poisoned (← Sqlite.Database.open ":memory:")
  return [
    ("sqlite store: a connection whose job threw with query_only left on is not written through \
      after: a file's is replaced, a database in memory's is set back",
      poisonedFile == (true, true) && poisonedMemory == (true, true)),
    ("sqlite store: with waiting_max attempts waiting, the next is answered at once, unavailable",
      first matches .ok none),
    ("sqlite store: the attempt at waiting_max runs once the connection is free, as does the one that held it",
      held matches .ok (some 0) && ((ended.filter (· matches .ok (some _))).length == 1)),
    ("sqlite store: on a session that keeps one statement prepared, statements answer as before",
      answered == ([1, 2, 3, 1, 2, 3].map fun n => some #[#[.int n]])),
    ("sqlite store: a session keeps statements prepared up to statements_max",
      let two := Sqlite.kept 2 (Sqlite.kept 2 {} "a" 1) "b" 2
      two.size == 2 && two["a"]? == some 1 && two["b"]? == some 2),
    ("sqlite store: past statements_max, a session lets every statement go and keeps only the new one",
      (Sqlite.kept 2 (Sqlite.kept 2 (Sqlite.kept 2 {} "a" 1) "b" 2) "c" 3).toList == [("c", 3)]) ]

/-- `n` requests for `path` at once, each on a connection of its own. -/
def atOnce (port : UInt16) (path : String) (n : Nat) : IO (List (Nat × String)) := do
  let tasks ← (List.range n).mapM fun _ => IO.asTask (prio := .dedicated) (get port path)
  tasks.mapM fun t => IO.ofExcept t.get

/-- The answers of `adds` adds at once after `before`: each `200` with a count of its own, from
`before + 1` to `before + adds`. -/
def countedOnce (answers : List (Nat × String)) (before adds : Nat) : Bool :=
  answers.all (·.1 == 200)
    && (answers.filterMap (·.2.toNat?)).mergeSort (· ≤ ·) == (List.range adds).map (· + before + 1)

def served : IO (List (String × Bool)) := do
  let countsRef ← Counts.new
  let store ← Sqlite.Database.open ":memory:" (counts := some countsRef)
  unless (← prepare store StoreSchema.schema).isEmpty do
    return [("sqlite store: the schema starts", false)]
  let running ← Http.serve (Site.serve router (store.store StoreSchema String) id) { port := 0, cores := 2, offloadThreads := 2 }
  try
    let port := running.port
    let added ← get port "add"
    let read ← get port "read"
    let adds ← atOnce port "add" 32
    let readAll ← get port "read"
    let snap ← countsRef.read
    let tally := snap.get "txn"
    let readTally := snap.get "read"
    running.stop.block
    return [
      ("sqlite store: served on loops, a core each, a call each request",
        running.cores == 2 && added == (200, "1") && read == (200, "1")),
      ("sqlite store: 32 adds at once on loops, on its one connection in memory, each commit once",
        countedOnce adds 1 32 && readAll == (200, "33")),
      ("sqlite store: its calls on loops are counted, by every core and endpoint",
        tally.calls == 33 && tally.committed == 33
          && readTally.calls == 2 && readTally.committed == 2) ]
  catch e =>
    running.stop.block
    throw e

/-- The schema on a file, its counts, served on loops via `Site.serve` as `cfg` and `config` say. -/
def onLoops (name : String) (cfg : Sqlite.Config) (config : ServerConfig) :
    IO (Option (String × Counts × Running)) := do
  let path ← tempFile name
  let countsRef ← Counts.new
  let store ← Sqlite.Database.open path [("0001_counts.sql", migration counts.table)]
    (counts := some countsRef) (cfg := cfg)
  match ← prepare store StoreSchema.schema with
  | [] =>
      return some (path, countsRef, ← Http.serve (Site.serve router (store.store StoreSchema String) id) config)
  | _ => return none

/-- On loops, a call that meets another writer's lock is tried again once its backoff has
passed, and commits once the lock is let go. -/
def retriedOnLoops : IO (List (String × Bool)) := do
  let some (path, countsRef, running) ← onLoops "retried.db"
      { busy_ms := 0, attempts_max := 50, backoff_ms := 20, backoff_max_ms := 40 }
      { port := 0, cores := 2 }
    | return [("sqlite on loops, retried: it is served", false)]
  let holder ← Sqlite.Session.open path 0
  try
    let port := running.port
    discard <| holder.ask (.begin false)
    let added ← IO.asTask (prio := .dedicated) (get port "add")
    let met ← (LanesTests.Live.waitFor 30000 do return ((← countsRef.read).get "txn").conflicts ≥ 1).block
    discard <| holder.ask .rollback
    let added ← IO.ofExcept added.get
    let read ← get port "read"
    let tally := (← countsRef.read).get "txn"
    running.stop.block
    return [
      ("sqlite on loops: a call that meets another writer's lock is tried again after its backoff, and commits once it is let go",
        met && added == (200, "1") && read == (200, "1") && 1 < tally.attempts && tally.conflicts + 1 == tally.attempts
          && tally.committed == 1) ]
  catch e =>
    try discard <| holder.ask .rollback catch _ => pure ()
    running.stop.block
    throw e

/-- On loops, an attempt still waiting for another writer's lock when its request's deadline
passes is answered `504`, and once the lock is let go it commits, once. -/
def expiredOnLoops : IO (List (String × Bool)) := do
  let some (path, _, running) ← onLoops "expired.db" { busy_ms := 5000 }
      { port := 0, cores := 2, gate := { requestTimeout_ms := 300 } }
    | return [("sqlite on loops, expired: it is served", false)]
  let holder ← Sqlite.Session.open path 0
  try
    let port := running.port
    discard <| holder.ask (.begin false)
    let added ← get port "add"
    IO.sleep 300
    discard <| holder.ask .rollback
    let ended ← (LanesTests.Live.waitFor 30000 do return (← running.offloading) == 0).block
    let read ← get port "read"
    running.stop.block
    return [
      ("sqlite on loops: an attempt past its request's deadline is answered 504 and commits once",
        ended && added.1 == 504 && read == (200, "1")) ]
  catch e =>
    try discard <| holder.ask .rollback catch _ => pure ()
    running.stop.block
    throw e

/-- A program on a file served by `lanesSqliteChild`, as an application serves it: answers
64 concurrent adds cleanly and stops when standard input ends. -/
def child : IO (List (String × Bool)) := LanesTests.Live.safely "sqlite child" do
  let path ← tempFile "child.db"
  let child ← IO.Process.spawn {
    cmd := ((← IO.appPath).parent.getD "." / "lanesSqliteChild").toString
    args := #[path], stdin := .piped, stdout := .piped, stderr := .piped }
  let some port := ((← LanesTests.Live.lineWithin child.stdout 60000).dropPrefix? "listening ").bind
      (·.toString.toNat?) |
    child.kill
    return [("sqlite child: says the port it listens on", false)]
  let adds ← atOnce port.toUInt16 "add" 64
  let read ← get port.toUInt16 "read"
  -- Its standard input is closed as the handle is let go of.
  let (_, child) ← child.takeStdin
  let code ← LanesTests.Live.exitWithin child 30000
  return [
    ("sqlite child: 64 adds at once on a file, through two offload threads and its pool, each commit once",
      countedOnce adds 0 64 && read == (200, "64")),
    ("sqlite child: it stops when told", code == some 0) ]

/-- `lanesSqliteChild` on `:memory:` starts, serves, and stops cleanly when stdin closes. -/
def childInMemory : IO (List (String × Bool)) := LanesTests.Live.safely "sqlite child in memory" do
  let child ← IO.Process.spawn {
    cmd := ((← IO.appPath).parent.getD "." / "lanesSqliteChild").toString
    args := #[":memory:"], stdin := .piped, stdout := .piped, stderr := .piped }
  let some port := ((← LanesTests.Live.lineWithin child.stdout 60000).dropPrefix? "listening ").bind
      (·.toString.toNat?) |
    child.kill
    return [("sqlite child in memory: listens on port", false)]
  let added ← get port.toUInt16 "add"
  let (_, child) ← child.takeStdin
  let code ← LanesTests.Live.exitWithin child 30000
  return [("sqlite child in memory: serves in-memory SQLite on 2 loops and exits cleanly",
    added == (200, "1") && code == some 0)]

/-- What a call off a core is answered, by what the core was told of it. -/
def classified : List (String × Bool) :=
  let ran : Option (Outcome String Nat) := some (.ok 7)
  [ ("sqlite offloaded: a call that ran to its end is answered as it ran",
      Sqlite.Offloaded.classify ran (.done ()) == .ok 7
        && Sqlite.Offloaded.classify (some (.failed .conflict : Outcome String Nat)) (.done ()) == .failed .conflict
        && Sqlite.Offloaded.classify (some (.aborted "no" : Outcome String Nat)) (.done ()) == .aborted "no"),
    ("sqlite offloaded: one that threw or was refused a thread failed: it did not take effect",
      Sqlite.Offloaded.classify ran .failed == .failed .unavailable
        && Sqlite.Offloaded.classify ran .refused == .failed .unavailable),
    ("sqlite offloaded: one past its deadline, at the stop, or told done with no outcome may still run: unknown",
      (Sqlite.Offloaded.classify ran .expired matches .unknown _)
        && (Sqlite.Offloaded.classify ran .stopped matches .unknown _)
        && (Sqlite.Offloaded.classify (none : Option (Outcome String Nat)) (.done ()) matches .unknown _)) ]

def recordedIn (db : Sqlite.Database) : IO (Option (Array (Array Sqlite.Value))) := do
  match ← (db.onConnection fun s => s.ask (.statement { sql := "SELECT name, sha256 FROM lanes_migrations ORDER BY name" })).block with
  | some (.rows rows) => return some rows
  | some (.error ..) | none => return none

/-- Each arm of the plan of a start's migrations (`Db.Migration.plan`), on a file. -/
def hashes : IO (List (String × Bool)) := do
  let countsTbl := counts.table
  let m1 := ("0001_counts.sql", migration countsTbl)
  let m2 := ("0002_extra.sql", "CREATE TABLE extra (k INTEGER NOT NULL PRIMARY KEY) STRICT;\n")
  let m3 := ("0003_extra2.sql", "CREATE TABLE extra2 (k INTEGER NOT NULL PRIMARY KEY) STRICT;\n")
  let edited := (m1.1, m1.2 ++ "-- changed\n")
  let path ← tempFile "hashes.db"
  let first ← prepare (← Sqlite.Database.open path [m1]) StoreSchema.schema
  let recorded ← recordedIn (← Sqlite.Database.open path [m1])
  let again ← prepare (← Sqlite.Database.open path [m1]) StoreSchema.schema
  let changed ← prepare (← Sqlite.Database.open path [edited]) StoreSchema.schema
  let added ← prepare (← Sqlite.Database.open path [m1, m2]) StoreSchema.schema
  let both ← recordedIn (← Sqlite.Database.open path [m1, m2])
  -- A refused start runs no migration, and lets go of the lock while its database lives.
  let refusing ← Sqlite.Database.open path [edited, m2, m3]
  let refusedBoth ← prepare refusing StoreSchema.schema
  let probe ← Sqlite.Session.open path 0
  let freeAfter ← probe.ask (.begin false)
  discard <| probe.ask .rollback
  let extraMade ← probe.ask (.statement { sql := "SELECT count(*) FROM sqlite_schema WHERE name = 'extra2'" })
  let stillRecorded ← recordedIn refusing
  let beforeHashes ← tempFile "old.db"
  let s ← Sqlite.Session.open beforeHashes 0
  for sql in ["CREATE TABLE lanes_migrations (name TEXT COLLATE BINARY NOT NULL PRIMARY KEY) STRICT",
      s!"INSERT INTO lanes_migrations (name) VALUES ('{m1.1}')"] ++ Sqlite.Sql.create countsTbl do
    discard <| s.ask (.statement { sql })
  let filled ← prepare (← Sqlite.Database.open beforeHashes [m1]) StoreSchema.schema
  let filledHash ← recordedIn (← Sqlite.Database.open beforeHashes [m1])
  let oldChanged ← prepare (← Sqlite.Database.open beforeHashes [edited]) StoreSchema.schema
  let hashOf := fun (m : String × String) => Sqlite.Value.text (Sha256.hexOf m.2)
  return [
    ("sqlite migrations: a migration run is recorded with the hash of its text",
      first.isEmpty && recorded == some #[#[.text m1.1, hashOf m1]]),
    ("sqlite migrations: a start with the texts that ran runs none again", again.isEmpty),
    ("sqlite migrations: a start whose migration that ran has changed is refused, naming it",
      changed == [Db.Migration.editedMessage m1.1]),
    ("sqlite migrations: a new migration runs, and is recorded with its hash",
      added.isEmpty && both == some #[#[.text m1.1, hashOf m1], #[.text m2.1, hashOf m2]]),
    ("sqlite migrations: a refused start runs no migration, not even a new one, and lets go of the lock while its database lives",
      refusedBoth == [Db.Migration.editedMessage m1.1]
        && (match freeAfter with | .rows _ => true | .error .. => false)
        && (match extraMade with | .rows r => r == #[#[.int 0]] | .error .. => false)
        && stillRecorded.isSome),
    ("sqlite migrations: a file from before hashes gets the column, and the hash of the text as it is",
      filled.isEmpty && filledHash == some #[#[.text m1.1, hashOf m1]]),
    ("sqlite migrations: then a change to that migration is refused",
      oldChanged == [Db.Migration.editedMessage m1.1]),
    ("sqlite migrations: a record not of a name and a hash, or a column count not 0 or 1, is refused",
      (Sqlite.Store.migrationSteps true #[#[.int 1, .null]] [] matches .error _)
        && Sqlite.Store.hashColumn #[#[.int 2]] == none) ]

/-- SQLite live announcements (`Sqlite.Database.announcements`, `watchQuery`, `RETURNING` on
`DELETE`, `heard_max`, `listeners_max`) matching `LanesTests.LiveStore`, plus end-to-end
`LiveServe.serving` over HTTP. -/
def liveAnnouncements : IO (List (String × Bool)) := do
  let store ← Sqlite.Database.open ":memory:" (cfg := { heard_max := 64, listeners_max := 1 })
  unless (← prepare store LanesTests.LiveStore.LiveDb.schema).isEmpty do
    return [("sqlite live: schema starts", false)]
  let liveTables := [LanesTests.LiveStore.notes.table.name]
  let ann := store.announcements
  let heard ← IO.mkRef (#[] : Array Heard)
  let stop ← ann.listen fun h => heard.modify (·.push h)
  discard <| ((store.store _ _ liveTables).txn "write" (← Moment.read) (LanesTests.LiveStore.writeTxn 1 "a")).block
  let first ← ((store.store _ _ liveTables).watch "watch" (← Moment.read) (LanesTests.LiveStore.readQ 1)).block
  discard <| ((store.store _ _ liveTables).txn "write" (← Moment.read) (LanesTests.LiveStore.writeTxn 2 "b")).block
  discard <| ((store.store _ _ liveTables).txn "write" (← Moment.read) (LanesTests.LiveStore.writeTxn 2 "b")).block
  discard <| ((store.store _ _).query "read" (← Moment.read) (LanesTests.LiveStore.readQ 1)).block
  let second ← ((store.store _ _ liveTables).watch "watch" (← Moment.read) (LanesTests.LiveStore.readQ 1)).block
  let peeked ← ((store.store _ _ liveTables).watch "watch" (← Moment.read) (LanesTests.LiveStore.peekQ 1)).block
  let got ← LanesTests.LiveStore.within 2000 do return (← heard.get).size ≥ 4
  stop
  let hs ← heard.get
  let late ← IO.mkRef (#[] : Array Heard)
  for k in [0:store.cfg.heard_max + 2] do
    discard <| ((store.store _ _ liveTables).txn "write" (← Moment.read) (LanesTests.LiveStore.writeTxn 3 s!"{k}")).block
  let stop2 ← ann.listen fun h => late.modify (·.push h)
  stop2
  let slow ← IO.mkRef (#[] : Array Heard)
  let written ← IO.Promise.new (α := Unit)
  let stop3 ← ann.listen fun h => do
    slow.modify (·.push h)
    if (← slow.get).size == 2 then discard <| IO.wait written.result?
  for k in [0:store.cfg.heard_max + 10] do
    discard <| ((store.store _ _ liveTables).txn "write" (← Moment.read) (LanesTests.LiveStore.writeTxn 4 s!"{k}")).block
  written.resolve ()
  let behind ← LanesTests.LiveStore.within 5000 do return (← slow.get).toList.drop 1 |>.any (· matches .lost _)
  let past ← (ann.listen fun _ => pure ()).toBaseIO
  stop3
  -- End-to-end live HTTP serving on core loops backed by SQLite
  let sqLiveStore ← Sqlite.Database.open ":memory:"
  unless (← prepare sqLiveStore LanesTests.LiveServe.LiveNotesDb.schema).isEmpty do
    return [("sqlite live serve: schema starts", false)]
  let liveStore := sqLiveStore.store LanesTests.LiveServe.LiveNotesDb String [LanesTests.LiveServe.notes.table.name]
  let serveResults ← LanesTests.LiveServe.serving "sqlite live serve" liveStore sqLiveStore.announcements 200
  let base ← store.liveBase
  return [
    ("sqlite live: watchQuery returns answer with commit version and read spans",
      match first, second with
      | .ok (a, v, spans), .ok (b, w, _) =>
        a == some { id := 1, body := "a" } && b == a && v == Version.ofCount (base + 1) && w == Version.ofCount (base + 3)
          && spans == [.key "notes" [.int 1]]
      | _, _ => false),
    ("sqlite live: watchQuery fails for table not listed in liveTables",
      match peeked with | .aborted _ | .failed _ => true | _ => false),
    ("sqlite live: listener hears lost then each commit in order with changes, and no query",
      got && hs.toList.take 4 ==
        [.lost (Version.ofCount (base + 0)),
         .commit (Version.ofCount (base + 1)) [Change.ofRow LanesTests.LiveStore.notes.table [.int 1, .text "a"],
                                       Change.ofKey LanesTests.LiveStore.notes.table [.int 1]],
         .commit (Version.ofCount (base + 2)) [Change.ofRow LanesTests.LiveStore.notes.table [.int 2, .text "b"],
                                       Change.ofKey LanesTests.LiveStore.notes.table [.int 2]],
         .commit (Version.ofCount (base + 3)) [Change.ofRow LanesTests.LiveStore.notes.table [.int 2, .text "b"],
                                       Change.ofKey LanesTests.LiveStore.notes.table [.int 2]]]),
    ("sqlite live: late listener starts from current version",
      (← late.get).toList.take 1 == [.lost (Version.ofCount (base + 3 + store.cfg.heard_max + 2))]),
    ("sqlite live: listener left past heard_max hears lost", behind),
    ("sqlite live: stopping a listener frees its slot and listeners past listeners_max are refused",
      match past with | .error _ => true | .ok _ => false) ] ++ serveResults

/-- One boot of a file: its live store, a note written, and the version a live read of it was
given; the boot closed after. -/
def liveBoot (path : String) (body : String) :
    IO (Option (Nat × Outcome String (Option LanesTests.LiveStore.NoteRow × Version × List Span))) := do
  let store ← Sqlite.Database.open path
    [("0001_notes.sql", migration LanesTests.LiveStore.notes.table ++ migration LanesTests.LiveStore.secrets.table)]
  try
    unless (← prepare store LanesTests.LiveStore.LiveDb.schema).isEmpty do return none
    let liveTables := [LanesTests.LiveStore.notes.table.name]
    discard <| ((store.store _ _ liveTables).txn "write" (← Moment.read) (LanesTests.LiveStore.writeTxn 1 body)).block
    let read ← ((store.store _ _ liveTables).watch "watch" (← Moment.read) (LanesTests.LiveStore.readQ 1)).block
    return some (← store.liveBase, read)
  finally store.close

/-- A page that shows a live read of a file takes the reads of the file's next boot, and of a new
file's: each boot begins its versions past the last boot's (`HeardRing.base`, `Sqlite.Store.boot`),
though each has made one commit. -/
def liveAcrossRestart : IO (List (String × Bool)) := do
  let path ← tempFile "live-restart.db"
  let some (base₁, .ok (first, v₁, _)) ← liveBoot path "before" | return [("sqlite live restart: the first boot reads", false)]
  let some (base₂, .ok (second, v₂, _)) ← liveBoot path "after" | return [("sqlite live restart: the second boot reads", false)]
  -- The file replaced by a new one, which numbered no boot: its boot is at the clock, past both.
  IO.sleep 2
  let some (base₃, .ok (_, v₃, _)) ← liveBoot (← tempFile "live-restart.db") "new" | return [("sqlite live restart: a new file's boot reads", false)]
  return [
    ("sqlite live: after a restart, a live read's version is past every version of the boot before",
      first.map (·.body) == some "before" && second.map (·.body) == some "after"
        && base₁ < base₂ && v₂.atLeast v₁ && !v₁.atLeast v₂),
    ("sqlite live: a new file's first boot is past the boots of the file it replaces, begun before it",
      base₂ < base₃ && v₃.atLeast v₂ && !v₂.atLeast v₃) ]

lanes_data structure SqIdItem where
  id : Int64
  v : String
  deriving DecidableEq, Repr
  table id_items key id

lanes_data schema SqIdSchema where
  items : id_items

/-- SQLite `DbM` lazy retry-memoized `freshId` (`CallFlow.takeId`) across `block` boundaries and `SQLITE_BUSY`. -/
def freshIdAcrossRetries : IO (List (String × Bool)) := do
  let ref := SqIdSchema.itemsRef
  -- 1. On :memory: with block := 2, a single TxnM allocating 5 freshIds after a write refills without deadlocking
  let memDb ← Sqlite.Database.open ":memory:" (cfg := { block := 2 })
  let probs ← (memDb.prepareSchema [id_items.table]).block
  let fiveIdsTxn : TxnM SqIdSchema String (List Int64) := do
    let id1 ← DbM.freshId
    discard <| ref.insert { id := id1, v := "a" }
    let id2 ← DbM.freshId
    let id3 ← DbM.freshId
    let id4 ← DbM.freshId
    let id5 ← DbM.freshId
    discard <| ref.insert { id := id5, v := "e" }
    return [id1, id2, id3, id4, id5]
  let fiveRes ← ((memDb.store _ _).txn "txn" (← Moment.read) fiveIdsTxn).block
  let got5 ← ((memDb.store _ _).query "query" (← Moment.read) (ref.get (E := String) (match fiveRes with | .ok [_, _, _, _, i5] => i5 | _ => 0))).block
  -- 1b. PRAGMA query_only = ON, under which a read-only run's session runs, refuses a write
  let onlyWrite ← (memDb.onConnection fun s =>
    s.withQueryOnly (s.ask (.statement { sql := "DELETE FROM id_items" }))).block
  let afterWrite ← (memDb.onConnection fun s => s.ask (.statement { sql := "SELECT count(*) FROM id_items" })).block
  -- 2. Lazy: a TxnM without freshId does not advance lanes_ids
  let path ← tempFile "fresh_id_lazy.db"
  let mig := Migration.ofOps "0001_id_items" [.createTable id_items.table]
  let fileDb ← Sqlite.Database.openMigrations path [mig] (cfg := { block := 4, busy_ms := 0, attempts_max := 20, backoff_ms := 10, backoff_max_ms := 20 })
  let fProbs ← (fileDb.prepareSchema [id_items.table]).block
  let noIdRes ← ((fileDb.store _ _).txn "txn" (← Moment.read) (ref.insert (E := String) { id := 999, v := "manual" })).block
  let nextBefore ← (fileDb.onConnection fun s => s.ask (.statement { sql := "SELECT next FROM lanes_ids WHERE id = 0" })).block
  -- 3. Retry-memoized freshId across SQLITE_BUSY conflict
  let holder ← Sqlite.Session.open path 0
  discard <| holder.ask (.begin false)
  let busyTxn : TxnM SqIdSchema String Int64 := do
    let id ← DbM.freshId
    discard <| ref.insert { id, v := "retried" }
    return id
  let task ← IO.asTask (prio := .dedicated) ((fileDb.store _ _).txn "txn" (← Moment.read) busyTxn).block
  IO.sleep 60
  discard <| holder.ask .rollback
  let retriedRes ← IO.ofExcept task.get
  let nextAfter ← (fileDb.onConnection fun s => s.ask (.statement { sql := "SELECT next FROM lanes_ids WHERE id = 0" })).block
  let gotRetried ← ((fileDb.store _ _).query "query" (← Moment.read) (ref.get (E := String) (match retriedRes with | .ok id => id | _ => 0))).block
  return [
    ("sqlite DbM: freshId refills cleanly across block boundaries on :memory: without deadlock",
      probs.isEmpty
        && (match fiveRes with | .ok ids => ids.length == 5 && ids.eraseDups.length == 5 && ids.all (0 < ·) | _ => false)
        && (match got5 with | .ok (some r) => r.v == "e" | _ => false)),
    ("sqlite DbM: PRAGMA query_only = ON, as read-only runs set it, refuses a write and leaves the rows",
      (onlyWrite matches some (.error _ _))
        && (match afterWrite with | some (.rows rows) => rows == #[#[Sqlite.Value.int 2]] | _ => false)),
    ("sqlite DbM: write txn without freshId lazily leaves lanes_ids untouched",
      fProbs.isEmpty && noIdRes == .ok true
        && (match nextBefore with | some (.rows rows) => rows == #[#[Sqlite.Value.int 1]] | _ => false)),
    ("sqlite DbM: freshId is retry-memoized across SQLITE_BUSY conflicts and draws only one block",
      retriedRes == .ok 1
        && gotRetried == .ok (some { id := 1, v := "retried" })
        && (match nextAfter with | some (.rows rows) => rows == #[#[Sqlite.Value.int 5]] | _ => false)) ]

lanes_data inductive DayOneCmd : Type → Type where
  | insert (item : MemoryStore.DayOne.Item) : DayOneCmd Bool
  deriving CmdKind

def dayTwoColumnAddition : IO (List (String × Bool)) := do
  let path ← tempFile "day2_add_column.db"
  let conninfo := s!"sqlite:{path}"
  let env : App.EnvConfig := {
    host := "127.0.0.1", origin := none, idle_ms := 10000, drain_ms := 10000
    database := some ⟨conninfo⟩, liveKey := none, uses := .store }
  let insertedRef ← IO.mkRef false
  let cfg1 : App.Config MemoryStore.DayOne.ItemDb String DayOneCmd := {
    name := "day-test"
    migrations := [MemoryStore.DayOne.m1]
    writes := { commands := { run := fun | .insert item => MemoryStore.DayOne.ItemDb.itemsRef.insert item } }
    stores := [Sqlite.App.store]
    liveTables := []
    env := some env }
  let exit1 ← App.withStore cfg1 [] fun client => do
    let res ← client.command (.insert { id := 1, name := "alpha" })
    insertedRef.set (res == .ok true)
    return 0
  let gotRef ← IO.mkRef (none : Option (Outcome String (Option MemoryStore.DayTwo.Item)))
  let cfg2 : App.Config MemoryStore.DayTwo.ItemDb String Db.NoCmd := {
    name := "day-test"
    migrations := [MemoryStore.DayOne.m1, MemoryStore.DayTwo.m2]
    writes := App.Writes.unit
    stores := [Sqlite.App.store]
    liveTables := []
    env := some env }
  let exit2 ← App.withStore cfg2 [] fun client => do
    let res ← client.query (MemoryStore.DayTwo.ItemDb.itemsRef.get 1) "get"
    gotRef.set (some res)
    return 0
  let inserted ← insertedRef.get
  let got ← gotRef.get
  return [
    ("sqlite migrations: Day-2 Migration.ofOps addColumn via App.withStore keeps 0001_initial hash unchanged and reads defaulted row (#990)",
      exit1 == 0 && inserted && exit2 == 0
        && got == some (.ok (some { id := 1, name := "alpha", note := "default" }))) ]

def live : IO (List (String × Bool)) :=
  return (← tables) ++ (← ids) ++ (← locked) ++ (← bounds) ++ (← served) ++ (← retriedOnLoops)
    ++ (← expiredOnLoops) ++ (← child) ++ (← childInMemory) ++ (← hashes)
    ++ (← dayTwoColumnAddition) ++ (← liveAnnouncements) ++ (← liveAcrossRestart) ++ (← freshIdAcrossRetries) ++ classified

end LanesTests.Sqlite.Store
