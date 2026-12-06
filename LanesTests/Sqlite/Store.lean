/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lanes.Services.Sqlite.IO.Database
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

open Lanes Lanes.Db Lanes.Http
open LanesTests.MemoryStore (program router get at0)
open LanesTests.Oracle.Service.Typed (mark marks)

def tempFile (name : String) : IO String := do
  return ((← IO.FS.createTempDir) / name).toString

def started {Q A : Type} (store : Sqlite.Database) (p : Program Q A) : IO (Except (List String) (Calls p)) :=
  (Db.Store.start store p).block

def refused {α : Type} : Except (List String) α → Bool
  | .error problems => !problems.isEmpty
  | .ok _ => false

def problemsOf {α : Type} : Except (List String) α → List String
  | .error problems => problems
  | .ok _ => []

/-- The SQL that makes `program`'s table, as a migration. -/
def migration (t : Table) : String := String.intercalate ";\n" (Sqlite.Sql.create t) ++ ";\n"

def tables : IO (List (String × Bool)) := do
  let memory ← Sqlite.Database.open ":memory:"
  let .ok calls ← started memory program
    | return [("sqlite store: a program starts on a database in memory, which makes its tables", false)]
  let added ← (calls.call .add).block
  let read ← (calls.call .read).block
  let aborted ← (calls.call .fail).block
  let path ← tempFile "tables.db"
  let bare ← Sqlite.Database.open path
  let missing ← started bare program
  let counts := LanesTests.Contract.counts.table
  let migrated ← Sqlite.Database.open path [("0001_counts.sql", migration counts)]
  let first ← started migrated program
  let again ← started migrated program
  let ranOnce ← match ← (migrated.onConnection fun s => s.exec (.statement { sql := "SELECT count(*) FROM lanes_migrations" })).block with
    | some (.rows rows) => pure (rows == #[#[.int 1]])
    | _ => pure false
  let wider := { counts with columns := counts.columns ++ [{ name := "extra", ty := .int }] }
  let refusedWider ← started migrated { program with schema := [wider] }
  let refusedKey ← started migrated { program with schema := [{ counts with key := 2 }] }
  let refusedType ← started migrated
    { program with schema := [{ counts with columns := counts.columns.map ({ · with ty := .text }) }] }
  let brokenPath ← tempFile "broken.db"
  let broken ← Sqlite.Database.open brokenPath [("0001_bad.sql", "CREATE TABLE x (;\n")]
  let badMigration ← started broken program
  let other ← Sqlite.Session.open brokenPath 0
  let lockFree ← other.exec (.begin false)
  discard <| other.exec .rollback
  -- Used after the check, so that its connection is not closed, which would roll back alone.
  let brokenAgain ← started broken program
  let refusedNull ← started migrated
    { program with schema := [{ counts with columns := counts.columns.map ({ · with nullable := true }) }] }
  let nocase ← Sqlite.Database.open (← tempFile "nocase.db")
    [("0001_counts.sql", (migration counts).replace "COLLATE BINARY" "COLLATE NOCASE")]
  let refusedCollation ← started nocase program
  let noStrict ← Sqlite.Database.open (← tempFile "nostrict.db")
    [("0001_counts.sql", (migration counts).replace "STRICT, WITHOUT ROWID" "WITHOUT ROWID")]
  let refusedStrict ← started noStrict program
  let noWr ← Sqlite.Database.open (← tempFile "nowr.db")
    [("0001_counts.sql", (migration counts).replace "STRICT, WITHOUT ROWID" "STRICT")]
  let refusedWr ← started noWr program
  let tagged : Table :=
    { name := "tagged", key := 1,
      columns := [{ name := "id", ty := .int }, { name := "tag", ty := .text }, { name := "ok", ty := .bool }],
      indexes := [{ name := "by_tag", columns := [1], unique := true }] }
  let taggedProg : Program Unit Unit := { schema := [tagged], handler := { txn := fun _ => pure () } }
  let partialDb ← Sqlite.Database.open (← tempFile "partial.db")
    [("0001_tagged.sql",
      (Sqlite.Sql.create tagged).headD "" ++ ";\n"
        ++ "CREATE UNIQUE INDEX \"tagged_by_tag\" ON \"tagged\" (\"tag\") WHERE \"id\" > 0;\n")]
  let refusedPartial ← started partialDb taggedProg
  let noBoolCheckDb ← Sqlite.Database.open (← tempFile "nobool.db")
    [("0001_tagged.sql",
      (migration tagged).replace " CHECK (\"ok\" IN (0, 1))" "")]
  let refusedBoolCheck ← started noBoolCheckDb taggedProg
  let unindexedNocase : Table :=
    { name := "notes_nc", key := 1,
      columns := [{ name := "id", ty := .int }, { name := "note", ty := .text }] }
  let unindexedProg : Program Unit Unit :=
    { schema := [unindexedNocase], handler := { txn := fun _ => pure () } }
  let unindexedDb ← Sqlite.Database.open (← tempFile "unindexed_nc.db")
    [("0001_notes.sql", (migration unindexedNocase).replace "COLLATE BINARY" "COLLATE NOCASE")]
  let refusedUnindexedNocase ← started unindexedDb unindexedProg
  let pragmas ← (migrated.onConnection fun s => do
    let mode ← s.exec (.statement { sql := "PRAGMA journal_mode" })
    let sync ← s.exec (.statement { sql := "PRAGMA synchronous" })
    return (mode, sync)).block
  let emptyPath ← try discard <| Sqlite.Database.open ""; pure false catch _ => pure true
  let tooMany ← started memory
    ({ schema := [], handler := LanesTests.Memory.giving (memory.cfg.block + 1) } : Program Unit (List Int64))
  for p in problemsOf missing ++ problemsOf refusedWider ++ problemsOf refusedKey ++ problemsOf refusedType do
    IO.println s!"  {p}"
  return [
    ("sqlite store: a program's call commits, a query reads it, and a call that aborts fails",
      added == .committed 1 && read == .committed 1 && aborted == .failed (.aborted "no")),
    ("sqlite store: in memory its lifetime is the process, and a file's is durable",
      Db.Store.lifetime memory == .process && Db.Store.lifetime bare == .durable),
    ("sqlite store: a file without the program's table, and no migration that makes it, is refused",
      problemsOf missing == ["table missing: counts"]),
    ("sqlite store: a migration makes the table, and runs once however many programs start",
      (first matches .ok _) && (again matches .ok _) && ranOnce),
    ("sqlite store: a table held with another column, another key or another type is refused, as on PostgreSQL",
      refused refusedWider && refused refusedKey && refused refusedType),
    ("sqlite store: a migration that fails is refused, and its transaction is rolled back, the lock let go",
      refused badMigration && refused brokenAgain && (match lockFree with | .rows _ => true | .error .. => false)),
    ("sqlite store: a table held with a column of another nullability is refused", refused refusedNull),
    ("sqlite store: a key compared by another collation than BINARY is refused",
      problemsOf refusedCollation == ["column counts.name is compared by the collation NOCASE, not BINARY"]),
    ("sqlite store: tables without STRICT, without WITHOUT ROWID, with partial unique index, without bool CHECK, or with non-indexed NOCASE TEXT are refused",
      problemsOf refusedStrict == ["table counts is not STRICT"]
        && problemsOf refusedWr == ["table counts is not WITHOUT ROWID"]
        && problemsOf refusedPartial == ["unique index missing: tagged.by_tag (tag)"]
        && problemsOf refusedBoolCheck == ["boolean column tagged.ok lacks CHECK (ok IN (0, 1))"]
        && problemsOf refusedUnindexedNocase == ["column notes_nc.note is compared by the collation NOCASE, not BINARY"]),
    ("sqlite store: a file is in write-ahead logging, every commit on the disk before it is answered",
      match pragmas with
      | some (.rows mode, .rows sync) => mode == #[#[.text "wal"]] && sync == #[#[.int 2]]
      | _ => false),
    ("sqlite store: an empty path is refused", emptyPath),
    ("sqlite store: a program whose calls take more ids than a block is refused", refused tooMany),
    ("sqlite store: its calls are served on loops", (WebStore.loops memory program) matches .ok _) ]

def marksProgram : Program Unit (List Int64 × Bool) := { schema := [marks], handler := mark }

/-- Calls at once of each of `stores`: the ids of the calls that committed with every id free. -/
def given (stores : List Sqlite.Database) (each : Nat) : IO (List Int64 × Nat) := do
  let calls ← stores.mapM fun db => do
    match ← started db marksProgram with
    | .ok calls => return calls.call
    | .error e => throw (IO.userError s!"sqlite store ids: {e}")
  let tasks ← (calls.flatMap fun c => List.replicate each c).mapM fun c => IO.asTask (c ()).block
  let results ← tasks.mapM fun t => IO.ofExcept t.get
  return (results.flatMap fun | .committed (ids, true) => ids | _ => [],
    results.countP fun | .committed (_, true) => true | _ => false)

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
  let .ok calls ← started memory marksProgram | return [("sqlite store ids: starts in memory", false)]
  let firstInMemory ← (calls.call ()).block
  let late ← Sqlite.Database.open ":memory:" (begin := some ⟨Memory.begin_max - 1, by decide⟩)
  let .ok lateCalls ← started late marksProgram | return [("sqlite store ids: starts in memory", false)]
  let lateIds ← (lateCalls.call ()).block
  let one ← Sqlite.Database.open (← tempFile "one.db") m (cfg := cfg)
  let .ok oneCalls ← started one marksProgram | return [("sqlite store ids: starts on a file", false)]
  let sequential ← (List.range 5).mapM fun _ => (oneCalls.call ()).block
  return [
    (s!"sqlite store ids: 48 calls of two databases on one file commit, each under two ids that were free",
      committed == 48 && once.length == 96),
    ("sqlite store ids: 8 calls of a later life of the file commit under ids no earlier call was given",
      committedLater == 8 && all.length == 112 && all.eraseDups.length == all.length && all.all (0 < ·)),
    ("sqlite store ids: a database in memory begins its ids where it is given",
      firstInMemory == .committed ([1, 2], true)),
    ("sqlite store ids: one that begins as late as it may begins there, with ids exact as JSON numbers",
      match lateIds with
      | .committed (l, true) => l.head? == some (Int64.ofNat (1 + (Memory.begin_max - 1) * Memory.block))
          && l.all fun id => 0 < id && id < 9007199254740992
      | _ => false),
    ("sqlite store ids: calls one after another take the rest of a block, then a new one",
      sequential == [[1, 2], [3, 4], [5, 6], [7, 8], [9, 10]].map fun ids => .committed (ids, true)) ]

def locked : IO (List (String × Bool)) := do
  let path ← tempFile "locked.db"
  let db ← Sqlite.Database.open path [("0001_counts.sql", migration LanesTests.Contract.counts.table)]
    (cfg := { busy_ms := 0, attempts_max := 2, backoff_ms := 1, backoffMax_ms := 1 })
  let .ok calls ← started db program | return [("sqlite store: starts on a file", false)]
  let holder ← Sqlite.Session.open path 0
  discard <| holder.exec (.begin false)
  let busy ← (calls.call .add).block
  let read ← (calls.call .read).block
  discard <| holder.exec .rollback
  let after ← (calls.call .add).block
  -- What was committed is read by the next life of the file.
  let next ← Sqlite.Database.open path [("0001_counts.sql", migration LanesTests.Contract.counts.table)]
  let .ok nextCalls ← started next program | return [("sqlite store: starts again on the file", false)]
  let kept ← (nextCalls.call .read).block
  return [
    ("sqlite store: a call while another writer holds the lock fails as a conflict, after its attempts",
      busy == .failed .conflict),
    ("sqlite store: a query is not blocked by that writer", read == .committed 0),
    ("sqlite store: once the lock is let go the call commits", after == .committed 1),
    ("sqlite store: what a life of a file committed, the next reads", kept == .committed 1) ]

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
    match ← (db.onConnection fun s => s.exec (.statement { sql })).block with
    | some (.rows rows) => pure (some rows)
    | _ => pure none
  return [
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
  let counts ← Counts.new
  let store ← Sqlite.Database.open ":memory:" (counts := some counts)
  let .ok started ← (Http.start store program).block
    | return [("sqlite store: the program starts", false)]
  let running ← Http.serve (.router started router) { port := 0, cores := 2, offloadThreads := 2 }
  try
    let port := running.port
    let added ← get port "add"
    let read ← get port "read"
    let adds ← atOnce port "add" 32
    let readAll ← get port "read"
    let tally := (← counts.read).get "add"
    running.stop.block
    return [
      ("sqlite store: served on loops, a core each, a call each request",
        running.cores == 2 && added == (200, "1") && read == (200, "1")),
      ("sqlite store: 32 adds at once on loops, on its one connection in memory, each commit once",
        countedOnce adds 1 32 && readAll == (200, "33")),
      ("sqlite store: its calls on loops are counted, by every core",
        tally.calls == 33 && tally.committed == 33) ]
  catch e =>
    running.stop.block
    throw e

/-- The program on a file, its counts, served on loops as `cfg` and `config` say. -/
def onLoops (name : String) (cfg : Sqlite.Config) (config : ServerConfig) :
    IO (Option (String × Counts × Running)) := do
  let path ← tempFile name
  let counts ← Counts.new
  let store ← Sqlite.Database.open path [("0001_counts.sql", migration LanesTests.Contract.counts.table)]
    (counts := some counts) (cfg := cfg)
  match ← (Http.start store program).block with
  | .ok started => return some (path, counts, ← Http.serve (.router started router) config)
  | .error _ => return none

/-- On loops, a call that meets another writer's lock is tried again once its backoff has
passed, holding no thread, and commits once the lock is let go. -/
def retriedOnLoops : IO (List (String × Bool)) := do
  let some (path, counts, running) ← onLoops "retried.db"
      { busy_ms := 0, attempts_max := 50, backoff_ms := 20, backoffMax_ms := 40 }
      { port := 0, cores := 2 }
    | return [("sqlite on loops, retried: it is served", false)]
  let holder ← Sqlite.Session.open path 0
  try
    let port := running.port
    discard <| holder.exec (.begin false)
    let added ← IO.asTask (prio := .dedicated) (get port "add")
    let met ← (LanesTests.Live.waitFor 30000 do return ((← counts.read).get "add").conflicts ≥ 1).block
    discard <| holder.exec .rollback
    let added ← IO.ofExcept added.get
    let read ← get port "read"
    let tally := (← counts.read).get "add"
    running.stop.block
    return [
      ("sqlite on loops: a call that meets another writer's lock is tried again after its backoff, and commits once it is let go",
        met && added == (200, "1") && read == (200, "1") && 1 < tally.attempts && tally.conflicts + 1 == tally.attempts
          && tally.committed == 1) ]
  catch e =>
    try discard <| holder.exec .rollback catch _ => pure ()
    running.stop.block
    throw e

/-- On loops, an attempt still waiting for another writer's lock when its request's deadline
passes is `unknown` and not tried again: once the lock is let go it commits, once. -/
def expiredOnLoops : IO (List (String × Bool)) := do
  let some (path, counts, running) ← onLoops "expired.db" { busy_ms := 5000 }
      { port := 0, cores := 2, gate := { requestTimeout_ms := 300 } }
    | return [("sqlite on loops, expired: it is served", false)]
  let holder ← Sqlite.Session.open path 0
  try
    let port := running.port
    discard <| holder.exec (.begin false)
    let added ← get port "add"
    IO.sleep 300
    discard <| holder.exec .rollback
    let ended ← (LanesTests.Live.waitFor 30000 do return (← running.offloading) == 0).block
    let read ← get port "read"
    let tally := (← counts.read).get "add"
    running.stop.block
    return [
      ("sqlite on loops: an attempt past its request's deadline is answered 504, is unknown, is not tried again, and commits once",
        ended && added.1 == 504 && read == (200, "1") && tally.attempts == 1 && tally.unknown == 1) ]
  catch e =>
    try discard <| holder.exec .rollback catch _ => pure ()
    running.stop.block
    throw e

/-- A program on a file served by `lanesSqliteChild`, as an application serves it: it says on
standard error that it serves on loops, and answers adds at once, each committed once. -/
def child : IO (List (String × Bool)) := LanesTests.Live.safely "sqlite child" do
  let path ← tempFile "child.db"
  let child ← IO.Process.spawn {
    cmd := ((← IO.appPath).parent.getD "." / "lanesSqliteChild").toString
    args := #[path], stdin := .piped, stdout := .piped, stderr := .piped }
  let served ← LanesTests.Live.lineWithin child.stderr 60000
  let some port := ((← LanesTests.Live.lineWithin child.stdout 60000).dropPrefix? "listening ").bind
      (·.toString.toNat?) |
    child.kill
    return [(s!"sqlite child: says the port it listens on (standard error: {served})", false)]
  let adds ← atOnce port.toUInt16 "add" 64
  let read ← get port.toUInt16 "read"
  -- Its standard input is closed as the handle is let go of.
  let (_, child) ← child.takeStdin
  let code ← LanesTests.Live.exitWithin child 30000
  return [
    (s!"sqlite child: an application on SQLite says it is served on loops: {served}",
      served == "lanes: serving on 2 loops"),
    ("sqlite child: 64 adds at once on a file, through two offload threads and its pool, each commit once",
      countedOnce adds 0 64 && read == (200, "64")),
    ("sqlite child: it stops when told", code == some 0) ]

/-- `lanesSqliteChild` on `:memory:`, a store whose lifetime is the process: before it says it
serves on loops, it says on standard error that what it commits lasts only until it ends. -/
def childInMemory : IO (List (String × Bool)) := LanesTests.Live.safely "sqlite child in memory" do
  let child ← IO.Process.spawn {
    cmd := ((← IO.appPath).parent.getD "." / "lanesSqliteChild").toString
    args := #[":memory:"], stdin := .piped, stdout := .piped, stderr := .piped }
  let notice ← LanesTests.Live.lineWithin child.stderr 60000
  let served ← LanesTests.Live.lineWithin child.stderr 60000
  let (_, child) ← child.takeStdin
  let code ← LanesTests.Live.exitWithin child 30000
  return [(s!"sqlite child in memory: says the store lasts only as long as the process, then that it "
      ++ s!"serves: {notice} / {served}",
    some notice == Lifetime.process.notice && served == "lanes: serving on 2 loops"
      && code == some 0)]

/-- What an attempt off a core is taken to have ended as, by what the core was told of it. -/
def classified : List (String × Bool) :=
  let ran : Attempt Nat := .committed 7
  [ ("sqlite offloaded: an attempt that ran to its end ended as it ran",
      Sqlite.Offloaded.classify ran (.done ()) == ran
        && Sqlite.Offloaded.classify (.conflict : Attempt Nat) (.done ()) == .conflict),
    ("sqlite offloaded: one that threw or was refused a thread is dropped, and tried again",
      Sqlite.Offloaded.classify ran .failed == .dropped && Sqlite.Offloaded.classify ran .refused == .dropped),
    ("sqlite offloaded: one past its deadline or at the stop may still run: unknown, not tried again",
      Sqlite.Offloaded.classify ran .expired == .unknown && Sqlite.Offloaded.classify ran .stopped == .unknown) ]

def recordedIn (db : Sqlite.Database) : IO (Option (Array (Array Sqlite.Value))) := do
  match ← (db.onConnection fun s => s.exec (.statement { sql := "SELECT name, sha256 FROM lanes_migrations ORDER BY name" })).block with
  | some (.rows rows) => return some rows
  | some (.error ..) | none => return none

/-- Each arm of the plan of a start's migrations (`Db.Migration.plan`), on a file. -/
def hashes : IO (List (String × Bool)) := do
  let counts := LanesTests.Contract.counts.table
  let m1 := ("0001_counts.sql", migration counts)
  let m2 := ("0002_extra.sql", "CREATE TABLE extra (k INTEGER NOT NULL PRIMARY KEY) STRICT;\n")
  let m3 := ("0003_extra2.sql", "CREATE TABLE extra2 (k INTEGER NOT NULL PRIMARY KEY) STRICT;\n")
  let edited := (m1.1, m1.2 ++ "-- changed\n")
  let path ← tempFile "hashes.db"
  let first ← started (← Sqlite.Database.open path [m1]) program
  let recorded ← recordedIn (← Sqlite.Database.open path [m1])
  let again ← started (← Sqlite.Database.open path [m1]) program
  let changed ← started (← Sqlite.Database.open path [edited]) program
  let added ← started (← Sqlite.Database.open path [m1, m2]) program
  let both ← recordedIn (← Sqlite.Database.open path [m1, m2])
  -- A refused start runs no migration, and lets go of the lock while its database lives.
  let refusing ← Sqlite.Database.open path [edited, m2, m3]
  let refusedBoth ← started refusing program
  let probe ← Sqlite.Session.open path 0
  let freeAfter ← probe.exec (.begin false)
  discard <| probe.exec .rollback
  let extraMade ← probe.exec (.statement { sql := "SELECT count(*) FROM sqlite_schema WHERE name = 'extra2'" })
  let stillRecorded ← recordedIn refusing
  let beforeHashes ← tempFile "old.db"
  let s ← Sqlite.Session.open beforeHashes 0
  for sql in ["CREATE TABLE lanes_migrations (name TEXT COLLATE BINARY NOT NULL PRIMARY KEY) STRICT",
      s!"INSERT INTO lanes_migrations (name) VALUES ('{m1.1}')"] ++ Sqlite.Sql.create counts do
    discard <| s.exec (.statement { sql })
  let filled ← started (← Sqlite.Database.open beforeHashes [m1]) program
  let filledHash ← recordedIn (← Sqlite.Database.open beforeHashes [m1])
  let oldChanged ← started (← Sqlite.Database.open beforeHashes [edited]) program
  let hashOf := fun (m : String × String) => Sqlite.Value.text (Sha256.hexOf m.2)
  return [
    ("sqlite migrations: a migration run is recorded with the hash of its text",
      (first matches .ok _) && recorded == some #[#[.text m1.1, hashOf m1]]),
    ("sqlite migrations: a start with the texts that ran runs none again", again matches .ok _),
    ("sqlite migrations: a start whose migration that ran has changed is refused, naming it",
      problemsOf changed == [Db.Migration.editedMessage m1.1]),
    ("sqlite migrations: a new migration runs, and is recorded with its hash",
      (added matches .ok _) && both == some #[#[.text m1.1, hashOf m1], #[.text m2.1, hashOf m2]]),
    ("sqlite migrations: a refused start runs no migration, not even a new one, and lets go of the lock while its database lives",
      problemsOf refusedBoth == [Db.Migration.editedMessage m1.1]
        && (match freeAfter with | .rows _ => true | .error .. => false)
        && (match extraMade with | .rows r => r == #[#[.int 0]] | .error .. => false)
        && stillRecorded.isSome),
    ("sqlite migrations: a file from before hashes gets the column, and the hash of the text as it is",
      (filled matches .ok _) && filledHash == some #[#[.text m1.1, hashOf m1]]),
    ("sqlite migrations: then a change to that migration is refused",
      problemsOf oldChanged == [Db.Migration.editedMessage m1.1]),
    ("sqlite migrations: a record not of a name and a hash, or a column count not 0 or 1, is refused",
      (Sqlite.Store.migrationSteps true #[#[.int 1, .null]] [] matches .error _)
        && Sqlite.Store.hashColumn #[#[.int 2]] == none) ]

def stopRepliesRetries : IO (List (String × Bool)) := do
  let counts ← Counts.new
  let db ← Sqlite.Database.open ":memory:" (counts := some counts)
    (cfg := { attempts_max := 3, backoff_ms := 1000, backoffMax_ms := 1000 })
  let replies ← IO.mkRef ([] : List (Reply Int64))
  let seat : Http.Cores.Seat Int64 := {
    index := 0, cores := 1
    watch := fun _ => pure false
    close := fun _ => pure ()
    reply := fun r => replies.modify (· ++ [r])
    watched := fun _ => pure ()
    now_ms := pure 100
    wall_ms := pure 100
    offload := fun _ tell => tell .refused }
  let driver ← db.backend program seat
  driver.call { id := 7, request := .add }
  let beforeStop ← replies.get
  let wakeBefore ← driver.wakeAt
  driver.stop
  let afterStop ← replies.get
  let wakeAfter ← driver.wakeAt
  let tally := (← counts.read).get "add"
  return [
    ("sqlite on loops: stop replies unavailable to calls waiting in retry backoff",
      beforeStop.isEmpty && wakeBefore.isSome && wakeAfter.isNone
        && afterStop == [{ id := 7, result := .failed .unavailable }]
        && tally.unavailable == 1) ]

/-- SQLite live announcements (`Db.Store.announcements`, `Calls.watch`, `RETURNING` on `DELETE`,
`heard_max`, `listeners_max`) matching `LanesTests.LiveStore`. -/
def liveAnnouncements : IO (List (String × Bool)) := do
  let store ← Sqlite.Database.open ":memory:" (cfg := { heard_max := 64, listeners_max := 1 })
  let .ok calls ← started store LanesTests.LiveStore.program
    | return [("sqlite live: program starts", false)]
  let some watch := calls.watch | return [("sqlite live: store provides watch", false)]
  let some ann := Db.Store.announcements store | return [("sqlite live: store provides announcements", false)]
  let heard ← IO.mkRef (#[] : Array Heard)
  let stop ← ann.listen fun h => heard.modify (·.push h)
  discard <| (calls.call (.write 1 "a")).block
  let first ← (watch (.read 1)).block
  discard <| (calls.call (.write 2 "b")).block
  discard <| (calls.call (.write 2 "b")).block
  discard <| (calls.call (.read 1)).block
  let second ← (watch (.read 1)).block
  let peeked ← (watch (.peek 1)).block
  let got ← LanesTests.LiveStore.within 2000 do return (← heard.get).size ≥ 4
  stop
  let hs ← heard.get
  let late ← IO.mkRef (#[] : Array Heard)
  for k in [0:store.cfg.heard_max + 2] do discard <| (calls.call (.write 3 s!"{k}")).block
  let stop2 ← ann.listen fun h => late.modify (·.push h)
  stop2
  let slow ← IO.mkRef (#[] : Array Heard)
  let stop3 ← ann.listen fun h => do
    slow.modify (·.push h)
    if (← slow.get).size == 2 then IO.sleep 200
  for k in [0:store.cfg.heard_max + 10] do discard <| (calls.call (.write 4 s!"{k}")).block
  let behind ← LanesTests.LiveStore.within 5000 do return (← slow.get).toList.drop 1 |>.any (· matches .lost _)
  let past ← (ann.listen fun _ => pure ()).toBaseIO
  stop3
  let unwatched ← (watch (.look 1)).block
  -- End-to-end live HTTP serving on core loops backed by SQLite
  let sqLiveStore ← Sqlite.Database.open ":memory:"
  let serveResults ← LanesTests.LiveServe.serving "sqlite live serve" sqLiveStore 200
  return [
    ("sqlite live: watch returns answer with commit version and read spans",
      match first, second with
      | .committed (a, v, spans), .committed (b, w, _) =>
        a == some (1, "a") && b == a && v == Version.ofCount 1 && w == Version.ofCount 3
          && spans == [.key "notes" [.int 1]]
      | _, _ => false),
    ("sqlite live: watch fails for table not listed in liveTables",
      match peeked with | .failed (.aborted _) => true | _ => false),
    ("sqlite live: listener hears lost then each commit in order with changes, and no query",
      got && hs.toList.take 4 ==
        [.lost (Version.ofCount 0),
         .commit (Version.ofCount 1) [Change.ofRow LanesTests.LiveStore.notes.table [.int 1, .text "a"],
                                       Change.ofKey LanesTests.LiveStore.notes.table [.int 1]],
         .commit (Version.ofCount 2) [Change.ofRow LanesTests.LiveStore.notes.table [.int 2, .text "b"],
                                       Change.ofKey LanesTests.LiveStore.notes.table [.int 2]],
         .commit (Version.ofCount 3) [Change.ofRow LanesTests.LiveStore.notes.table [.int 2, .text "b"],
                                       Change.ofKey LanesTests.LiveStore.notes.table [.int 2]]]),
    ("sqlite live: late listener starts from current version",
      (← late.get).toList.take 1 == [.lost (Version.ofCount (3 + store.cfg.heard_max + 2))]),
    ("sqlite live: listener left past heard_max hears lost", behind),
    ("sqlite live: stopping a listener frees its slot and listeners past listeners_max are refused",
      match past with | .error _ => true | .ok _ => false),
    ("sqlite live: unwatched query is rejected by watch",
      match unwatched with | .failed (.aborted _) => true | _ => false) ] ++ serveResults

lanes_data structure SqIdItem where
  id : Int64
  v : String
  deriving DecidableEq, Repr
  table id_items key id

lanes_data schema SqIdSchema where
  items : Int64 => SqIdItem := id_items

/-- SQLite `DbM` lazy retry-memoized `freshId` (`IdMemo`) across `block` boundaries and `SQLITE_BUSY`. -/
def dbmIdMemo : IO (List (String × Bool)) := do
  let ref := SqIdSchema.itemsRef
  -- 1. On :memory: with block := 2, a single TxnM allocating 5 freshIds after a write refills without deadlocking
  let memDb ← Sqlite.Database.open ":memory:" (cfg := { block := 2 })
  let probs ← (memDb.prepareSchema [id_items.table]).block
  let fiveIdsTxn : TxnM SqIdSchema (List Int64) := do
    let id1 ← DbM.freshId
    discard <| ref.insert { id := id1, v := "a" }
    let id2 ← DbM.freshId
    let id3 ← DbM.freshId
    let id4 ← DbM.freshId
    let id5 ← DbM.freshId
    discard <| ref.insert { id := id5, v := "e" }
    return [id1, id2, id3, id4, id5]
  let fiveRes ← (memDb.runTxn fiveIdsTxn).block
  let got5 ← (memDb.runQuery (ref.get (E := String) (match fiveRes with | .ok [_, _, _, _, i5] => i5 | _ => 0))).block
  -- 1b. PRAGMA query_only = ON blocks mutating RawQuery on SQLite while read-only RawQuery succeeds
  let rawReadQ : RawQuery SqIdSchema String Nat :=
    { tables := [id_items.table.name]
      sql := "SELECT count(*) FROM id_items"
      params := []
      decode := fun | [[.int n]] => .ok n.toInt.toNat | _ => .error "bad"
      spec := fun db => .ok db.items.size }
  let rawWriteQ : RawQuery SqIdSchema String Unit :=
    { tables := [id_items.table.name]
      sql := "DELETE FROM id_items"
      params := []
      decode := fun _ => .ok ()
      spec := fun _ => .ok () }
  let rawReadBefore ← (memDb.runRawQuery rawReadQ).block
  let rawWriteBlocked ← (memDb.runRawQuery rawWriteQ).block
  let rawReadAfter ← (memDb.runRawQuery rawReadQ).block
  -- 2. Lazy: a TxnM without freshId does not advance lanes_ids
  let path ← tempFile "idmemo_lazy.db"
  let mig := Migration.ofOps "0001_id_items" [.createTable id_items.table]
  let fileDb ← Sqlite.Database.openMigrations path [mig] (cfg := { block := 4, busy_ms := 0, attempts_max := 20, backoff_ms := 10, backoffMax_ms := 20 })
  let fProbs ← (fileDb.prepareSchema [id_items.table]).block
  let noIdRes ← (fileDb.runTxn (ref.insert (E := String) { id := 999, v := "manual" })).block
  let nextBefore ← (fileDb.onConnection fun s => s.exec (.statement { sql := "SELECT next FROM lanes_ids WHERE id = 0" })).block
  -- 3. Retry-memoized freshId across SQLITE_BUSY conflict
  let holder ← Sqlite.Session.open path 0
  discard <| holder.exec (.begin false)
  let busyTxn : TxnM SqIdSchema Int64 := do
    let id ← DbM.freshId
    discard <| ref.insert { id, v := "retried" }
    return id
  let task ← IO.asTask (prio := .dedicated) (fileDb.runTxn busyTxn).block
  IO.sleep 60
  discard <| holder.exec .rollback
  let retriedRes ← IO.ofExcept task.get
  let nextAfter ← (fileDb.onConnection fun s => s.exec (.statement { sql := "SELECT next FROM lanes_ids WHERE id = 0" })).block
  let gotRetried ← (fileDb.runQuery (ref.get (E := String) (match retriedRes with | .ok id => id | _ => 0))).block
  return [
    ("sqlite DbM: freshId refills cleanly across block boundaries on :memory: without deadlock",
      probs.isEmpty
        && (match fiveRes with | .ok ids => ids.length == 5 && ids.eraseDups.length == 5 && ids.all (0 < ·) | _ => false)
        && (match got5 with | .ok (some r) => r.v == "e" | _ => false)),
    ("sqlite DbM: PRAGMA query_only = ON blocks mutating RawQuery while read-only RawQuery succeeds",
      rawReadBefore == .ok 2
        && (match rawWriteBlocked with | .failed _ => true | _ => false)
        && rawReadAfter == .ok 2),
    ("sqlite DbM: write txn without freshId lazily leaves lanes_ids untouched",
      fProbs.isEmpty && noIdRes == .ok true
        && (match nextBefore with | some (.rows rows) => rows == #[#[Sqlite.Value.int 1]] | _ => false)),
    ("sqlite DbM: freshId is retry-memoized across SQLITE_BUSY conflicts and draws only one block",
      retriedRes == .ok 1
        && gotRetried == .ok (some { id := 1, v := "retried" })
        && (match nextAfter with | some (.rows rows) => rows == #[#[Sqlite.Value.int 5]] | _ => false)) ]

def live : IO (List (String × Bool)) :=
  return (← tables) ++ (← ids) ++ (← locked) ++ (← bounds) ++ (← served) ++ (← retriedOnLoops)
    ++ (← expiredOnLoops) ++ (← stopRepliesRetries) ++ (← child) ++ (← childInMemory) ++ (← hashes)
    ++ (← liveAnnouncements) ++ (← dbmIdMemo) ++ classified

end LanesTests.Sqlite.Store
