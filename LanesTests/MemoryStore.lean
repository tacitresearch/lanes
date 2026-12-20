/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lanes
import Lanes.Testing
import LanesTests.Memory

/-!
The store in memory (`Lanes/Db/IO/Memory.lean`): typed `DbM` transactions, queries, `watchQuery`,
schema declaration & drift rejection, non-monotonic `freshId` blocks, on-loop
HTTP serving via `Router`, `Counts` tallies, and `Choice.of` parsing.
-/

namespace LanesTests.MemoryStore

open Lanes Lanes.Db Lanes.Http

local instance {S E : Type} [Db.DbState S] : Lanes.CmdKind (Db.TxnM S E) where
  cmdKind _ := "txn"

lanes_data structure CountRow where
  name : String
  value : Int64
  deriving DecidableEq, Repr
  table counts key name

lanes_data structure FlagRow where
  name : String
  on : Bool
  deriving DecidableEq, Repr
  table flags key name

lanes_data schema StoreSchema where
  counts

def addTxn : TxnM StoreSchema String Int64 := do
  let cur := (← StoreSchema.countsRef.get "n").map (·.value) |>.getD 0
  let next := cur + 1
  discard <| StoreSchema.countsRef.upsert { name := "n", value := next }
  return next

def readQuery : QueryM StoreSchema String Int64 := do
  return (← StoreSchema.countsRef.get "n").map (·.value) |>.getD 0

def failTxn : TxnM StoreSchema String Int64 := do
  discard <| StoreSchema.countsRef.upsert { name := "n", value := 999 }
  DbM.abort "no"

def router : Router StoreSchema String (TxnM StoreSchema String) :=
  Router.of [SubRouter.mount ({ name := "main", endpoints := [
        Endpoint.writeGet "add" (Route.get (.seg "add")) .anon (policy := some { csrf := false, securityHeaders := false })
          (fun _ => do
            match ← HandlerM.cmd addTxn with
            | .ok n => return Response.text s!"{n}"
            | .error e => return Response.text e 500),
        Endpoint.read "read" (Route.get (.seg "read")) .anon (policy := some { csrf := false, securityHeaders := false })
          (fun _ => do
            match ← HandlerM.query readQuery with
            | .ok n => return Response.text s!"{n}"
            | .error e => return Response.text e 500)] } :
      SubRouter StoreSchema String (TxnM StoreSchema String) Unit)]

def get (port : UInt16) (path : String) : IO (Nat × String) := do
  let r ← Client.fetch port { method := .get, path := [path] }
  return (r.status, (String.fromUTF8? r.body).getD "")

def at0 : Fin Memory.begin_max := ⟨0, by decide⟩

def tables : IO (List (String × Bool)) := do
  let store ← Memory.Database.new (begin := some at0)
  let .ok () ← store.declareSchema StoreSchema.schema
    | return [("memory store: schema declares cleanly on fresh store", false)]
  let added ← ((store.store _ _).txn "add" (← Moment.read) addTxn).block
  let read ← ((store.store _ _).query "read" (← Moment.read) readQuery).block
  let aborted ← ((store.store _ _).txn "fail" (← Moment.read) failTxn).block
  let afterAbort ← ((store.store _ _).query "read" (← Moment.read) readQuery).block
  let at12345 : Moment := { now_ms := 12345 }
  let nowRead ← ((store.store _ _).query "now" at12345 (DbM.nowMs : QueryM StoreSchema String Int64)).block
  let nowTxn ← ((store.store _ _).txn "now" at12345 (DbM.nowMs : TxnM StoreSchema String Int64)).block
  let wider := { counts.table with columns := counts.table.columns ++ [{ name := "extra", ty := .int }] }
  let rekeyed := { counts.table with key := 2 }
  let refusedWider ← store.declareSchema [wider]
  let refusedKey ← store.declareSchema [rekeyed]
  let refusedOne ← store.declareSchema [flags.table, wider]
  let kept ← ((store.store _ _).query "read" (← Moment.read) readQuery).block
  let flagsFresh ← store.declareSchema [flags.table]
  let indexed ← store.declareSchema
    [{ counts.table with indexes := [{ name := "by_value", columns := [1] }] }]
  let other ← Memory.Database.new (begin := some at0)
  let strayed ← ((other.store _ _).txn "stray" (← Moment.read) addTxn).block
  let refused {α : Type} : Except (List String) α → Bool
    | .error problems => !problems.isEmpty
    | .ok _ => false
  return [
    ("memory store: runTxn commits, runQuery reads it, and abort rolls back",
      added == .ok 1 && read == .ok 1 && aborted == .aborted "no" && afterAbort == .ok 1),
    ("memory store: a query and a transaction run at the moment their caller gives",
      nowRead == .ok 12345 && nowTxn == .ok 12345),
    ("memory store: a table the store holds with another column or key is refused",
      refused refusedWider && refused refusedKey),
    ("memory store: a refused schema leaves the store unchanged",
      refused refusedOne && kept == .ok 1 && (flagsFresh matches .ok ())),
    ("memory store: a new table is accepted, and an existing table with extra indexes is accepted",
      (flagsFresh matches .ok ()) && (indexed matches .ok ())),
    ("memory store: an operation on an undeclared table fails cleanly",
      strayed matches .failed _) ]

def ids : IO (List (String × Bool)) := do
  let draw2 : TxnM StoreSchema String (List Int64) := do
    let a ← DbM.freshId
    let b ← DbM.freshId
    return [a, b]
  let draw (db : Memory.Database) : IO _ := do ((db.store _ _).txn "ids" (← Moment.read) draw2).block
  let first ← draw (← Memory.Database.new (begin := some at0))
  let late ← draw (← Memory.Database.new (begin := some ⟨Memory.begin_max - 1, by decide⟩))
  let drawn ← (List.range 4).mapM fun _ => do draw (← Memory.Database.new)
  let firsts := drawn.filterMap fun
    | .ok (id :: _) => some id
    | _ => none
  return [
    ("memory store: freshId draws from the configured beginning block",
      first == .ok [Int64.ofNat (Memory.first 0), Int64.ofNat (Memory.first 0 + 1)]),
    ("memory store: a store beginning at begin_max - 1 gives JSON-exact Int64 ids",
      match late with
      | .ok l => l.all fun id => 0 < id && id < 9007199254740992
      | _ => false),
    ("memory store: stores drawn at random begin apart, below begin_max",
      firsts.length == 4 && firsts.eraseDups.length == 4
        && firsts.all fun id => 0 < id && id.toNatClampNeg < Memory.first Memory.begin_max) ]

def served : IO (List (String × Bool)) := do
  let counts ← Counts.new
  let store ← Memory.Database.new (begin := some at0) (counts := some counts)
  let .ok () ← store.declareSchema StoreSchema.schema
    | return [("memory store: schema declares for serving", false)]
  let family (name : String) : Metrics.Family := { name, help := name, series := .gauge [([], 1)] }
  let loops ← Http.serve
    (Site.serve router (store.store StoreSchema String) id
      (opts := { metrics := do return (← store.metrics) ++ [family "test_extra"] }))
    { port := 0, cores := 2
      ops := { metricsPath := some "/metrics", metrics := pure [family "test_given"] } }
  let onLoops := loops.port
  let addedOnLoops ← get onLoops "add"
  let readOnLoops ← get onLoops "read"
  let (_, page) ← get onLoops "metrics"
  loops.stop.block
  let at_ (name : String) : Nat := ((page.splitOn name).headD page).length
  let ordered := page.length > 0 && at_ "test_given" < at_ "lanes_store_calls_total"
    && at_ "lanes_store_calls_total" < at_ "test_extra" && at_ "test_extra" < page.length
  let tally := (← counts.read).get "txn"
  let readTally := (← counts.read).get "read"
  return [
    ("memory store: served on loops via Router, a core each",
      loops.cores == 2 && addedOnLoops == (200, "1") && readOnLoops == (200, "1")),
    ("memory store: metrics page shows config families, store counts, then app families", ordered),
    ("memory store: counts record core transactions and per-endpoint queries accurately",
      tally.calls == 1 && tally.attempts == 1 && tally.committed == 1
        && readTally.calls == 1 && readTally.attempts == 1 && readTally.committed == 1
        && (page.splitOn "kind=\"read\"").length > 1) ]

lanes_data structure MemDbmRow where
  name : String
  value : Int64
  deriving DecidableEq, Repr
  table mem_dbm_rows key name

lanes_data schema MemDbmSchema where
  rows : mem_dbm_rows

def tallyAndWatch : IO (List (String × Bool)) := do
  let countsRef ← Counts.new
  let store ← Memory.Database.new (begin := some at0) (counts := some countsRef)
  let .ok () ← store.declareSchema StoreSchema.schema
    | return [("memory store tally: schema declares", false)]
  let rAdd ← ((store.store _ _ [counts.table.name]).txn "add" (← Moment.read) addTxn).block
  let rFail ← ((store.store _ _ [counts.table.name]).txn "other" (← Moment.read) failTxn).block
  let rRead ← ((store.store _ _).query "other" (← Moment.read) readQuery).block
  let rWatch ← ((store.store _ _ [counts.table.name]).watch "other" (← Moment.read) readQuery).block
  let tAdd := (← countsRef.read).get "add"
  let tOther := (← countsRef.read).get "other"
  -- Typed DbM + Migration.ofOps
  let mig := Migration.ofOps "0001_rows" [.createTable mem_dbm_rows.table]
  let dbmCounts ← Counts.new
  let dbmStore ← Memory.Database.new (begin := some at0) (counts := some dbmCounts) (migrations := [mig])
  let insRes ← ((dbmStore.store _ _ [mem_dbm_rows.table.name]).txn "ins" (← Moment.read)
    (MemDbmSchema.rowsRef.insert (E := String) { name := "k", value := 7 })).block
  let getRes ← ((dbmStore.store _ _).query "get" (← Moment.read) (MemDbmSchema.rowsRef.get (E := String) "k")).block
  let liveStore := dbmStore.store MemDbmSchema String [mem_dbm_rows.table.name]
  let writer ← IO.asTask (prio := .dedicated) do
    for i in [1:301] do
      discard <| (liveStore.txn "set" (← Moment.read) (MemDbmSchema.rowsRef.upsert (E := String)
        { name := "k", value := Int64.ofNat (i + 7) })).block
  let base ← dbmStore.liveBase
  let mut watchesAgree := true
  for _ in [0:300] do
    match ← (liveStore.watch "watch" (← Moment.read) (MemDbmSchema.rowsRef.get (E := String) "k")).block with
    | .ok (some r, ver, _) => watchesAgree := watchesAgree && ver == Version.ofCount (base + r.value.toInt.toNat - 6)
    | _ => watchesAgree := false
  discard <| IO.wait writer
  let tIns := (← dbmCounts.read).get "ins"
  let tGet := (← dbmCounts.read).get "get"
  return [
    ("memory store: Tally.attempted counts every attempted txn, query, and watch",
      rAdd == .ok 1 && rFail == .aborted "no"
        && rRead == .ok 1 && (rWatch matches .ok (1, _, _))
        && tAdd.calls == 1 && tAdd.attempts == 1 && tAdd.committed == 1
        && tOther.calls == 3 && tOther.attempts == 3 && tOther.aborted == 1 && tOther.committed == 2),
    ("memory store: typed DbM runTxn/runQuery with Migration.ofOps executes and records Tally.attempted",
      insRes == .ok true && getRes == .ok (some { name := "k", value := 7 })
        && tIns.calls == 1 && tIns.attempts == 1 && tIns.committed == 1
        && tGet.calls == 1 && tGet.attempts == 1 && tGet.committed == 1),
    ("memory store: a watch reads its rows and its version at once, while commits land (#938)",
      watchesAgree) ]

lanes_data schema PruneTestDb where
  jobs : (Jobs.JobRow.tableCodec "prune_jobs")
  keys : (IdempotencyKeys.Entry.tableCodec "prune_keys")

private def pruneTestQueue : Jobs.Queue PruneTestDb String :=
  { ref := PruneTestDb.jobsRef, payload := Jobs.Payload.json }

private def pruneTestKeys : IdempotencyKeys PruneTestDb String :=
  { ref := PruneTestDb.keysRef, payload := Jobs.Payload.json }

private def pruner : IO (List (String × Bool)) := do
  let mig := Migration.ofOps "0001_prune"
    [.createTable (Jobs.JobRow.tableCodec "prune_jobs").table,
     .createTable (IdempotencyKeys.Entry.tableCodec "prune_keys").table]
  let counts ← Counts.new
  let db ← Memory.Database.openMigrations [mig] (counts := some counts)
  let _ ← db.declareSchema PruneTestDb.schema
  let store := db.store PruneTestDb String
  let now ← Clock.wallMs
  let oldMs := Int64.ofNat (now - 10_000)
  let recentMs := Int64.ofNat (now + 60_000)
  -- Seed one old done job, one old pending job, one old key, and one recent key.
  let seeded ← (store.txn "seed" (← Moment.read) (do
    PruneTestDb.jobsRef.insert_ {
      id := 1, key := "done-old", work := "\"a\"", status := Jobs.Status.done.code
      attempts := 1, due_ms := oldMs, lease := 0 }
    PruneTestDb.jobsRef.insert_ {
      id := 2, key := "pend-old", work := "\"b\"", status := Jobs.Status.pending.code
      attempts := 0, due_ms := oldMs, lease := 0 }
    PruneTestDb.keysRef.insert_ {
      key := "key-old", requestHash := "h1", answer := "r1", created_at_ms := oldMs }
    PruneTestDb.keysRef.insert_ {
      key := "key-new", requestHash := "h2", answer := "r2", created_at_ms := recentMs })).block
  let p ← Pruner.start store [
    PruneTask.jobs pruneTestQueue (name := "prune.jobs") (interval_ms := 20) (retention_ms := 1000),
    PruneTask.keys pruneTestKeys (name := "prune.keys") (interval_ms := 20) (retention_ms := 1000)
  ] (runImmediately := true)
  -- Wait briefly for at least one prune pass, then stop promptly.
  let mut pruned := false
  for _ in [0:40] do
    let snap ← (store.query "check" (← Moment.read) (do
      let j1 ← PruneTestDb.jobsRef.get 1
      let j2 ← PruneTestDb.jobsRef.get 2
      let k1 ← PruneTestDb.keysRef.get "key-old"
      let k2 ← PruneTestDb.keysRef.get "key-new"
      pure (j1.isNone && j2.isSome && k1.isNone && k2.isSome))).block
    if snap == .ok true then
      pruned := true
      break
    IO.sleep 25
  p.stop.block
  db.close
  let cJobs := (← counts.read).get "prune.jobs"
  let cKeys := (← counts.read).get "prune.keys"
  return [
    ("db pruner: Pruner.start deletes old terminal jobs and old keys, preserves pending jobs and recent keys, and stops cleanly",
      seeded == .ok () && pruned && cJobs.committed ≥ 1 && cKeys.committed ≥ 1) ]

namespace DayOne

lanes_data structure Item where
  id : Int64
  name : String
  deriving DecidableEq, Repr
  table items "lanes_day_items" key id

lanes_data schema ItemDb where
  items

def initialTable : Sql.Table :=
  { name := "lanes_day_items", key := 1
    columns := [{ name := "id", ty := .int }, { name := "name", ty := .text }] }

def m1 : Migration :=
  Migration.ofOps "0001_initial" [.createSequence, .createTable initialTable]

end DayOne

namespace DayTwo

lanes_data structure Item where
  id : Int64
  name : String
  note : String
  deriving DecidableEq, Repr
  table items "lanes_day_items" key id

lanes_data schema ItemDb where
  items

def m2 : Migration :=
  Migration.ofOps "0002_add_note"
    [.addColumn "lanes_day_items" { name := "note", ty := .text } (.text "default")]

end DayTwo

private def dayTwoMigration : IO (List (String × Bool)) := do
  let db ← Memory.Database.new (begin := some at0) (migrations := [DayOne.m1])
  let decl1 ← db.declareSchema DayOne.ItemDb.schema
  let ins ← ((db.store DayOne.ItemDb String).txn "ins" (← Moment.read)
    (DayOne.ItemDb.itemsRef.insert { id := 1, name := "alpha" })).block
  db.migrate [DayTwo.m2]
  let decl2 ← db.declareSchema DayTwo.ItemDb.schema
  let got ← ((db.store DayTwo.ItemDb String).query "get" (← Moment.read)
    (DayTwo.ItemDb.itemsRef.get 1)).block
  db.close
  let fresh ← Memory.Database.new (begin := some at0) (migrations := [DayOne.m1, DayTwo.m2])
  let declFresh ← fresh.declareSchema DayTwo.ItemDb.schema
  fresh.close
  return [
    ("memory store: Day-2 Migration.ofOps addColumn upgrades existing rows with default value (#990)",
      (decl1 matches .ok ()) && ins == .ok true && (decl2 matches .ok ()) && (declFresh matches .ok ())
        && got == .ok (some { id := 1, name := "alpha", note := "default" })) ]

private def storelessUnit : IO (List (String × Bool)) := do
  let (qOk, qAbort, txRefused) ← Store.withUnit (E := String) fun store => do
    let m : Moment := { now_ms := 7777 }
    let ok ← (store.query "q" m (DbM.nowMs : QueryM Unit String Int64)).block
    let ab ← (store.query "q" m (DbM.abort "boom" : QueryM Unit String Nat)).block
    let tx ← (store.txn "tx" m (pure () : TxnM Unit String Unit)).block
    return (ok == .ok 7777, ab == .aborted "boom", tx matches .failed (.refused _))
  let choiceRef ← IO.mkRef (none : Option Choice)
  let argsRef ← IO.mkRef ([] : List String)
  let qClientRef ← IO.mkRef (none : Option (Outcome String Nat))
  let cfg : App.Config Unit String Db.NoCmd := {
    name := "storeless-test"
    writes := App.Writes.unit
    env := some {
      host := "127.0.0.1", origin := none, idle_ms := 10000, drain_ms := 10000
      database := none, liveKey := none, uses := .server } }
  let exitCode ← App.withStore cfg ["8080"] fun client => do
    choiceRef.set (some client.choice)
    argsRef.set client.args
    qClientRef.set (some (← client.query (pure 42)))
    return 0
  let choice ← choiceRef.get
  let args ← argsRef.get
  let qClient ← qClientRef.get
  return [
    ("storeless: Store.withUnit evaluates pure queries, preserves aborts, and refuses write txns",
      qOk && qAbort && txRefused),
    ("storeless: App.withStore with Writes.unit and zero tables selects Choice.none automatically",
      exitCode == 0 && choice == some .none && args == ["8080"] && qClient == some (.ok 42)) ]

/-- A binary's modes through `App.run`, on the storeless configuration: a worker-only replica on
port 0 with no origin serves the ops endpoints and nothing else, and `cli` after `--memory` runs
the command with the arguments after it. -/
private def modes : IO (List (String × Bool)) := do
  let cliArgs ← IO.mkRef (none : Option (List String))
  let cfg : App.Config Unit String Db.NoCmd := {
    name := "modes-test"
    writes := App.Writes.unit
    server := { App.serverConfig with port := 0, cores := 1, ops := { App.serverConfig.ops with accessLog := .off } }
    cli := some fun client => do cliArgs.set (some client.args); return 7
    router := fun _ => Router.of [SubRouter.mount (U := Unit) {
      name := "main"
      endpoints := [.read "sample" (.get (.seg "sample")) .anon
        (policy := some { cache := some (.publicFor 1) }) fun _ => do
          let text ← HandlerM.total (pure "shared" : QueryM Unit Empty String)
          return Response.text text] }]
    -- Both modes inherit the same settings. Only the HTTP server mounts the sample route.
    options := fun _ opts => { opts with
      publicSnapshots := [{ endpoint := "sample" }]
      metrics := do
        return (← opts.metrics) ++ [{ name := "modes_test_jobs_total", help := "Jobs.", series := .counter [([], 3)] }] }
    env := some {
      host := "127.0.0.1", origin := none, idle_ms := 10000, drain_ms := 1000
      database := none, liveKey := none, uses := .server } }
  let web := { cfg with env := cfg.env.map fun e => { e with origin := some "http://127.0.0.1" } }
  let sample ← Testing.withApp web ["0"] fun port => get port "sample"
  let missing ← Testing.withApp { web with router := fun _ => Router.of [] } ["0"] fun _ => pure ()
  let worker ← Testing.withApp cfg [App.workerOnlyFlag, "0"] fun port => do
    let ready ← Client.fetch port (Ops.get "/readyz")
    let page ← Client.fetch port { method := .get, path := ["sample"] }
    let liveSub ← Client.fetch port { method := .post, path := ["_lanes", "live"] }
    let metrics ← Client.fetch port (Ops.get "/metrics")
    let appMetric := ((String.fromUTF8? metrics.body).getD "").contains "modes_test_jobs_total 3"
    return (ready.status, page.status, liveSub.status, appMetric)
  let cliExit ← App.run cfg ["--memory", "cli", "status", "1"]
  let cliArgsMemory ← cliArgs.get
  let _ ← App.run cfg ["cli", "status", "10", "--memory"]
  let cliArgsTrailing ← cliArgs.get
  let noCli ← App.run { cfg with cli := none } ["cli", "status"]
  let served ← App.run { cfg with waitForStop := some fun srv => Lanes.block srv.stop } ["0"]
  return [
    ("app modes: the web server mounts the configured public snapshot endpoint",
      sample.toOption == some (200, "shared")),
    ("app modes: web startup still rejects a missing snapshot endpoint",
      match missing with
      | .error why => why.contains "unknown or ambiguous public snapshot endpoint: sample"
      | .ok _ => false),
    ("app modes: a worker-only replica on port 0 ignores web snapshots, serves /readyz without an origin, and no page or live updates",
      worker.toOption.map (fun (a, b, c, _) => (a, b, c)) == some (200, 404, 404)),
    ("app modes: a worker-only replica applies the app's options: its own metrics family is served",
      worker.toOption.map (·.2.2.2) == some true),
    ("app modes: cli after --memory runs the command with the arguments after it",
      cliExit == 7 && cliArgsMemory == some ["status", "1"]),
    ("app modes: a --memory after cli is the command's argument, not a store flag",
      cliArgsTrailing == some ["status", "10", "--memory"]),
    ("app modes: cli is refused, exiting 2, by a binary that has no command", noCli == 2),
    ("app modes: serving on port 0 still needs an origin", served == 1) ]

def live : IO (List (String × Bool)) :=
  return (← tables) ++ (← ids) ++ (← served) ++ (← tallyAndWatch) ++ (← pruner)
    ++ (← dayTwoMigration) ++ (← storelessUnit) ++ (← modes)

def naming : String := "a database"

/-- The choice of a store from the arguments, in each case. -/
def tests : List (String × Bool) :=
  let env : App.EnvConfig :=
    { host := "127.0.0.1", origin := none, idle_ms := 1, drain_ms := 1, database := none, liveKey := none
      uses := .server }
  let prune : PruneTask PruneTestDb String := PruneTask.keys pruneTestKeys (retention_ms := 1000)
  [ ("db pruner: a task's cutoff is its retention before now, and none while the clock reads less than its retention or past what an Int64 holds",
      prune.cutoff? 0 == none && prune.cutoff? 999 == none && prune.cutoff? 1000 == some 0
        && prune.cutoff? 1001 == some 1
        && prune.cutoff? (2 ^ 63 + 999) == some (Int64.ofNat (2 ^ 63 - 1))
        && prune.cutoff? (2 ^ 63 + 1000) == none),
    ("app args: --worker-only anywhere is a worker-only replica, its port read without the flag",
      App.Args.parse ["8081", "--worker-only"] == { mode := .workerOnly, rest := ["8081"] }
        && (App.listening App.serverConfig env ["--worker-only", "8081"]).toOption.map (·.port) == some 8081),
    ("app args: cli after any --memory is a command, its arguments what follows",
      App.Args.parse ["--memory", "cli", "status", "1"] == { mode := .cli ["status", "1"], rest := ["--memory"] }
        && App.Args.parse ["cli"] == { mode := .cli [], rest := [] }),
    ("app args: a --memory after cli is the command's, not the store's",
      App.Args.parse ["cli", "status", "10", "--memory"] == { mode := .cli ["status", "10", "--memory"], rest := [] }),
    ("app args: cli after a port is no command, and the port parse refuses it",
      App.Args.parse ["8080", "cli"] == { mode := .serve, rest := ["8080", "cli"] }
        && (App.listening App.serverConfig env ["8080", "cli"]).toOption.isNone),
    ("app args: publicOrigin reads the port past --worker-only",
      App.publicOrigin App.serverConfig env ["--worker-only", "9000"] matches .ok "http://127.0.0.1:9000"),
 ("store choice: --memory and no database is the store in memory, the flag taken from the arguments",
      Choice.of ["8080", "--memory"] "" false naming matches .ok (.memory, ["8080"])),
    ("store choice: a database named and no flag is the database",
      Choice.of ["8080"] "" true naming matches .ok (.postgres, ["8080"])),
    ("store choice: neither is refused, naming both choices",
      match Choice.of ["8080"] "" false naming with
      | .error why => (why.splitOn "--memory").length > 1 && (why.splitOn naming).length > 1
      | .ok _ => false),
    ("store choice: storeless := true chooses Choice.none when no flag or URL is given, and --memory or sqlite: still overrides",
      (Choice.of ["8080"] "" false naming (storeless := true) matches .ok (.none, ["8080"]))
        && (Choice.of ["8080", "--memory"] "" false naming (storeless := true) matches .ok (.memory, ["8080"]))
        && (Choice.of ["8080"] "sqlite::memory:" false naming (storeless := true) matches .ok (.sqlite ":memory:", ["8080"]))
        && (Choice.of ["8080"] "" true naming (storeless := true) matches .ok (.postgres, ["8080"]))
        && (Choice.of ["--memory"] "" true naming (storeless := true) matches .error _)),
    ("store choice: both is refused",
      Choice.of ["--memory"] "" true naming matches .error _),
    ("store choice: a sqlite: URL is SQLite at its path",
      (match Choice.of ["8080"] "sqlite:data/app.db" false naming with
        | .ok (choice, rest) => choice == .sqlite "data/app.db" && rest == ["8080"]
        | .error _ => false)
        && (match Choice.of ["8080"] "sqlite::memory:" false naming with
        | .ok (choice, rest) => choice == .sqlite ":memory:" && rest == ["8080"]
        | .error _ => false)),
    ("store choice: a sqlite: URL and a database named otherwise is refused",
      Choice.of ["8080"] "sqlite:x.db" true naming matches .error _),
    ("store choice: sqlite: with no path, or with --memory, is refused",
      Choice.of [] "sqlite:" false naming matches .error _
        && (Choice.of ["--memory"] "sqlite:secret.db" false naming matches
          .error "both --memory and a sqlite: URL are given: give one")
        && Choice.of ["--memory"] "sqlite:x.db" true naming matches .error _),
    ("store choice: the arguments left are Choice.rest, whatever the store",
      Choice.rest ["--memory", "9000"] == ["9000"] && Choice.rest ["9000"] == ["9000"]
        && ((Choice.of ["--memory", "9000"] "" false naming).toOption.map (·.2)) == some ["9000"]),
    ("live key: LANES_LIVE_KEY shorter than 32 bytes is refused at start without being shown",
      (match Environment.read (App.envReader .live) [("LANES_LIVE_KEY", "hunter2")] with
        | .error ps => ps.map (·.render) == ["LANES_LIVE_KEY: shorter than 32 bytes (a secret, not shown)"]
        | .ok _ => false)
        && ((Environment.read (App.envReader .live)
            [("LANES_LIVE_KEY", String.ofList (List.replicate 32 'k'))]).toOption.map (·.liveKey.isSome))
          == some true
        && ((Environment.read (App.envReader .live) []).toOption.map (·.liveKey.isNone)) == some true),
    ("live key: on the database with tables watched and no key, the server is not started, "
      ++ "and why names LANES_LIVE_KEY",
      match Live.startKey .postgres true false with
      | .refused why => (why.splitOn "LANES_LIVE_KEY").length > 1
      | .given | .fresh => false),
    ("live key: keys given are used on every store; Choice.none, the store in memory, SQLite, or the database "
      ++ "with nothing watched makes one",
      Live.startKey .postgres true true == .given && Live.startKey .memory true true == .given
        && Live.startKey .none false true == .given
        && Live.startKey .none false false == .fresh
        && Live.startKey .memory true false == .fresh
        && Live.startKey (.sqlite "x.db") true false == .fresh
        && Live.startKey .postgres false false == .fresh) ]

end LanesTests.MemoryStore
