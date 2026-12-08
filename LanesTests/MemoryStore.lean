/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lanes
import Lanes.Testing
import LanesTests.Memory

/-!
The store in memory (`Lanes/Db/IO/Memory.lean`): typed `DbM` transactions, queries, `watchQuery`,
`runRawQuery`, schema declaration & drift rejection, non-monotonic `freshId` blocks, on-loop
HTTP serving via `Router`, `Counts` tallies, and `Choice.of` parsing.
-/

namespace LanesTests.MemoryStore

open Lanes Lanes.Db Lanes.Http Lanes.Http.Effect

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
  counts : Rows counts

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

def router : Router (QueryM StoreSchema String) (TxnM StoreSchema String) :=
  (Router.empty (Q := QueryM StoreSchema String) (Cmd := TxnM StoreSchema String)).mount
    ({ endpoints := [
        Endpoint.eff "add" (TypedRoute.get (.seg "add"))
          (policy := { csrf := false, securityHeaders := false })
          (fun () () _ => do
            match ← RouteProgram.runTxn addTxn with
            | .ok n => return .text s!"{n}"
            | .aborted e | .unknown e => return .text e 500
            | .failed e => return .text e.describe 500),
        Endpoint.eff "read" (TypedRoute.get (.seg "read"))
          (policy := { csrf := false, securityHeaders := false })
          (fun () () _ => do
            match ← RouteProgram.runQuery readQuery with
            | .ok n => return .text s!"{n}"
            | .aborted e | .unknown e => return .text e 500
            | .failed e => return .text e.describe 500)] } :
      SubRouter (QueryM StoreSchema String) (TxnM StoreSchema String) Unit)

def get (port : UInt16) (path : String) : IO (Nat × String) := do
  let r ← Client.fetch port { method := .get, path := [path] }
  return (r.status, (String.fromUTF8? r.body).getD "")

def at0 : Fin Memory.begin_max := ⟨0, by decide⟩

def tables : IO (List (String × Bool)) := do
  let store ← Memory.Database.new (begin := some at0)
  let .ok () ← store.declareSchema StoreSchema.schema
    | return [("memory store: schema declares cleanly on fresh store", false)]
  let added ← ((store.store _ _).txn "add" addTxn).block
  let read ← ((store.store _ _).query "read" readQuery).block
  let aborted ← ((store.store _ _).txn "fail" failTxn).block
  let afterAbort ← ((store.store _ _).query "read" readQuery).block
  let wider := { counts.table with columns := counts.table.columns ++ [{ name := "extra", ty := .int }] }
  let rekeyed := { counts.table with key := 2 }
  let refusedWider ← store.declareSchema [wider]
  let refusedKey ← store.declareSchema [rekeyed]
  let refusedOne ← store.declareSchema [flags.table, wider]
  let kept ← ((store.store _ _).query "read" readQuery).block
  let flagsFresh ← store.declareSchema [flags.table]
  let indexed ← store.declareSchema
    [{ counts.table with indexes := [{ name := "by_value", columns := [1] }] }]
  let other ← Memory.Database.new (begin := some at0)
  let strayed ← ((other.store _ _).txn "stray" addTxn).block
  let reads ← IO.mkRef 0
  let once : IO Moment := do
    if (← reads.modifyGet fun n => (n, n + 1)) == 0 then throw (IO.userError "no clock")
    Memory.Database.now
  let blind ← Memory.Database.new (begin := some at0) (moment := once)
  discard <| blind.declareSchema StoreSchema.schema
  let unread ← ((blind.store _ _).txn "add" addTxn).block
  let afterUnread ← ((blind.store _ _).query "read" readQuery).block
  let refused {α : Type} : Except (List String) α → Bool
    | .error problems => !problems.isEmpty
    | .ok _ => false
  return [
    ("memory store: runTxn commits, runQuery reads it, and abort rolls back",
      added == .ok 1 && read == .ok 1 && aborted == .aborted "no" && afterAbort == .ok 1),
    ("memory store: a table the store holds with another column or key is refused",
      refused refusedWider && refused refusedKey),
    ("memory store: a refused schema leaves the store unchanged",
      refused refusedOne && kept == .ok 1 && (flagsFresh matches .ok ())),
    ("memory store: a new table is accepted, and an existing table with extra indexes is accepted",
      (flagsFresh matches .ok ()) && (indexed matches .ok ())),
    ("memory store: an operation on an undeclared table fails cleanly",
      strayed matches .failed _),
    ("memory store: a call whose moment cannot be read fails unavailable and changes nothing",
      (unread matches .failed _) && afterUnread == .ok 0) ]

def ids : IO (List (String × Bool)) := do
  let draw2 : TxnM StoreSchema String (List Int64) := do
    let a ← DbM.freshId
    let b ← DbM.freshId
    return [a, b]
  let draw (db : Memory.Database) := ((db.store _ _).txn "ids" draw2).block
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
    (App.serve router (store.store StoreSchema String) id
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
  return [
    ("memory store: served on loops via Router, a core each",
      loops.cores == 2 && addedOnLoops == (200, "1") && readOnLoops == (200, "1")),
    ("memory store: metrics page shows config families, store counts, then app families", ordered),
    ("memory store: counts record core transactions accurately",
      tally.calls == 1 && tally.attempts == 1 && tally.committed == 1) ]

lanes_data structure MemDbmRow where
  name : String
  value : Int64
  deriving DecidableEq, Repr
  table mem_dbm_rows key name

lanes_data schema MemDbmSchema where
  rows : Rows mem_dbm_rows

def tallyAndWatch : IO (List (String × Bool)) := do
  let countsRef ← Counts.new
  let store ← Memory.Database.new (begin := some at0) (counts := some countsRef)
  let .ok () ← store.declareSchema StoreSchema.schema
    | return [("memory store tally: schema declares", false)]
  let rAdd ← ((store.store _ _ [counts.table.name]).txn "add" addTxn).block
  let rFail ← ((store.store _ _ [counts.table.name]).txn "other" failTxn).block
  let rRead ← ((store.store _ _).query "other" readQuery).block
  let rWatch ← ((store.store _ _ [counts.table.name]).watch "other" readQuery).block
  let tAdd := (← countsRef.read).get "add"
  let tOther := (← countsRef.read).get "other"
  -- Moment failure: called == 1, attempts == 0, unavailable == 1
  let badCounts ← Counts.new
  let badStore ← Memory.Database.new (begin := some at0)
    (moment := throw (IO.userError "clock down")) (counts := some badCounts)
  discard <| badStore.declareSchema StoreSchema.schema
  let rBad ← ((badStore.store _ _).txn "add" addTxn).block
  let tBad := (← badCounts.read).get "add"
  -- Typed DbM + Migration.ofOps + RawQuery
  let mig := Migration.ofOps "0001_rows" [.createTable mem_dbm_rows.table]
  let dbmCounts ← Counts.new
  let dbmStore ← Memory.Database.new (begin := some at0) (counts := some dbmCounts) (migrations := [mig])
  let insRes ← ((dbmStore.store _ _ [mem_dbm_rows.table.name]).txn "ins"
    (MemDbmSchema.rowsRef.insert (E := String) { name := "k", value := 7 })).block
  let getRes ← ((dbmStore.store _ _).query "get" (MemDbmSchema.rowsRef.get (E := String) "k")).block
  let rawQ : RawQuery MemDbmSchema String (Option Int64) :=
    { tables := [mem_dbm_rows.table.name]
      sql := "SELECT value FROM mem_dbm_rows WHERE name = $1"
      params := [.text "k"]
      decode := fun
        | [[.int v]] => .ok (some v)
        | [] => .ok none
        | _ => .error "bad"
      spec := fun db => .ok ((db.rows.get "k").map (·.value)) }
  let rawRes ← dbmStore.runRawQuery rawQ "raw"
  let liveStore := dbmStore.store MemDbmSchema String [mem_dbm_rows.table.name]
  let writer ← IO.asTask (prio := .dedicated) do
    for i in [1:301] do
      discard <| (liveStore.txn "set" (MemDbmSchema.rowsRef.upsert (E := String)
        { name := "k", value := Int64.ofNat (i + 7) })).block
  let mut watchesAgree := true
  for _ in [0:300] do
    match ← dbmStore.watchRawQuery rawQ [mem_dbm_rows.table.name] with
    | .ok (some v, ver, _) => watchesAgree := watchesAgree && ver == Version.ofCount (v.toInt.toNat - 6)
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
    ("memory store: Tally.attempted does not increment when reading moment fails before attempt",
      (rBad matches .failed _) && tBad.calls == 1 && tBad.attempts == 0 && tBad.unavailable == 1),
    ("memory store: typed DbM runTxn/runQuery/runRawQuery with Migration.ofOps executes and records Tally.attempted",
      insRes == .ok true && getRes == .ok (some { name := "k", value := 7 })
        && rawRes == .ok (some 7)
        && tIns.calls == 1 && tIns.attempts == 1 && tIns.committed == 1
        && tGet.calls == 1 && tGet.attempts == 1 && tGet.committed == 1),
    ("memory store: watchRawQuery reads its rows and its version at once, while commits land (#938)",
      watchesAgree) ]

lanes_data schema PruneTestDb where
  jobs : Rows (Jobs.JobRow.tableCodec "prune_jobs")
  keys : Rows (Keys.KeyEntry.tableCodec "prune_keys")

private def pruneTestQueue : Jobs.Queue PruneTestDb String :=
  { ref := PruneTestDb.jobsRef, payload := Jobs.Payload.json }

private def pruneTestKeys : Keys PruneTestDb String :=
  { ref := PruneTestDb.keysRef, payload := Jobs.Payload.json }

private def pruner : IO (List (String × Bool)) := do
  let mig := Migration.ofOps "0001_prune"
    [.createTable (Jobs.JobRow.tableCodec "prune_jobs").table,
     .createTable (Keys.KeyEntry.tableCodec "prune_keys").table]
  let counts ← Counts.new
  let db ← Memory.Database.openMigrations [mig] (counts := some counts)
  let _ ← db.declareSchema PruneTestDb.schema
  let store := db.store PruneTestDb String
  let now ← Clock.wallMs
  let oldMs := Int64.ofNat (now - 10_000)
  let recentMs := Int64.ofNat (now + 60_000)
  -- Seed one old done job, one old pending job, one old key, and one recent key.
  let seeded ← (store.txn "seed" (do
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
    let snap ← (store.query "check" (do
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

def live : IO (List (String × Bool)) :=
  return (← tables) ++ (← ids) ++ (← served) ++ (← tallyAndWatch) ++ (← pruner)

def naming : String := "a database"

/-- The choice of a store from the arguments, in each case. -/
def tests : List (String × Bool) :=
  [ ("store choice: --memory and no database is the store in memory, the flag taken from the arguments",
      Choice.of ["8080", "--memory"] "" false naming matches .ok (.memory, ["8080"])),
    ("store choice: a database named and no flag is the database",
      Choice.of ["8080"] "" true naming matches .ok (.database, ["8080"])),
    ("store choice: neither is refused, naming both choices",
      match Choice.of ["8080"] "" false naming with
      | .error why => (why.splitOn "--memory").length > 1 && (why.splitOn naming).length > 1
      | .ok _ => false),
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
        && Choice.of ["--memory"] "sqlite:x.db" false naming matches .error _
        && Choice.of ["--memory"] "sqlite:x.db" true naming matches .error _),
    ("live key: on the database with tables watched and no key, the server is not started, "
      ++ "and why names LANES_LIVE_KEY",
      match Live.startKey .database true false with
      | .refused why => (why.splitOn "LANES_LIVE_KEY").length > 1
      | .given | .fresh => false),
    ("live key: keys given are used on every store; the store in memory, SQLite, or the database "
      ++ "with nothing watched makes one",
      Live.startKey .database true true == .given && Live.startKey .memory true true == .given
        && Live.startKey .memory true false == .fresh
        && Live.startKey (.sqlite "x.db") true false == .fresh
        && Live.startKey .database false false == .fresh) ]

end LanesTests.MemoryStore
