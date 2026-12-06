/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lanes
import Lanes.Testing
import LanesTests.Memory

/-!
The store in memory as `main` chooses it (`Lanes/Web/IO/Memory.lean`): the tables it takes and
refuses, an operation on a table it does not hold, where its calls are numbered from, its calls
served over HTTP on loops, by its driver and on offload threads, and the choice of a store from `--memory`.
-/

namespace LanesTests.MemoryStore

open Lanes Lanes.Db Lanes.Http
open LanesTests.Contract (counts flags Ask handler)

def program : Program Ask Int64 :=
  { schema := [counts.table], handler, queries := LanesTests.Memory.queries
    kind := fun q => if q matches .add then "add" else "other" }

def router : Router Unit Ask Int64 :=
  { endpoints := [
      Endpoint.txn (.get (.seg "add")) (fun () _ => .ok (.add, fun a => .text s!"{a}"))
        (policy := { csrf := false, securityHeaders := false }),
      Endpoint.query (.get (.seg "read")) (fun () _ => .ok (.read, fun a => .text s!"{a}"))
        (policy := { csrf := false, securityHeaders := false })] }

def get (port : UInt16) (path : String) : IO (Nat × String) := do
  let r ← Client.fetch port { method := .get, path := [path] }
  return (r.status, (String.fromUTF8? r.body).getD "")

def at0 : Fin Memory.begin_max := ⟨0, by decide⟩

def started {Q A : Type} (store : Memory.Database) (p : Program Q A) : IO Bool := do
  return (← (Db.Store.start store p).block) matches .ok _

def call {Q A : Type} (store : Memory.Database) (p : Program Q A) (q : Q) :
    IO (Option (Result A)) := do
  match ← (Db.Store.start store p).block with
  | .ok calls => return some (← (calls.call q).block)
  | .error _ => return none

/-- A handler that writes a table its program does not declare. -/
def stray : Program Ask Int64 := { program with schema := [] }

def tables : IO (List (String × Bool)) := do
  let store ← Memory.Database.new (begin := some at0)
  let .ok calls ← (Db.Store.start store program).block
    | return [("memory store: a program starts on a store that holds nothing", false)]
  let added ← (calls.call .add).block
  let read ← (calls.call .read).block
  let aborted ← (calls.call .fail).block
  let again ← call store program .read
  let wider := { counts.table with columns := counts.table.columns ++ [{ name := "extra", ty := .int }] }
  let rekeyed := { counts.table with key := 2 }
  let refusedWider ← (Db.Store.start store { program with schema := [wider] }).block
  let refusedKey ← (Db.Store.start store { program with schema := [rekeyed] }).block
  let refusedOne ← (Db.Store.start store { program with schema := [flags.table, wider] }).block
  let kept ← (calls.call .read).block
  let flagsFresh ← started store { program with schema := [flags.table] }
  let indexed ← started store
    { program with schema := [{ counts.table with indexes := [{ name := "by_value", columns := [1] }] }] }
  let other ← Memory.Database.new (begin := some at0)
  let strayed ← call other stray .add
  let afterStray ← call other program .read
  let reads ← IO.mkRef 0
  let once : IO Moment := do
    if (← reads.modifyGet fun n => (n, n + 1)) == 0 then throw (IO.userError "no clock")
    Memory.Database.now
  let blind ← Memory.Database.new (begin := some at0) (moment := once)
  let unread ← call blind program .add
  let afterUnread ← call blind program .read
  let tooMany ← (Db.Store.start store
    ({ schema := [], handler := LanesTests.Memory.giving (Memory.block + 1) } : Program Unit (List Int64))).block
  let refused {α : Type} : Except (List String) α → Bool
    | .error problems => !problems.isEmpty
    | .ok _ => false
  return [
    ("memory store: a program's call commits, a query reads it, and a call that aborts fails",
      added == .committed 1 && read == .committed 1 && aborted == .failed (.aborted "no")),
    ("memory store: a program started again on the same store reads what was committed",
      again == some (.committed 1)),
    ("memory store: a table the store holds with another column, or another key, is refused, as on PostgreSQL",
      refused refusedWider && refused refusedKey),
    ("memory store: a refused program leaves the store as it was: its new table is not taken, the rows are kept",
      refused refusedOne && kept == .committed 1 && flagsFresh),
    ("memory store: a table of a new name is taken, and one held with the same columns and key is taken whatever its indexes",
      flagsFresh && indexed),
    ("memory store: an operation on a table the store does not hold fails, and makes no table",
      (strayed matches some (.failed (.aborted _))) && afterStray == some (.committed 0)),
    ("memory store: a program whose calls take more ids than a block is refused", refused tooMany),
    ("memory store: a call whose moment cannot be read is answered unavailable and changes nothing",
      unread == some (.failed .unavailable) && afterUnread == some (.committed 0)),
    ("memory store: its lifetime is the process, which the server says at the start",
      Db.Store.lifetime store == .process && (Db.Store.lifetime store).notice.isSome) ]

def ids : IO (List (String × Bool)) := do
  let giving : Program Unit (List Int64) := { schema := [], handler := LanesTests.Memory.giving 2 }
  let first ← call (← Memory.Database.new (begin := some at0)) giving ()
  let late ← call (← Memory.Database.new (begin := some ⟨Memory.begin_max - 1, by decide⟩)) giving ()
  let drawn ← (List.range 4).mapM fun _ => do return (← call (← Memory.Database.new) giving ())
  let firsts := drawn.filterMap fun
    | some (.committed (id :: _)) => some id
    | _ => none
  return [
    ("memory store: calls are numbered from the beginning given",
      first == some (.committed [Int64.ofNat (Memory.first 0), Int64.ofNat (Memory.first 0 + 1)])),
    ("memory store: a store that begins as late as it may gives ids exact as JSON numbers",
      match late with
      | some (.committed l) => l.all fun id => 0 < id && id < 9007199254740992
      | _ => false),
    ("memory store: stores drawn at random begin apart, below the last beginning",
      firsts.length == 4 && firsts.eraseDups.length == 4
        && firsts.all fun id => 0 < id && id.toNatClampNeg < Memory.first Memory.begin_max) ]

def served : IO (List (String × Bool)) := do
  let counts ← Counts.new
  let store ← Memory.Database.new (begin := some at0) (counts := some counts)
  let .ok started ← (Http.start store program).block
    | return [("memory store: the program starts", false)]
  let family (name : String) : Metrics.Family := { name, help := name, series := .gauge [([], 1)] }
  let loops ← Http.serve (.router started router (opts := { metrics := pure [family "test_extra"] }))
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
  let offloaded ← Http.serve
    (.router { started with loops := .error "the test asks for offload threads" } router)
    { port := 0, cores := 1 }
  let onThreads := offloaded.port
  let addedOnThreads ← get onThreads "add"
  let tally := (← counts.read).get "add"
  offloaded.stop.block
  -- A driver of the test's: a call reaches it, and not the store's calls.
  let viaDriver ← IO.mkRef 0
  let recording : Cores.Backend _ _ := fun seat => return {
    call := fun c => do
      viaDriver.modify (· + 1)
      seat.reply { id := c.id, result := .unknown }
    ready := fun _ _ => pure ()
    tick := pure ()
    wakeAt := pure none
    stop := pure () }
  let driven ← Http.serve (.router { started with loops := .ok { backend := recording } } router)
    { port := 0, cores := 1 }
  let onDriver := driven.port
  discard <| get onDriver "add"
  driven.stop.block
  let throughDriver := (← viaDriver.get) == 1 && driven.offloaded.isNone
    && ((← counts.read).get "add").calls == tally.calls
  return [
    ("memory store: a program whose store gives a driver is served by it, not on offload threads",
      throughDriver),
    ("memory store: served on loops, a core each",
      loops.cores == 2 && loops.offloaded.isNone && addedOnLoops == (200, "1") && readOnLoops == (200, "1")),
    ("memory store: the metrics page shows the configuration's families, the store's counts, then "
        ++ "the application's", ordered),
    ("memory store: its calls served on offload threads are calls of the same store",
      offloaded.cores == 1 && offloaded.offloaded.isSome && addedOnThreads == (200, "2")),
    ("memory store: its counts are every core's and every offloaded call's",
      tally.calls == 2 && tally.attempts == 2 && tally.committed == 2) ]

lanes_data structure MemDbmRow where
  name : String
  value : Int64
  deriving DecidableEq, Repr
  table mem_dbm_rows key name

lanes_data schema MemDbmSchema where
  rows : String => MemDbmRow := mem_dbm_rows

/-- Regression tests for `Memory.lean`'s `Tally.attempted` accounting, single-pass
`stepWithChanges` (no double write-txn execution), and typed `DbM` + `MigrationOp` execution. -/
def tallyAndSinglePass : IO (List (String × Bool)) := do
  -- 1. Tally.attempted recorded on commit, abort, query, and watch; NOT recorded when moment fails
  let countsRef ← Counts.new
  let liveProg : Program Ask Int64 :=
    { program with
      live := fun | .read => true | .add | .fail => false
      liveTables := [counts.table.name] }
  let store ← Memory.Database.new (begin := some at0) (counts := some countsRef)
  let .ok calls ← (Db.Store.start store liveProg).block
    | return [("memory store tally: live program starts", false)]
  let some watch := calls.watch
    | return [("memory store tally: live program has watch", false)]
  let rAdd ← (calls.call .add).block
  let rFail ← (calls.call .fail).block
  let rRead ← (calls.call .read).block
  let rWatch ← (watch .read).block
  let tAdd := (← countsRef.read).get "add"
  let tOther := (← countsRef.read).get "other"
  -- Moment failure: called == 1, attempts == 0, unavailable == 1
  let badCounts ← Counts.new
  let badStore ← Memory.Database.new (begin := some at0)
    (moment := throw (IO.userError "clock down")) (counts := some badCounts)
  let .ok badCalls ← (Db.Store.start badStore program).block
    | return [("memory store tally: bad moment store starts", false)]
  let rBad ← (badCalls.call .add).block
  let tBad := (← badCounts.read).get "add"
  -- 2. Single-pass stepWithChanges agrees identically with Held.call + Memory.changes
  let (_, held0) := Memory.Held.declare [counts.table] { state := { db := {}, next := 0 } }
  let mom : Moment := { now_ms := 1000, seed := 9 }
  let fits : program.handler.ids ≤ Memory.block := by decide
  let (r1, h1) := Memory.Held.call program.handler fits program.queries mom .add held0 program.ordered
  let cs1 := Memory.changes program.handler program.queries mom .add held0.state r1 program.ordered
  let (r2, h2, cs2) := Memory.stepWithChanges program.handler fits program.queries mom .add held0 program.ordered true
  let (rf1, hf1) := Memory.Held.call program.handler fits program.queries mom .fail h1 program.ordered
  let csF1 := Memory.changes program.handler program.queries mom .fail h1.state rf1 program.ordered
  let (rf2, hf2, csF2) := Memory.stepWithChanges program.handler fits program.queries mom .fail h2 program.ordered true
  -- 3. Typed DbM + Migration.ofOps + Tally.attempted on Memory.Database
  let mig := Migration.ofOps "0001_rows" [.createTable mem_dbm_rows.table]
  let dbmCounts ← Counts.new
  let dbmStore ← Memory.Database.new (begin := some at0) (counts := some dbmCounts) (migrations := [mig])
  let insRes ← dbmStore.runTxn
    (MemDbmSchema.rowsRef.insert (E := String) { name := "k", value := 7 })
    "ins" [mem_dbm_rows.table.name]
  let getRes ← dbmStore.runQuery
    (MemDbmSchema.rowsRef.get (E := String) "k") "get"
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
  let tIns := (← dbmCounts.read).get "ins"
  let tGet := (← dbmCounts.read).get "get"
  return [
    ("memory store: Tally.attempted counts every attempted call and watch (commit, abort, query)",
      rAdd == .committed 1 && rFail == .failed (.aborted "no")
        && rRead == .committed 1 && (rWatch matches .committed (1, _, _))
        && tAdd.calls == 1 && tAdd.attempts == 1 && tAdd.committed == 1
        && tOther.calls == 3 && tOther.attempts == 3 && tOther.aborted == 1 && tOther.committed == 2),
    ("memory store: Tally.attempted does not increment when reading moment fails before attempt",
      rBad == .failed .unavailable && tBad.calls == 1 && tBad.attempts == 0 && tBad.unavailable == 1),
    ("memory store: single-pass stepWithChanges matches Held.call and Memory.changes identically",
      r1 == r2 && h1.state.db == h2.state.db && h1.state.next == h2.state.next && cs1 == cs2 && !cs2.isEmpty
        && rf1 == rf2 && hf1.state.db == hf2.state.db && csF1 == csF2 && csF2.isEmpty),
    ("memory store: typed DbM runTxn/runQuery/runRawQuery with Migration.ofOps executes and records Tally.attempted",
      insRes == .ok true && getRes == .ok (some { name := "k", value := 7 })
        && rawRes == .ok (some 7)
        && tIns.calls == 1 && tIns.attempts == 1 && tIns.committed == 1
        && tGet.calls == 1 && tGet.attempts == 1 && tGet.committed == 1) ]

def live : IO (List (String × Bool)) :=
  return (← tables) ++ (← ids) ++ (← served) ++ (← tallyAndSinglePass)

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
    ("store lifetime: a store whose lifetime is the process says so at the start, and a durable one says nothing",
      (Lifetime.process.notice.any fun n => (n.splitOn "until this process ends").length > 1)
        && Lifetime.durable.notice == none) ]

end LanesTests.MemoryStore
