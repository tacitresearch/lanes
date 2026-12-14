import Lanes
import Lanes.Testing
import Counter.Migrations
import Counter.Model
import Lanes.Services.Postgres
import Lanes.Services.Postgres.Testing
import Lanes.Services.Sqlite

/-!
`lake test`: the model check of `Counter.service`, typed `Find.Db` counterexample search, pure
`Loopback` tests, proof & axiom gate build, and live HTTP tests on real `Site.serve` against Memory, SQLite, and
PostgreSQL (including 2-instance stateless live query invalidation when `LANES_POSTGRES` is set).
-/

open Lanes Counter Std.Async
open Lanes.Testing (text shows page)

def config : Config := { limit := 2 }

def testOrigin : String := "http://127.0.0.1"

def sharedLiveKey : ByteArray := "counter-shared-live-key-thirty-two-bytes!".toUTF8

/-- `GET /`, the page, its count in its live region. -/
def getHome : Http.Request := Web.Routes.home.request () ()

/-- `POST /increment` from `origin`, the page's own unless given. -/
def postIncrement (origin := testOrigin) : Http.Request :=
  Web.Routes.increment.request () () [("origin", origin)]

/-- `GET /metrics`, the operator's counters: not a route of the application's router. -/
def getMetrics : Http.Request := { method := .get, path := ["metrics"] }

/-! ## Typed counterexample search (`Find.Db`) -/

def candidateRows : List (String × Count) :=
  let names := [mainKey, "other"]
  let vals : List Int64 := [-1, 0, 1, 2, 3]
  names.flatMap fun n => vals.map fun v => (n, { name := n, value := v })

def candidateDbs : List CounterDb :=
  (Find.Db.tableMaps candidateRows 2).map fun m => { counts := m }

def searches : List Find.Search :=
  let problem : Find.Db.Problem CounterDb Unit Count CounterError := {
    handler := fun _ () => (cmdHandler config).run .increment
    invariants := [within config]
    dbs := candidateDbs
    requests := [()]
    kinds := ["increment"]
    kind := fun () => "increment"
    showState := fun db => db.counts.entries.map fun (k, c) => s!"{k} = {c.value}"
  }
  [problem.toSearch "every command keeps every count within the limit"]

/-! ## The service model (`Check.Service.model`): requests through `Web.router`, with faults -/

instance : DecidableEq State := Check.Service.instDecidableEqState
instance : BEq State := instBEqOfDecidableEq

def modelCheck : Testing.Result :=
  let origins := List.replicate 3 testOrigin ++ ["https://evil.example"]
  let requests := Web.Routes.increment.requests [()] [()] (origins.map fun o => [("origin", o)])
    ++ Web.Routes.home.requests [()] [()]
  let faults : Check.Service.Faults := { crashes := 1, storeFails := 1, storeUnknowns := 1 }
  let report := Check.search (Check.Service.model (service config testOrigin requests faults))
    (properties config) { states_max := 250000 } Check.Service.Label.kind
  .check "counter in the service model: no request takes the count past the limit, with a crash \
    and calls to the store failed and not answered" report (report.render (fun _ => "") reprStr)

/-! ## Pure `Loopback` front-end tests -/

open Http.Loopback (fetch peek) in
def loopback : List (String × Bool) :=
  let origin := "http://127.0.0.1:8080"
  let lb := Http.Loopback.ofSchema (Web.router origin) (cmdHandler config).run CounterDb.empty
  lb.session do
    let home ← fetch getHome
    let r1 ← fetch (postIncrement origin).fromHtmx
    let crossOrigin ← fetch (postIncrement "https://evil.example")
    let crossSite ← fetch (Web.Routes.increment.request () () [("sec-fetch-site", "cross-site")])
    let noOrigin ← fetch (Web.Routes.increment.request () ())
    let wrongMethod ← fetch { postIncrement origin with method := .delete }
    let r2 ← fetch (postIncrement origin)
    let afterForm ← peek fun lb => (lb.send getHome).2
    let r3 ← fetch (postIncrement origin)
    let htmxAtLimit ← peek fun lb => (lb.send (postIncrement origin).fromHtmx).2
    let after ← fetch { getHome with query := [("tab", "2")] }
    let htmx ← fetch Hx.script.request
    let missing ← fetch { method := .get, path := ["missing"] }
    return [ ("counter: GET / renders Count: 0 in a live region on the page itself, its script, and default security headers",
        home.status == 200
          && page home (fun p =>
            (p.byId Web.countId).any (fun region =>
              region.attr? "data-lanes-live" == some (Web.Routes.home.link ())
                && (region.attr? "data-lanes-version").isSome && shows region.text "Count: 0")
              && (p.elements "script").any (·.attr? "src" == some Http.Live.scriptAsset.url))
          && home.header? "x-content-type-options" == some "nosniff"
          && home.header? "content-security-policy" == some "frame-ancestors 'none'"),
      ("counter: cross-site or originless POST /increment is refused with 403",
        crossOrigin.status == 403 && crossSite.status == 403 && noOrigin.status == 403),
      ("counter: DELETE /increment returns 405 with Allow header",
        wrongMethod.status == 405 && (wrongMethod.header? "allow").isSome),
      ("counter: the page's form posts to /increment, by htmx where it loads into an element the page has, and the page loads the htmx it serves",
        page home (fun p =>
            (p.formFor? Web.Routes.increment ()).any (·.has (Hx.request Web.Routes.increment ()
              ++ Hx.target (.id Web.countId) ++ Hx.swap .innerHTML))
              && p.missingTargets.isEmpty
              && (p.elements "script").any (·.attr? "src" == some Hx.script.url))
          && htmx.status == 200 && shows (text htmx) "htmx:configRequest"),
      ("counter: POST /increment renders the htmx fragment, and sends a form post back to the page (303)",
        r1.status == 200 && shows (text r1) "Count: 1" && page r1 (·.elements "html" |>.isEmpty)
          && r2.status == 303 && r2.header? "location" == some "/"
          && r2.header? "vary" == some "HX-Request" && shows (text afterForm) "Count: 2"),
      ("counter: third increment aborts cleanly with 422, the page saying why, and the page, its query string kept in its live region, stays at 2",
        r3.status == 422
          && page r3 (fun p => (p.elements "html").length == 1 && p.missingTargets.isEmpty
            && (p.byId Web.countId).any (shows ·.text "at its limit"))
          && after.status == 200 && shows (text after) "Count: 2"
          && page after (·.byId Web.countId |>.any
            (·.attr? "data-lanes-live" == some s!"{Web.Routes.home.link ()}?tab=2"))
          && htmxAtLimit.status == 422 && shows (text htmxAtLimit) "at its limit"
          && page htmxAtLimit (·.elements "html" |>.isEmpty)),
      ("counter: unknown route returns 404", missing.status == 404),
      ("counter: the pinned migrations make CounterDb.schema",
        Testing.migrationsDeclare migrations CounterDb.schema) ]

/-! ## Live `Site.serve` on Memory -/

def liveTables : List String := (CounterDb.schema.filter (·.live)).map (·.name)
def postgresMigrations : List (String × String) := Db.Migration.postgresFiles migrations
def sqliteMigrations : List (String × String) := Db.Migration.sqliteFiles migrations

def inMemory : IO (List (String × Bool)) := do
  let counts ← Db.Counts.new
  let mem ← Db.Memory.Database.new (counts := some counts) (migrations := migrations)
  let decl ← mem.declareSchema CounterDb.schema
  unless decl matches .ok () do return [("counter: memory schema declared", false)]
  let store := mem.store CounterDb CounterError liveTables
  let liveOpts : Http.Live.Options :=
    { keys := [⟨0, Hmac.Key.of sharedLiveKey⟩], recheck_ms := 600000 }
  let opts : Http.RouterOptions :=
    { live := liveOpts, announcements := some { listen := mem.listen }, metrics := counts.metrics }
  let server : Http.ServerConfig :=
    { port := 0, cores := 1, poll_ms := 20, ops := { metricsPath := some "/metrics" } }
  let running ← App.start (writes config) (Web.router testOrigin) store server (opts := opts)
  let port := running.port
  -- Two-tab test: Tab 1 loads `GET /` with its live region, Tab 2 watches `/_lanes/live`,
  -- Tab 1 clicks `POST /increment` (HX-Request innerHTML swap), and Tab 2 receives `changed`.
  let tab1Home ← Http.Client.fetch port getHome
  let tab1Tok := (tab1Home.header? Http.Live.tokenHeader).getD ""
  let r1Ref ← IO.mkRef (Http.Response.text "" 0)
  let tab2Events ← match ← Testing.Live.subscribe port testOrigin [tab1Tok] with
    | some tab2 => tab2.watch port do r1Ref.set (← Http.Client.fetch port postIncrement.fromHtmx)
    | none => pure []
  let r1 ← r1Ref.get
  let r2 ← Http.Client.fetch port postIncrement
  let r3 ← Http.Client.fetch port postIncrement
  let counted ← Http.Client.fetch port getHome
  let metrics ← Http.Client.fetch port getMetrics
  Lanes.block running.stop
  let liveSurvivesSwap :=
    page tab1Home (fun p =>
        (p.byId Web.countId).any (·.attr? "data-lanes-live" |>.isSome)
          && (p.formFor? Web.Routes.increment ()).any (·.has (Hx.swap .innerHTML)))
      && shows (text r1) "Count: 1" && page r1 (·.byId Web.countId |>.isNone)
      && tab2Events.any (·.event == some "changed")
  let freshMem ← Db.Memory.Database.new (migrations := migrations)
  discard <| freshMem.declareSchema CounterDb.schema
  let fresh ← App.start (writes config) (Web.router testOrigin)
      (freshMem.store CounterDb CounterError liveTables) server
  let lost ← Http.Client.fetch fresh.port getHome
  Lanes.block fresh.stop
  return [
    ("counter: memory Site.serve increments to 2 and aborts third with 422",
      r1.status == 200 && r2.status == 303 && r3.status == 422 && shows (text counted) "Count: 2"),
    ("counter: live region survives HX innerHTML increment swap and pushes to second tab",
      liveSurvivesSwap),
    ("counter: memory /metrics counts store calls",
      shows (text metrics) "lanes_store_calls_ended_total{kind=\"increment\",outcome=\"committed\"} 2\n"
        && shows (text metrics) "lanes_store_calls_ended_total{kind=\"home\",outcome=\"committed\"} 2\n"),
    ("counter: fresh memory store resets to Count: 0", shows (text lost) "Count: 0") ]

/-! ## `Loopback` and the server answer alike -/

def parityRequests : List Http.Request := [
  getHome,
  postIncrement.fromHtmx,
  postIncrement "https://evil.example",
  { postIncrement with method := .delete },
  postIncrement,
  postIncrement,
  { getHome with query := [("tab", "2")] },
  getHome,
  { method := .get, path := ["missing"] } ]

def parity : IO (List (String × Bool)) := do
  -- Its live versions from zero, as `Http.Loopback` numbers them.
  let mem ← Db.Memory.Database.new (migrations := migrations) (liveBase := some 0)
  let .ok () ← mem.declareSchema CounterDb.schema
    | return [("counter: parity schema declared", false)]
  let running ← App.start (writes config) (Web.router testOrigin)
      (mem.store CounterDb CounterError liveTables) { port := 0, cores := 1 }
  let lb := Http.Loopback.ofSchema (Web.router testOrigin) (cmdHandler config).run CounterDb.empty
  let apart ← Testing.parity lb running.port parityRequests
  Lanes.block running.stop
  return [("counter: Loopback and the memory server answer a fixed sequence alike", apart.isEmpty)]

/-! ## Live `Site.serve` on SQLite (with file-backed restart persistence) -/

def onSqlite : IO (List (String × Bool)) := do
  let dir ← IO.FS.createTempDir
  let path := (dir / "counter_sqlite.db").toString
  let cleanup : IO Unit := do
    for p in [path, path ++ "-wal", path ++ "-shm"] do
      if ← System.FilePath.pathExists p then IO.FS.removeFile p
  try
    let sq1 ← Sqlite.Database.open path sqliteMigrations
    let ps1 ← (sq1.prepareSchema CounterDb.schema).block
    unless ps1.isEmpty do
      sq1.close; cleanup
      return [(s!"counter: sqlite prepareSchema: {ps1}", false)]
    let server : Http.ServerConfig := { port := 0, cores := 1, poll_ms := 20 }
    let srv1 ← App.start (writes config) (Web.router testOrigin)
        (sq1.store CounterDb CounterError liveTables) server
    let r1 ← Http.Client.fetch srv1.port postIncrement
    let r2 ← Http.Client.fetch srv1.port postIncrement
    let r3 ← Http.Client.fetch srv1.port postIncrement
    let counted ← Http.Client.fetch srv1.port getHome
    Lanes.block srv1.stop
    sq1.close
    let sq2 ← Sqlite.Database.open path sqliteMigrations
    let ps2 ← (sq2.prepareSchema CounterDb.schema).block
    let srv2 ← App.start (writes config) (Web.router testOrigin)
        (sq2.store CounterDb CounterError liveTables) server
    let kept ← Http.Client.fetch srv2.port getHome
    Lanes.block srv2.stop
    sq2.close
    cleanup
    return [
      ("counter: sqlite Site.serve increments to 2, aborts third with 422, and persists across restart",
        ps2.isEmpty && r1.status == 303 && r2.status == 303 && r3.status == 422
          && shows (text counted) "Count: 2" && shows (text kept) "Count: 2") ]
  catch e =>
    cleanup
    throw e

/-! ## Live `Site.serve` on PostgreSQL + 2-instance stateless live query test -/

def onPostgres : IO (List (String × Bool)) :=
  Postgres.Testing.withServer "counter on PostgreSQL" fun pg => do
    let resetErrs ← (Postgres.Database.once pg (Postgres.reset CounterDb.schema (postgresMigrations.map (·.1)))).block
    unless resetErrs.isEmpty do
      return [(s!"counter: postgres reset failed: {resetErrs}", false)]
    -- Instance A and Instance B: separate pools, separate servers, ZERO shared RAM, sharing only PG + live key.
    let countsA ← Db.Counts.new
    let dbA ← Postgres.Database.open
      { pool := ← Postgres.Pool.new pg, migrations := postgresMigrations
        counts := some countsA, live := { poll_ms := 30 } }
    let prepared ← (dbA.prepareSchema CounterDb.schema liveTables).block
    unless prepared.isEmpty do
      Lanes.block dbA.close
      return [(s!"counter: postgres prepareSchema: {prepared}", false)]
    let dbB ← Postgres.Database.open
      { pool := ← Postgres.Pool.new pg, migrations := postgresMigrations
        live := { poll_ms := 30 } }
    let liveOpts : Http.Live.Options :=
      { keys := [⟨0, Hmac.Key.of sharedLiveKey⟩], recheck_ms := 600000 }
    let serverCfg : Http.ServerConfig :=
      { port := 0, cores := 1, poll_ms := 20, ops := { metricsPath := some "/metrics" } }
    let srvA ← App.start (writes config) (Web.router testOrigin)
        (dbA.store CounterDb CounterError liveTables) serverCfg
        (opts := { live := liveOpts, announcements := some { listen := dbA.listen }, metrics := countsA.metrics })
    let srvB ← App.start (writes config) (Web.router testOrigin)
        (dbB.store CounterDb CounterError liveTables) serverCfg
        (opts := { live := liveOpts, announcements := some { listen := dbB.listen } })
    let (liveOk, inc2, inc3, afterB, metricsText) ←
      try
        let rCountA ← Http.Client.fetch srvA.port getHome
        let watchTok := (rCountA.header? Http.Live.tokenHeader).getD ""
        -- Subscribed on A, watched on B, which shares only the database and the live key.
        let sub ← Testing.Live.subscribe srvA.port testOrigin [watchTok]
        let eventsB ← match sub with
          | some sub => sub.watch srvB.port (discard <| Http.Client.fetch srvA.port postIncrement)
          | none => pure []
        let afterB ← Http.Client.fetch srvB.port getHome
        let inc2 ← Http.Client.fetch srvA.port postIncrement
        let inc3 ← Http.Client.fetch srvA.port postIncrement
        let metrics ← Http.Client.fetch srvA.port getMetrics
        let liveOk := !watchTok.isEmpty && sub.isSome
          && eventsB.any (·.event == some "watching")
          && eventsB.any (·.event == some "changed")
        pure (liveOk, inc2, inc3, afterB, text metrics)
      finally
        Lanes.block srvA.stop
        Lanes.block srvB.stop
        Lanes.block dbA.close
        Lanes.block dbB.close
    -- Restart persistence: a brand-new instance reads Count: 2 from PostgreSQL.
    let dbC ← Postgres.Database.open { pool := ← Postgres.Pool.new pg, migrations := postgresMigrations }
    let srvC ← App.start (writes config) (Web.router testOrigin)
        (dbC.store CounterDb CounterError liveTables) serverCfg
    let kept ←
      try Http.Client.fetch srvC.port getHome
      finally
        Lanes.block srvC.stop
        Lanes.block dbC.close
    return [
      ("counter: 2-instance stateless live query (subscribe on A -> SSE on B -> mutate on A -> B pushes changed)",
        liveOk && shows (text afterB) "Count: 1"),
      ("counter: on PostgreSQL, increments cap at limit 2 and third aborts with 422",
        inc2.status == 303 && inc3.status == 422 && shows (text inc3) "at its limit"),
      ("counter: /metrics counts PostgreSQL store calls",
        shows metricsText "lanes_store_calls_ended_total{kind=\"increment\",outcome=\"committed\"} 2\n"
          && shows metricsText "lanes_store_calls_ended_total{kind=\"home\",outcome=\"committed\"} 1\n"),
      ("counter: restart preserves Count: 2 on PostgreSQL",
        shows (text kept) "Count: 2") ]

def main (args : List String) : IO UInt32 := do
  if let some find := Find.command args searches then return ← find
  Testing.report args
    (modelCheck :: searches.map (·.result)
    ++ [← Testing.build "the proofs and their axiom gate" ["Proofs.Axioms"]]
    ++ Testing.Result.tests (loopback ++ (← inMemory) ++ (← parity) ++ (← onSqlite) ++ (← onPostgres)))
