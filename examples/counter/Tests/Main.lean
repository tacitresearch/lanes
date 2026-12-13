import Lanes
import Lanes.Testing
import Counter.Migrations
import Counter.Model
import Lanes.Services.Postgres
import Lanes.Services.Sqlite

/-!
`lake test`: the model check of `Counter.service`, typed `Find.Db` counterexample search, pure
`Loopback` tests, proof & axiom gate build, and live HTTP tests on real `Site.serve` against Memory, SQLite, and
PostgreSQL (including 2-instance stateless live query invalidation when `LANES_POSTGRES` is set).
-/

open Lanes Counter Std.Async

def config : Config := { limit := 2 }

def testOrigin : String := "http://127.0.0.1"

def sharedLiveKey : ByteArray := "counter-shared-live-key-thirty-two-bytes!".toUTF8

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

def text (r : Http.Response) : String := (String.fromUTF8? r.body).getD ""

def shows (page needle : String) : Bool := (page.splitOn needle).length > 1

def loopback : List (String × Bool) :=
  let origin := "http://127.0.0.1:8080"
  let lb0 := Http.Loopback.ofSchema (Web.router origin) (cmdHandler config).run CounterDb.empty
  let (lb1, home) := lb0.send { method := .get, path := [] }
  let (lb2, r1) := lb1.send {
    method := .post, path := ["increment"]
    headers := [("hx-request", "true"), ("origin", origin)] }
  let (lb3, crossOrigin) := lb2.send {
    method := .post, path := ["increment"]
    headers := [("origin", "https://evil.example")] }
  let (lb4, crossSite) := lb3.send {
    method := .post, path := ["increment"]
    headers := [("sec-fetch-site", "cross-site")] }
  let (lb5, noOrigin) := lb4.send { method := .post, path := ["increment"] }
  let (lb6, wrongMethod) := lb5.send {
    method := .delete, path := ["increment"]
    headers := [("origin", origin)] }
  let (lb7, r2) := lb6.send {
    method := .post, path := ["increment"]
    headers := [("origin", origin)] }
  let (lb8, r3) := lb7.send {
    method := .post, path := ["increment"]
    headers := [("origin", origin)] }
  let (lb9, frag) := lb8.send { method := .get, path := ["count"] }
  let (lb10, htmx) := lb9.send { method := .get, path := ["_lanes", "htmx.js"] }
  let (_, missing) := lb10.send { method := .get, path := ["missing"] }
  [ ("counter: GET / renders Count: 0, live region, and default security headers",
      home.status == 200 && shows (text home) "Count: 0"
        && shows (text home) "data-lanes-live=\"/count\""
        && shows (text home) "/_lanes/live.js"
        && home.header? "x-content-type-options" == some "nosniff"
        && home.header? "content-security-policy" == some "frame-ancestors 'none'"),
    ("counter: cross-site or originless POST /increment is refused with 403",
      crossOrigin.status == 403 && crossSite.status == 403 && noOrigin.status == 403),
    ("counter: DELETE /increment returns 405 with Allow header",
      wrongMethod.status == 405 && (wrongMethod.header? "allow").isSome),
    ("counter: the page's form posts to /increment, by htmx where it loads, and the page loads the htmx it serves",
      shows (text home) ("<form method=\"post\" action=\"/increment\" hx-post=\"/increment\" "
          ++ "hx-target=\"#counter\" hx-swap=\"innerHTML\">")
        && shows (text home) "<script src=\"/_lanes/htmx.js\" defer=\"defer\"></script>"
        && htmx.status == 200 && shows (text htmx) "htmx:configRequest"),
    ("counter: POST /increment renders htmx fragment and full page on form posts",
      r1.status == 200 && shows (text r1) "Count: 1" && !shows (text r1) "<!DOCTYPE html>"
        && r2.status == 200 && shows (text r2) "Count: 2" && shows (text r2) "<!DOCTYPE html>"),
    ("counter: third increment aborts cleanly with 422 and GET /count stays at 2",
      r3.status == 422 && shows (text r3) "at its limit"
        && frag.status == 200 && shows (text frag) "Count: 2"),
    ("counter: unknown route returns 404", missing.status == 404) ]

/-! ## Live HTTP helpers -/

def fetch (port : UInt16) (method : Http.Method) (path : List String)
    (headers : List (String × String) := []) : IO Http.Response :=
  Http.Client.fetch port { method, path, headers }

def postLiveSub (port : UInt16) (req : Http.Live.SubRequest) : IO Http.Response :=
  Http.Client.fetch port {
    method := .post
    path := Http.Live.streamPath
    headers := [("content-type", "application/json"), ("origin", testOrigin)]
    body := req.toJson.compress.toUTF8
  }

def parseSubHandle (r : Http.Response) : String :=
  match (String.fromUTF8? r.body).bind fun s =>
    match Json.parse s with
    | .ok j => (Http.Live.SubResponse.ofJson? j).toOption
    | .error _ => none with
  | some (.subscribed h _ _ _) => h
  | _ => ""

def postgresConfig (spec : String) : IO (Except String Postgres.Client.Config) := do
  let conninfo ←
    if (spec.splitOn "://").length > 1 || (spec.splitOn "=").length > 1 then
      pure spec
    else match spec.splitOn ":" with
      | [host, portText] =>
        let u := (← IO.getEnv "PGUSER").getD "lanes_trust"
        let d := (← IO.getEnv "PGDATABASE").getD "lanes_test"
        pure s!"host={host} port={portText} user={u} dbname={d}"
      | _ =>
        match ← IO.getEnv "DATABASE_URL" with
        | some url =>
          if !url.isEmpty then pure url
          else return .error "LANES_POSTGRES is host:port, a postgresql:// URI, or libpq keyword=value pairs"
        | none => return .error "LANES_POSTGRES is host:port, a postgresql:// URI, or libpq keyword=value pairs"
  try
    return .ok (← Postgres.Client.fromEnv conninfo)
  catch e =>
    return .error (toString e)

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
  let badPg ← postgresConfig "port=notanumber"
  let running ← App.start (spec config) (Web.router testOrigin) store server (opts := opts)
  let port := running.port
  IO.sleep 100
  -- Two-tab test: Tab 1 loads `GET /` with its live region, Tab 2 watches `/_lanes/live`,
  -- Tab 1 clicks `POST /increment` (HX-Request innerHTML swap), and Tab 2 receives `changed`.
  let tab1Home ← fetch port .get []
  let tab1Tok := (tab1Home.header? Http.Live.tokenHeader).getD ""
  let subRes ← postLiveSub port (.create [{ id := 0, token := tab1Tok }])
  let subCookie := ((subRes.header? "set-cookie").getD "").splitOn ";" |>.headD ""
  let subHandle := parseSubHandle subRes
  let r1Ref ← IO.mkRef (Http.Response.text "" 0)
  let wrote ← IO.mkRef false
  let tab2Events ← if subHandle.isEmpty then pure [] else
    Http.Client.events port
      { method := .get, path := Http.Live.streamPath
        query := [("sub", subHandle)]
        headers := [("cookie", subCookie)] }
      (fun es => es.any (·.event == some "changed"))
      (timeout_ms := 5000) (onEvent := fun e => do
        if e.event == some "watching" && !(← wrote.get) then
          wrote.set true
          let r ← fetch port .post ["increment"] [("origin", testOrigin), ("hx-request", "true")]
          r1Ref.set r)
  let r1 ← r1Ref.get
  let r2 ← fetch port .post ["increment"] [("origin", testOrigin)]
  let r3 ← fetch port .post ["increment"] [("origin", testOrigin)]
  let counted ← fetch port .get ["count"]
  let metrics ← fetch port .get ["metrics"]
  Lanes.block running.stop
  let liveSurvivesSwap :=
    shows (text tab1Home) "id=\"counter\"" && shows (text tab1Home) "data-lanes-live="
      && shows (text tab1Home) "hx-swap=\"innerHTML\""
      && shows (text r1) "Count: 1" && !(shows (text r1) "id=\"counter\"")
      && tab2Events.any (·.event == some "changed")
  let other :=
    { CounterDb.countsRef.table with
      columns := CounterDb.countsRef.table.columns ++ [{ name := "extra", ty := .int }] }
  let refused := match ← mem.declareSchema [other] with
    | .ok () => false
    | .error ps => !ps.isEmpty
  let freshMem ← Db.Memory.Database.new (migrations := migrations)
  discard <| freshMem.declareSchema CounterDb.schema
  let fresh ← App.start (spec config) (Web.router testOrigin)
      (freshMem.store CounterDb CounterError liveTables) server
  let lost ← fetch fresh.port .get ["count"]
  Lanes.block fresh.stop
  -- Direct `App.run` tests: `--memory`, `sqlite:`, and error exits.
  let baseEnv (db? : Option Secret := none) : App.EnvConfig :=
    { host := "127.0.0.1", origin := some testOrigin, idle_ms := 10000, drain_ms := 1000,
      database := db?, liveKey := none }
  let originOf (env : App.EnvConfig) (args : List String) : Option String :=
    (App.publicOrigin App.serverConfig env args).toOption
  let appRunMemOk ← IO.mkRef false
  let app : App.Config CounterDb CounterError Cmd :=
    { name := "counter", migrations, spec := spec config, router := Web.router
      env := some (baseEnv none) }
  let memExit ← App.run
    { app with
      waitForStop := some fun srv => do
        IO.sleep 50
        let r ← fetch srv.port .post ["increment"] [("origin", testOrigin)]
        appRunMemOk.set (r.status == 200 && shows (text r) "Count: 1")
        Lanes.block srv.stop }
    ["--memory", "0"]
  let appRunNoStore ← App.run app []
  let appRunBadPort ← App.run app ["--memory", "99999"]
  let appRunExtra ← App.run app ["--memory", "0", "extra"]
  -- The arguments are read before the store is chosen: a bad port ends with 2 where no store would end with 1.
  let appRunBadPortNoStore ← App.run app ["99999"]
  let sqDir ← IO.FS.createTempDir
  let sqPath := (sqDir / "counter_apprun.db").toString
  let appRunSqOk ← IO.mkRef false
  let sqExit ← try
    App.run
      { app with
        stores := [Sqlite.App.store]
        env := some (baseEnv (some (Secret.mk s!"sqlite:{sqPath}")))
        waitForStop := some fun srv => do
          IO.sleep 50
          let r ← fetch srv.port .post ["increment"] [("origin", testOrigin)]
          appRunSqOk.set (r.status == 200 && shows (text r) "Count: 1")
          Lanes.block srv.stop }
      ["0"]
  finally
    for p in [sqPath, sqPath ++ "-wal", sqPath ++ "-shm"] do
      if ← System.FilePath.pathExists p then IO.FS.removeFile p
  return [
    ("counter: App.publicOrigin is the environment's, else follows the port argument, and refuses port 0 and an argument after the port",
      originOf (baseEnv none) ["--memory", "9000"] == some testOrigin
        && originOf { baseEnv none with origin := none } ["--memory", "9000"] == some "http://127.0.0.1:9000"
        && originOf { baseEnv none with origin := none, host := "0.0.0.0" } [] == some "http://localhost:8080"
        && originOf { baseEnv none with origin := none } ["0"] == none
        && originOf { baseEnv none with origin := none, host := "::1" } [] == some "http://[::1]:8080"
        && originOf (baseEnv none) ["99999"] == none
        && originOf { baseEnv none with origin := none, host := "[::1]" } [] == some "http://[::1]:8080"
        && (App.publicOrigin App.serverConfig (baseEnv none) ["8080", "extra"]
          matches .error "unexpected argument 'extra' after the port")
        && (App.publicOrigin App.serverConfig (baseEnv none) ["--memroy", "8080"]
          matches .error "invalid port '--memroy' (must be 0..65535)")),
    ("counter: postgresConfig returns .error on malformed conninfo instead of throwing",
      badPg matches .error _),
    ("counter: App.run serves --memory and sqlite:, and refuses missing store / bad port / an argument after the port",
      memExit == 0 && (← appRunMemOk.get) && sqExit == 0 && (← appRunSqOk.get)
        && appRunNoStore == 1 && appRunBadPort == 2 && appRunExtra == 2
        && appRunBadPortNoStore == 2),
    ("counter: memory Site.serve increments to 2 and aborts third with 422",
      r1.status == 200 && r2.status == 200 && r3.status == 422 && shows (text counted) "Count: 2"),
    ("counter: live region survives HX innerHTML increment swap and pushes to second tab",
      liveSurvivesSwap),
    ("counter: memory /metrics counts store calls",
      shows (text metrics) "lanes_store_calls_ended_total{kind=\"increment\",outcome=\"committed\"} 2\n"
        && shows (text metrics) "lanes_store_calls_ended_total{kind=\"count\",outcome=\"committed\"} 1\n"),
    ("counter: memory refuses a table differing from the declared schema", refused),
    ("counter: fresh memory store resets to Count: 0", shows (text lost) "Count: 0") ]

/-! ## `Loopback` and the server answer alike -/

def parityRequests : List Http.Request := [
  { method := .get, path := [] },
  { method := .post, path := ["increment"], headers := [("hx-request", "true"), ("origin", testOrigin)] },
  { method := .post, path := ["increment"], headers := [("origin", "https://evil.example")] },
  { method := .delete, path := ["increment"], headers := [("origin", testOrigin)] },
  { method := .post, path := ["increment"], headers := [("origin", testOrigin)] },
  { method := .post, path := ["increment"], headers := [("origin", testOrigin)] },
  { method := .get, path := ["count"] },
  { method := .get, path := [] },
  { method := .get, path := ["missing"] } ]

def parity : IO (List (String × Bool)) := do
  let mem ← Db.Memory.Database.new (migrations := migrations)
  let .ok () ← mem.declareSchema CounterDb.schema
    | return [("counter: parity schema declared", false)]
  let running ← App.start (spec config) (Web.router testOrigin)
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
    let srv1 ← App.start (spec config) (Web.router testOrigin)
        (sq1.store CounterDb CounterError liveTables) server
    let r1 ← fetch srv1.port .post ["increment"] [("origin", testOrigin)]
    let r2 ← fetch srv1.port .post ["increment"] [("origin", testOrigin)]
    let r3 ← fetch srv1.port .post ["increment"] [("origin", testOrigin)]
    let counted ← fetch srv1.port .get ["count"]
    Lanes.block srv1.stop
    sq1.close
    let sq2 ← Sqlite.Database.open path sqliteMigrations
    let ps2 ← (sq2.prepareSchema CounterDb.schema).block
    let srv2 ← App.start (spec config) (Web.router testOrigin)
        (sq2.store CounterDb CounterError liveTables) server
    let kept ← fetch srv2.port .get ["count"]
    Lanes.block srv2.stop
    sq2.close
    cleanup
    return [
      ("counter: sqlite Site.serve increments to 2, aborts third with 422, and persists across restart",
        ps2.isEmpty && r1.status == 200 && r2.status == 200 && r3.status == 422
          && shows (text counted) "Count: 2" && shows (text kept) "Count: 2") ]
  catch e =>
    cleanup
    throw e

/-! ## Live `Site.serve` on PostgreSQL + 2-instance stateless live query test -/

def onPostgres : IO (List (String × Bool)) := do
  let some addr ← IO.getEnv "LANES_POSTGRES"
    | return ← Lanes.Testing.skip "counter on PostgreSQL" .postgres
  if addr.isEmpty then return ← Lanes.Testing.skip "counter on PostgreSQL" .postgres
  let .ok pg ← postgresConfig addr
    | return [("LANES_POSTGRES is host:port, URI, or conninfo", false)]
  let resetErrs ← (Postgres.Database.once pg (Postgres.reset CounterDb.schema (postgresMigrations.map (·.1)))).block
  unless resetErrs.isEmpty do
    return [(s!"counter: postgres reset failed: {resetErrs}", false)]
  -- Two instances starting concurrently run schema-generated DDL once and both succeed.
  let starts ← [0, 1].mapM fun _ => IO.asTask do
    let db ← Postgres.Database.open
      { pool := ← Postgres.Pool.new pg, migrations := postgresMigrations }
    let errs ← (db.prepareSchema CounterDb.schema liveTables).block
    Lanes.block db.close
    return errs
  let prepared ← starts.mapM fun t => (IO.wait t : IO _)
  let concurrentOk := prepared.all fun | Except.ok [] => true | _ => false
  -- Instance A and Instance B: separate pools, separate servers, ZERO shared RAM, sharing only PG + live key.
  let countsA ← Db.Counts.new
  let dbA ← Postgres.Database.open
    { pool := ← Postgres.Pool.new pg, migrations := postgresMigrations
      counts := some countsA, live := { poll_ms := 30 } }
  let dbB ← Postgres.Database.open
    { pool := ← Postgres.Pool.new pg, migrations := postgresMigrations
      live := { poll_ms := 30 } }
  let liveOpts : Http.Live.Options :=
    { keys := [⟨0, Hmac.Key.of sharedLiveKey⟩], recheck_ms := 600000 }
  let serverCfg : Http.ServerConfig :=
    { port := 0, cores := 1, poll_ms := 20, ops := { metricsPath := some "/metrics" } }
  let srvA ← App.start (spec config) (Web.router testOrigin)
      (dbA.store CounterDb CounterError liveTables) serverCfg
      (opts := { live := liveOpts, announcements := some { listen := dbA.listen }, metrics := countsA.metrics })
  let srvB ← App.start (spec config) (Web.router testOrigin)
      (dbB.store CounterDb CounterError liveTables) serverCfg
      (opts := { live := liveOpts, announcements := some { listen := dbB.listen } })
  let (liveOk, inc2, inc3, afterB, metricsText) ←
    try
      IO.sleep 300
      let rCountA ← fetch srvA.port .get ["count"]
      let watchTok := (rCountA.header? Http.Live.tokenHeader).getD ""
      let subRes ← postLiveSub srvA.port (.create [{ id := 0, token := watchTok }])
      let setCookie := (subRes.header? "set-cookie").getD ""
      let cookiePair := (setCookie.splitOn ";").headD ""
      let subHandle := parseSubHandle subRes
      let cookieScoped := setCookie.contains s!"{Http.Live.subCookieName}="
        && setCookie.contains "Path=/_lanes/live" && setCookie.contains "HttpOnly"
      let wrote ← IO.mkRef false
      let eventsB ← if subHandle.isEmpty then pure [] else
        Http.Client.events srvB.port
          { method := .get, path := Http.Live.streamPath
            query := [("sub", subHandle)]
            headers := [("cookie", cookiePair)] }
          (fun es => es.any (·.event == some "changed"))
          (timeout_ms := 5000) (onEvent := fun e => do
            if e.event == some "watching" && !(← wrote.get) then
              wrote.set true
              discard <| fetch srvA.port .post ["increment"] [("origin", testOrigin)])
      let afterB ← fetch srvB.port .get ["count"]
      let inc2 ← fetch srvA.port .post ["increment"] [("origin", testOrigin)]
      let inc3 ← fetch srvA.port .post ["increment"] [("origin", testOrigin)]
      let metrics ← fetch srvA.port .get ["metrics"]
      let liveOk := !watchTok.isEmpty && subRes.status == 200 && cookieScoped
        && eventsB.any (·.event == some "watching")
        && eventsB.any (·.event == some "changed")
      pure (liveOk, inc2, inc3, afterB, text metrics)
    finally
      Lanes.block srvA.stop
      Lanes.block srvB.stop
      Lanes.block dbA.close
      Lanes.block dbB.close
  -- Schema drift is refused at startup.
  let other := { counts.table with columns := counts.table.columns ++ [{ name := "extra", ty := .int }] }
  let dbDrift ← Postgres.Database.open { pool := ← Postgres.Pool.new pg, migrations := postgresMigrations }
  let driftErrs ← (dbDrift.prepareSchema [other]).block
  Lanes.block dbDrift.close
  -- Restart persistence: a brand-new instance reads Count: 2 from PostgreSQL.
  let dbC ← Postgres.Database.open { pool := ← Postgres.Pool.new pg, migrations := postgresMigrations }
  let srvC ← App.start (spec config) (Web.router testOrigin)
      (dbC.store CounterDb CounterError liveTables) serverCfg
  let kept ←
    try fetch srvC.port .get ["count"]
    finally
      Lanes.block srvC.stop
      Lanes.block dbC.close
  return [
    ("counter: two instances starting concurrently run schema DDL once and both succeed",
      concurrentOk),
    ("counter: 2-instance stateless live query (subscribe on A -> SSE on B -> mutate on A -> B pushes changed)",
      liveOk && shows (text afterB) "Count: 1"),
    ("counter: on PostgreSQL, increments cap at limit 2 and third aborts with 422",
      inc2.status == 200 && inc3.status == 422 && shows (text inc3) "at its limit"),
    ("counter: /metrics counts PostgreSQL store calls",
      shows metricsText "lanes_store_calls_ended_total{kind=\"increment\",outcome=\"committed\"} 2\n"
        && shows metricsText "lanes_store_calls_ended_total{kind=\"count\",outcome=\"committed\"} 1\n"),
    ("counter: PostgreSQL refuses to start on a table differing from CounterDb.schema",
      !driftErrs.isEmpty),
    ("counter: restart preserves Count: 2 on PostgreSQL",
      shows (text kept) "Count: 2") ]

def main (args : List String) : IO UInt32 := do
  if let some find := Find.command args searches then return ← find
  Testing.report args
    (modelCheck :: searches.map (·.result)
    ++ [← Testing.build "the proofs and their axiom gate" ["Proofs.Axioms"]]
    ++ Testing.Result.tests (loopback ++ (← inMemory) ++ (← parity) ++ (← onSqlite) ++ (← onPostgres)))
