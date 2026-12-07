import Lanes
import Lanes.Testing
import Proofs.Domain
import Lanes.Services.Postgres
import Lanes.Services.Sqlite.IO.Database

/-!
`lake test`: the model check of `Counter.service`, typed `Find.Typed` counterexample search, pure
`EffectRouter.Loopback` tests, proof & axiom gate build, and live HTTP tests on real `App.serveEffect` against Memory, SQLite, and
PostgreSQL (including 2-instance stateless live query invalidation when `LANES_POSTGRES` is set).
-/

open Lanes Counter Std.Async

def config : Config := { limit := 2 }

def testOrigin : String := "http://127.0.0.1"

def sharedLiveKey : ByteArray := "counter-shared-live-key-thirty-two-bytes!".toUTF8

/-! ## Typed counterexample search (`Find.Typed`) -/

def candidateRows : List (String × Count) :=
  let names := [counterName, "other"]
  let vals : List Int64 := [-1, 0, 1, 2, 3]
  names.flatMap fun n => vals.map fun v => (n, { name := n, value := v })

def candidateDbs : List CounterDb :=
  (Find.Typed.tableMaps candidateRows 2).map fun m => { counts := m }

def searches : List Find.Search :=
  let problem : Find.Typed.Problem CounterDb Unit Count CounterError := {
    handler := fun _ () => (cmdHandler config).run .increment
    clauses := [{ name := "every count is within the limit", holds := Within config }]
    dbs := candidateDbs
    requests := [()]
    kinds := ["increment"]
    kind := fun () => "increment"
    showState := fun db => db.counts.entries.map fun (k, c) => s!"{k} = {c.value}"
  }
  [problem.toSearch "every command keeps every count within the limit"]

/-! ## The service model (`Check.Service.model`): requests through `Web.router`, with faults -/

instance : Hashable CounterDb where
  hash db := hash db.counts

instance : DecidableEq State := Check.Service.instDecidableEqState
instance : BEq State := instBEqOfDecidableEq

def increment (origin : String) : Http.Request :=
  { method := .post, path := ["increment"], headers := [("origin", origin)] }

def modelCheck : Testing.Result :=
  let requests := [increment testOrigin, increment testOrigin, increment testOrigin,
    increment "https://evil.example", { method := .get, path := [] }]
  let faults : Check.Service.Faults := { crashes := 1, storeFails := 1, storeUnknowns := 1 }
  let report := Check.search (Check.Service.model (service config testOrigin requests faults))
    (properties config) {} Check.Service.Label.kind
  .check "counter in the service model: no request takes the count past the limit, with a crash \
    and calls to the store failed and not answered" report (report.renderModel (fun _ => "") reprStr)

/-! ## Pure `EffectRouter.Loopback` front-end tests -/

def text (r : Http.Response) : String := (String.fromUTF8? r.body).getD ""

def shows (page needle : String) : Bool := (page.splitOn needle).length > 1

def makeLoopback (cfg : Config) (origin : String) :
    Http.Effect.Loopback CounterQuery Cmd CounterDb Http.Effect.NoExt CounterError where
  router := Web.router origin
  runQuery m db q :=
    match q.runQuery m db with
    | .ok a => .ok a
    | .error e => .aborted e
  runCmd m ids db cmd :=
    match ((cmdHandler cfg).run cmd).run m ids 0 db with
    | .ok res => .ok res
    | .error e => .aborted e
  db := CounterDb.empty

def loopback : List (String × Bool) :=
  let origin := "http://127.0.0.1:8080"
  let lb0 := makeLoopback config origin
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
  let (_, missing) := lb9.send { method := .get, path := ["missing"] }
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
    headers := [("content-type", "application/json")]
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

/-! ## Live `App.serveEffect` on Memory -/

def inMemory : IO (List (String × Bool)) := do
  let counts ← Db.Counts.new
  let mem ← Db.Memory.Database.new (counts := some counts)
  let decl ← mem.declareSchema CounterDb.schema
  unless decl matches .ok () do return [("counter: memory schema declared", false)]
  let backend := (mem.store CounterDb CounterError liveTables).backend (cmdHandler config).run Cmd.kind
  let liveOpts : Http.Live.Options :=
    { keys := [⟨0, Hmac.Key.of sharedLiveKey⟩], recheck_ms := 600000 }
  let opts : Http.EffectOptions :=
    { live := liveOpts, announcements := some { listen := mem.listen }, metrics := counts.metrics }
  let server : Http.ServerConfig :=
    { port := 0, cores := 1, poll_ms := 20, ops := { metricsPath := some "/metrics" } }
  let missingOrigin ← Web.start backend server
  let badPg ← postgresConfig "port=notanumber"
  let .ok running ← Web.start backend server (origin := some testOrigin) (opts := opts)
    | return [("counter: memory server starts", false)]
  let port := running.port
  IO.sleep 100
  let r1 ← fetch port .post ["increment"] [("origin", testOrigin)]
  let r2 ← fetch port .post ["increment"] [("origin", testOrigin)]
  let r3 ← fetch port .post ["increment"] [("origin", testOrigin)]
  let counted ← fetch port .get ["count"]
  let metrics ← fetch port .get ["metrics"]
  Lanes.block running.stop
  let other :=
    { CounterDb.countsRef.table with
      columns := CounterDb.countsRef.table.columns ++ [{ name := "extra", ty := .int }] }
  let refused := match ← mem.declareSchema [other] with
    | .ok () => false
    | .error ps => !ps.isEmpty
  let freshMem ← Db.Memory.Database.new
  discard <| freshMem.declareSchema CounterDb.schema
  let .ok fresh ← Web.start ((freshMem.store CounterDb CounterError liveTables).backend (cmdHandler config).run Cmd.kind)
      server (origin := some testOrigin)
    | return [("counter: fresh memory server starts", false)]
  let lost ← fetch fresh.port .get ["count"]
  Lanes.block fresh.stop
  return [
    ("counter: Web.start refuses ephemeral port 0 without an explicit origin",
      missingOrigin matches .error _
        && (Web.defaultOrigin { host := "127.0.0.1", port := 8080 } none matches .ok "http://127.0.0.1:8080")),
    ("counter: postgresConfig returns .error on malformed conninfo instead of throwing",
      badPg matches .error _),
    ("counter: memory App.serveEffect increments to 2 and aborts third with 422",
      r1.status == 200 && r2.status == 200 && r3.status == 422 && shows (text counted) "Count: 2"),
    ("counter: memory /metrics counts store calls",
      shows (text metrics) "lanes_store_calls_ended_total{kind=\"increment\",outcome=\"committed\"} 2\n"),
    ("counter: memory refuses a table differing from the declared schema", refused),
    ("counter: fresh memory store resets to Count: 0", shows (text lost) "Count: 0") ]

/-! ## Live `App.serveEffect` on SQLite (with file-backed restart persistence) -/

def onSqlite : IO (List (String × Bool)) := do
  let suffix ← Random.randomUInt64
  let path := s!"/tmp/counter_sqlite_{suffix}.db"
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
    let .ok srv1 ← Web.start ((sq1.store CounterDb CounterError liveTables).backend (cmdHandler config).run Cmd.kind)
        server (origin := some testOrigin)
      | do sq1.close; cleanup; return [("counter: sqlite server starts", false)]
    let r1 ← fetch srv1.port .post ["increment"] [("origin", testOrigin)]
    let r2 ← fetch srv1.port .post ["increment"] [("origin", testOrigin)]
    let r3 ← fetch srv1.port .post ["increment"] [("origin", testOrigin)]
    let counted ← fetch srv1.port .get ["count"]
    Lanes.block srv1.stop
    sq1.close
    let sq2 ← Sqlite.Database.open path sqliteMigrations
    let ps2 ← (sq2.prepareSchema CounterDb.schema).block
    let .ok srv2 ← Web.start ((sq2.store CounterDb CounterError liveTables).backend (cmdHandler config).run Cmd.kind)
        server (origin := some testOrigin)
      | do sq2.close; cleanup; return [("counter: sqlite restart server starts", false)]
    let kept ← fetch srv2.port .get ["count"]
    Lanes.block srv2.stop
    sq2.close
    cleanup
    return [
      ("counter: sqlite App.serveEffect increments to 2, aborts third with 422, and persists across restart",
        ps2.isEmpty && r1.status == 200 && r2.status == 200 && r3.status == 422
          && shows (text counted) "Count: 2" && shows (text kept) "Count: 2") ]
  catch e =>
    cleanup
    throw e

/-! ## Live `App.serveEffect` on PostgreSQL + 2-instance stateless live query test -/

def onPostgres : IO (List (String × Bool)) := do
  let some spec ← IO.getEnv "LANES_POSTGRES"
    | return ← Lanes.Testing.skip "counter on PostgreSQL" .postgres
  if spec.isEmpty then return ← Lanes.Testing.skip "counter on PostgreSQL" .postgres
  let .ok pg ← postgresConfig spec
    | return [("LANES_POSTGRES is host:port, URI, or conninfo", false)]
  let resetErrs ← (Postgres.Typed.reset pg CounterDb.schema (postgresMigrations.map (·.1))).block
  unless resetErrs.isEmpty do
    return [(s!"counter: postgres reset failed: {resetErrs}", false)]
  -- Two instances starting concurrently run schema-generated DDL once and both succeed.
  let starts ← [0, 1].mapM fun _ => IO.asTask do
    let db : Postgres.Database :=
      { pool := ← Postgres.Pool.new pg, migrations := postgresMigrations }
    let errs ← (db.prepareSchema CounterDb.schema liveTables).block
    Lanes.block db.close
    return errs
  let prepared ← starts.mapM fun t => (IO.wait t : IO _)
  let concurrentOk := prepared.all fun | Except.ok [] => true | _ => false
  -- Instance A and Instance B: separate pools, separate servers, ZERO shared RAM, sharing only PG + live key.
  let countsA ← Db.Counts.new
  let dbA : Postgres.Database :=
    { pool := ← Postgres.Pool.new pg, migrations := postgresMigrations
      counts := some countsA, live := { poll_ms := 30 } }
  let dbB : Postgres.Database :=
    { pool := ← Postgres.Pool.new pg, migrations := postgresMigrations
      live := { poll_ms := 30 } }
  let liveOpts : Http.Live.Options :=
    { keys := [⟨0, Hmac.Key.of sharedLiveKey⟩], recheck_ms := 600000 }
  let serverCfg : Http.ServerConfig :=
    { port := 0, cores := 1, poll_ms := 20, ops := { metricsPath := some "/metrics" } }
  let .ok srvA ← Web.start ((dbA.store CounterDb CounterError liveTables).backend (cmdHandler config).run Cmd.kind)
      serverCfg (origin := some testOrigin)
      (opts := { live := liveOpts, announcements := some { listen := dbA.listen }, metrics := countsA.metrics })
    | do Lanes.block dbA.close; Lanes.block dbB.close; return [("counter: instance A starts", false)]
  let .ok srvB ← Web.start ((dbB.store CounterDb CounterError liveTables).backend (cmdHandler config).run Cmd.kind)
      serverCfg (origin := some testOrigin)
      (opts := { live := liveOpts, announcements := some { listen := dbB.listen } })
    | do
      Lanes.block srvA.stop; Lanes.block dbA.close; Lanes.block dbB.close
      return [("counter: instance B starts", false)]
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
  let dbDrift : Postgres.Database := { pool := ← Postgres.Pool.new pg, migrations := postgresMigrations }
  let driftErrs ← (dbDrift.prepareSchema [other]).block
  Lanes.block dbDrift.close
  -- Restart persistence: a brand-new instance reads Count: 2 from PostgreSQL.
  let dbC : Postgres.Database := { pool := ← Postgres.Pool.new pg, migrations := postgresMigrations }
  let .ok srvC ← Web.start ((dbC.store CounterDb CounterError liveTables).backend (cmdHandler config).run Cmd.kind)
      serverCfg (origin := some testOrigin)
    | do Lanes.block dbC.close; return [("counter: restart instance C starts", false)]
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
      shows metricsText "lanes_store_calls_ended_total{kind=\"increment\",outcome=\"committed\"} 2\n"),
    ("counter: PostgreSQL refuses to start on a table differing from CounterDb.schema",
      !driftErrs.isEmpty),
    ("counter: restart preserves Count: 2 on PostgreSQL",
      shows (text kept) "Count: 2") ]

def main (args : List String) : IO UInt32 := do
  if let some find := Find.command args searches then return ← find
  Testing.report args
    (modelCheck :: searches.map (·.result)
    ++ [← Testing.build "the proofs and their axiom gate" ["Proofs.Axioms"]]
    ++ Testing.Result.tests (loopback ++ (← inMemory) ++ (← onSqlite) ++ (← onPostgres)))
