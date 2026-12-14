import Lanes
import Lanes.Testing
import Counter.Serve
import Tests.Service
import Lanes.Services.Postgres
import Lanes.Services.Postgres.Testing
import Lanes.Services.Sqlite

/-!
`lake test`: the proofs and their axiom gate built, the router in `Loopback`, the same requests to
a server answered alike, the server on memory, SQLite and PostgreSQL (two instances sharing a live
query, when `LANES_POSTGRES` is set), then the model check and the counterexample search
(`Tests/Service.lean`).
-/

open Lanes Counter Counter.ServiceTests Std.Async
open Lanes.Testing (text shows page)

/-- The shared live key of the servers that share live queries. -/
def sharedLiveKey : ByteArray := "counter-shared-live-key-thirty-two-bytes!".toUTF8

/-- A server on a port of its own, with `/metrics`. -/
def server : Http.ServerConfig :=
  { port := 0, cores := 1, poll_ms := 20, ops := { metricsPath := some "/metrics" } }

/-- `Web.router` served from `store` on `server`; ready once it returns. -/
def serve (store : Db.Store CounterDb CounterError) (opts : Http.RouterOptions := {}) :
    IO Http.Running :=
  App.start (writes config) (Web.router testOrigin) store server (opts := opts)

/-- The options of a server whose live queries are signed with `sharedLiveKey`, told of commits
by `announcements`, and counting into `metrics`. -/
def liveOptions (announcements : Db.Announcements)
    (metrics : BaseIO (List Metrics.Family) := pure []) : Http.RouterOptions :=
  { live := { keys := [⟨0, Hmac.Key.of sharedLiveKey⟩], recheck_ms := 600000 }
    announcements := some announcements, metrics }

/-- `GET /`, the page, its count in its live region. -/
def getHome : Http.Request := Web.Routes.home.request () ()

/-- `POST /increment` from `origin`, the page's own unless given. -/
def postIncrement (origin := testOrigin) : Http.Request :=
  Web.Routes.increment.request () () [("origin", origin)]

/-- `GET` of the server's `/metrics`, the operator's metrics: not a route of the router. -/
def getMetrics : Http.Request :=
  { method := .get, path := (server.ops.metricsPath.map Testing.segments).getD [] }

/-- A path no route serves. -/
def getMissing : Http.Request := { method := .get, path := ["missing"] }

/-! ## The router in `Loopback` -/

open Http.Loopback (fetch peek) in
/-- The router in `Loopback`, from the empty database: the page, an increment by htmx and by a
form, the refusals (another origin, a wrong method, the limit), and a path no route serves. -/
def loopback : List (String × Bool) :=
  let lb := Http.Loopback.ofSchema (Web.router testOrigin) (cmdHandler config).run CounterDb.empty
  lb.session do
    let home ← fetch getHome
    let r1 ← fetch postIncrement.fromHtmx
    let crossOrigin ← fetch (postIncrement "https://evil.example")
    let crossSite ← fetch (Web.Routes.increment.request () () [("sec-fetch-site", "cross-site")])
    let noOrigin ← fetch (Web.Routes.increment.request () ())
    let wrongMethod ← fetch { postIncrement with method := .delete }
    let r2 ← fetch postIncrement
    let afterForm ← peek fun lb => (lb.send getHome).2
    let r3 ← fetch postIncrement
    let htmxAtLimit ← peek fun lb => (lb.send postIncrement.fromHtmx).2
    let after ← fetch { getHome with query := [("tab", "2")] }
    let htmx ← fetch Hx.script.request
    let missing ← fetch getMissing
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
            && (p.byId Web.countId).any (shows ·.text "at its limit (2)"))
          && after.status == 200 && shows (text after) "Count: 2"
          && page after (·.byId Web.countId |>.any
            (·.attr? "data-lanes-live" == some s!"{Web.Routes.home.link ()}?tab=2"))
          && htmxAtLimit.status == 422 && shows (text htmxAtLimit) "at its limit (2)"
          && page htmxAtLimit (·.elements "html" |>.isEmpty)),
      ("counter: unknown route returns 404", missing.status == 404),
      ("counter: the pinned migrations make CounterDb.schema",
        Testing.migrationsDeclare migrations CounterDb.schema) ]

/-! ## `Loopback` and the server answer alike -/

/-- The requests `parity` sends to both. -/
def parityRequests : List Http.Request := [
  getHome,
  postIncrement.fromHtmx,
  postIncrement "https://evil.example",
  { postIncrement with method := .delete },
  postIncrement,
  postIncrement,
  { getHome with query := [("tab", "2")] },
  getHome,
  getMissing ]

/-- `Loopback` and a server on memory answer `parityRequests` alike (`Testing.parity`). -/
def parity : IO (List (String × Bool)) := do
  -- Its live versions from zero, as `Http.Loopback` numbers them.
  let mem ← Db.Memory.Database.new (migrations := migrations) (liveBase := some 0)
  let .ok () ← mem.declareSchema CounterDb.schema
    | return [("counter: parity schema declared", false)]
  let running ← serve (mem.store CounterDb CounterError CounterDb.schema.liveTables)
  let lb := Http.Loopback.ofSchema (Web.router testOrigin) (cmdHandler config).run CounterDb.empty
  let apart ← try Testing.parity lb running.port parityRequests finally Lanes.block running.stop
  return [("counter: Loopback and the memory server answer a fixed sequence alike", apart.isEmpty)]

/-! ## The server on memory -/

/-- The server on memory: increments to the limit, a second tab told of a change, `/metrics`, and
a fresh store from zero. -/
def inMemory : IO (List (String × Bool)) := do
  let calls ← Db.Counts.new
  let mem ← Db.Memory.Database.new (counts := some calls) (migrations := migrations)
  let .ok () ← mem.declareSchema CounterDb.schema
    | return [("counter: memory schema declared", false)]
  let running ← serve (mem.store CounterDb CounterError CounterDb.schema.liveTables)
    (liveOptions { listen := mem.listen } calls.metrics)
  let port := running.port
  let (tab1Home, r1, tab2Events, r2, r3, counted, metrics) ← try
    -- Two tabs: tab 1 loads `GET /` with its live region, tab 2 watches `/_lanes/live`, tab 1
    -- posts `POST /increment` by htmx (an innerHTML swap), and tab 2 is told `changed`.
    let tab1Home ← Http.Client.fetch port getHome
    let tab1Tok := (tab1Home.header? Http.Live.tokenHeader).getD ""
    let r1 ← IO.mkRef (none : Option Http.Response)
    let tab2Events ← match ← Testing.Live.subscribe port testOrigin [tab1Tok] with
      | some tab2 => tab2.watch port do r1.set (some (← Http.Client.fetch port postIncrement.fromHtmx))
      | none => pure []
    let r1 ← r1.get
    let r2 ← Http.Client.fetch port postIncrement
    let r3 ← Http.Client.fetch port postIncrement
    let counted ← Http.Client.fetch port getHome
    let metrics ← Http.Client.fetch port getMetrics
    pure (tab1Home, r1, tab2Events, r2, r3, counted, metrics)
  finally Lanes.block running.stop
  let fresh ← Db.Memory.Database.new (migrations := migrations)
  let .ok () ← fresh.declareSchema CounterDb.schema
    | return [("counter: fresh memory schema declared", false)]
  let restarted ← serve (fresh.store CounterDb CounterError CounterDb.schema.liveTables)
  let lost ← try Http.Client.fetch restarted.port getHome finally Lanes.block restarted.stop
  return [
    ("counter: memory server increments to 2 and aborts the third with 422",
      (r1.map (·.status)) == some 200 && r2.status == 303 && r3.status == 422
        && shows (text counted) "Count: 2"),
    ("counter: the live region survives the htmx innerHTML swap and pushes to a second tab",
      page tab1Home (fun p =>
          (p.byId Web.countId).any (·.attr? "data-lanes-live" |>.isSome)
            && (p.formFor? Web.Routes.increment ()).any (·.has (Hx.swap .innerHTML)))
        && (r1.map fun r => shows (text r) "Count: 1" && page r (·.byId Web.countId |>.isNone)) == some true
        && tab2Events.any (·.event == some "changed")),
    ("counter: memory /metrics counts store calls",
      shows (text metrics) "lanes_store_calls_ended_total{kind=\"increment\",outcome=\"committed\"} 2\n"
        && shows (text metrics) "lanes_store_calls_ended_total{kind=\"home\",outcome=\"committed\"} 2\n"),
    ("counter: a fresh memory store starts at Count: 0", shows (text lost) "Count: 0") ]

/-! ## The server on SQLite, and again on the same file -/

/-- The server on SQLite, and again on the same file, which keeps the count. -/
def onSqlite : IO (List (String × Bool)) := do
  let dir ← IO.FS.createTempDir
  let path := (dir / "counter_sqlite.db").toString
  try
    let sq1 ← Sqlite.Database.open path (Db.Migration.sqliteFiles migrations)
    let (ps1, r1, r2, r3, counted) ← try
      let ps1 ← (sq1.prepareSchema CounterDb.schema).block
      let srv1 ← serve (sq1.store CounterDb CounterError CounterDb.schema.liveTables)
      try
        pure (ps1, ← Http.Client.fetch srv1.port postIncrement,
          ← Http.Client.fetch srv1.port postIncrement, ← Http.Client.fetch srv1.port postIncrement,
          ← Http.Client.fetch srv1.port getHome)
      finally Lanes.block srv1.stop
    finally sq1.close
    let sq2 ← Sqlite.Database.open path (Db.Migration.sqliteFiles migrations)
    let (ps2, kept) ← try
      let ps2 ← (sq2.prepareSchema CounterDb.schema).block
      let srv2 ← serve (sq2.store CounterDb CounterError CounterDb.schema.liveTables)
      try pure (ps2, ← Http.Client.fetch srv2.port getHome)
      finally Lanes.block srv2.stop
    finally sq2.close
    return [
      ("counter: sqlite server increments to 2, aborts the third with 422, and keeps the count across a restart",
        ps1.isEmpty && ps2.isEmpty && r1.status == 303 && r2.status == 303 && r3.status == 422
          && shows (text counted) "Count: 2" && shows (text kept) "Count: 2") ]
  finally
    IO.FS.removeDirAll dir

/-! ## The server on PostgreSQL: two instances sharing a live query -/

/-- What `onPostgres` asks of instances A and B, which share only the database and the live key:
a page on A, a subscription made on A and watched on B while A increments, the page on B, two more
increments on A, and A's metrics. -/
def twoInstances (srvA srvB : Http.Running) :
    IO (Bool × Http.Response × Http.Response × Http.Response × String) := do
  let rCountA ← Http.Client.fetch srvA.port getHome
  let watchTok := (rCountA.header? Http.Live.tokenHeader).getD ""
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
  return (liveOk, inc2, inc3, afterB, text metrics)

/-- The server on PostgreSQL: two instances sharing a live query, the limit, `/metrics`, and the
count kept across a restart. Each database and server is closed by the `finally` of the `try` it
is opened in front of. -/
def onPostgres : IO (List (String × Bool)) :=
  Postgres.Testing.withServer "counter on PostgreSQL" fun pg => do
    let postgresMigrations := Db.Migration.postgresFiles migrations
    let resetErrs ← (Postgres.Database.once pg (Postgres.reset CounterDb.schema (postgresMigrations.map (·.1)))).block
    unless resetErrs.isEmpty do
      return [(s!"counter: postgres reset failed: {resetErrs}", false)]
    let countsA ← Db.Counts.new
    let dbA ← Postgres.Database.open
      { pool := ← Postgres.Pool.new pg, migrations := postgresMigrations
        counts := some countsA, live := { poll_ms := 30 } }
    let (prepared, liveOk, inc2, inc3, afterB, metricsText) ← try
      let prepared ← (dbA.prepareSchema CounterDb.schema CounterDb.schema.liveTables).block
      let dbB ← Postgres.Database.open
        { pool := ← Postgres.Pool.new pg, migrations := postgresMigrations
          live := { poll_ms := 30 } }
      try
        let srvA ← serve (dbA.store CounterDb CounterError CounterDb.schema.liveTables)
          (liveOptions { listen := dbA.listen } countsA.metrics)
        try
          let srvB ← serve (dbB.store CounterDb CounterError CounterDb.schema.liveTables)
            (liveOptions { listen := dbB.listen })
          try
            let (liveOk, inc2, inc3, afterB, metricsText) ← twoInstances srvA srvB
            pure (prepared, liveOk, inc2, inc3, afterB, metricsText)
          finally Lanes.block srvB.stop
        finally Lanes.block srvA.stop
      finally Lanes.block dbB.close
    finally Lanes.block dbA.close
    -- A new instance reads the count the others left in PostgreSQL.
    let dbC ← Postgres.Database.open { pool := ← Postgres.Pool.new pg, migrations := postgresMigrations }
    let kept ← try
      let srvC ← serve (dbC.store CounterDb CounterError CounterDb.schema.liveTables)
      try Http.Client.fetch srvC.port getHome
      finally Lanes.block srvC.stop
    finally Lanes.block dbC.close
    return [
      ("counter: postgres prepareSchema on the reset database", prepared.isEmpty),
      ("counter: 2-instance stateless live query (subscribe on A -> SSE on B -> mutate on A -> B pushes changed)",
        liveOk && shows (text afterB) "Count: 1"),
      ("counter: on PostgreSQL, increments cap at limit 2 and the third aborts with 422",
        inc2.status == 303 && inc3.status == 422 && shows (text inc3) "at its limit (2)"),
      ("counter: /metrics counts PostgreSQL store calls",
        shows metricsText "lanes_store_calls_ended_total{kind=\"increment\",outcome=\"committed\"} 2\n"
          && shows metricsText "lanes_store_calls_ended_total{kind=\"home\",outcome=\"committed\"} 1\n"),
      ("counter: a restart keeps Count: 2 on PostgreSQL",
        shows (text kept) "Count: 2") ]

/-! ## What `main` serves -/

/-- `App.run` of `Serve.app`, the configuration `main` runs, in memory: it starts with no store
but memory and answers an increment. -/
def served : IO (List (String × Bool)) := do
  let env : App.EnvConfig :=
    { host := "127.0.0.1", origin := some testOrigin, idle_ms := 10000, drain_ms := 1000,
      database := none, liveKey := none, uses := .live }
  let answer ← IO.mkRef none
  let exit ← App.run
    { Serve.app { env, config } with
      waitForStop := some fun srv => do
        try answer.set (some (← Http.Client.fetch srv.port postIncrement.fromHtmx))
        finally Lanes.block srv.stop }
    ["--memory", "0"]
  let counted := (← answer.get).map fun r => r.status == 200 && shows (text r) "Count: 1"
  return [("counter: Serve.app, as main runs it, serves --memory and counts an increment",
    exit == 0 && counted == some true)]

def main (args : List String) : IO UInt32 := do
  if let some find := Find.command args searches then return ← find
  Testing.report args
    ([← Testing.build "the proofs and their axiom gate" ["Proofs.Axioms"]]
    ++ Testing.Result.tests (loopback ++ (← parity) ++ (← inMemory) ++ (← onSqlite) ++ (← onPostgres)
      ++ (← served))
    ++ modelCheck :: searches.map (·.result))
