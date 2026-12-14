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

set_option compiler.extract_closed false in
open Http.Loopback (fetch peek) in
/-- The router in `Loopback`, from the empty database: the page, an increment by htmx and by a
form, the refusals (another origin, a wrong method, the limit), and a path no route serves. A
function, so that it runs when `main` calls it, after the build. -/
def loopback (_ : Unit) : List (String × Bool) :=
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
    return [
      ("counter: GET / renders Count: 0 in a live region",
        home.status == 200
          && page home (·.byId Web.countId |>.any fun region =>
            region.attr? "data-lanes-live" == some (Web.Routes.home.link ())
              && (region.attr? "data-lanes-version").isSome && shows region.text "Count: 0")),
      ("counter: GET / loads the live script",
        page home (·.elements "script" |>.any (·.attr? "src" == some Http.Live.scriptAsset.url))),
      ("counter: GET / carries the default security headers",
        home.header? "x-content-type-options" == some "nosniff"
          && home.header? "content-security-policy" == some "frame-ancestors 'none'"),
      ("counter: POST /increment from another origin is refused with 403", crossOrigin.status == 403),
      ("counter: a cross-site POST /increment is refused with 403", crossSite.status == 403),
      ("counter: POST /increment with no origin is refused with 403", noOrigin.status == 403),
      ("counter: DELETE /increment returns 405 with Allow header",
        wrongMethod.status == 405 && (wrongMethod.header? "allow").isSome),
      ("counter: the page's form posts to /increment by htmx, into an element the page has",
        page home (fun p =>
          (p.formFor? Web.Routes.increment ()).any (·.has (Hx.request Web.Routes.increment ()
            ++ Hx.target (.id Web.countId) ++ Hx.swap .innerHTML))
            && p.missingTargets.isEmpty)),
      ("counter: the page loads the htmx the router serves",
        page home (·.elements "script" |>.any (·.attr? "src" == some Hx.script.url))
          && htmx.status == 200 && shows (text htmx) "htmx:configRequest"),
      ("counter: POST /increment by htmx answers the fragment with Count: 1",
        r1.status == 200 && shows (text r1) "Count: 1" && page r1 (·.elements "html" |>.isEmpty)),
      ("counter: POST /increment by a form is sent back to the page with 303",
        r2.status == 303 && r2.header? "location" == some "/" && r2.header? "vary" == some "HX-Request"),
      ("counter: the page after the form post shows Count: 2", shows (text afterForm) "Count: 2"),
      ("counter: the third increment is refused with 422 and the page saying why",
        r3.status == 422
          && page r3 (fun p => (p.elements "html").length == 1 && p.missingTargets.isEmpty
            && (p.byId Web.countId).any (shows ·.text "at its limit (2)"))),
      ("counter: the third increment by htmx is refused with 422 and the fragment saying why",
        htmxAtLimit.status == 422 && shows (text htmxAtLimit) "at its limit (2)"
          && page htmxAtLimit (·.elements "html" |>.isEmpty)),
      ("counter: the page stays at Count: 2 after the refusal", after.status == 200 && shows (text after) "Count: 2"),
      ("counter: the live region keeps the page's query string",
        page after (·.byId Web.countId |>.any
          (·.attr? "data-lanes-live" == some s!"{Web.Routes.home.link ()}?tab=2"))),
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
  let apart ← try
    let .ok () ← mem.declareSchema CounterDb.schema
      | return [("counter: parity schema declared", false)]
    let running ← serve (mem.store CounterDb CounterError CounterDb.schema.liveTables)
    let lb := Http.Loopback.ofSchema (Web.router testOrigin) (cmdHandler config).run CounterDb.empty
    try Testing.parity lb running.port parityRequests finally Lanes.block running.stop
  finally mem.close
  return [("counter: Loopback and the memory server answer a fixed sequence alike", apart.isEmpty)]

/-! ## The server on memory -/

/-- Two tabs on the server at `port`: tab 1 loads `GET /` with its live region, tab 2 watches
`/_lanes/live` with tab 1's token, tab 1 posts `POST /increment` by htmx (an innerHTML swap), and
tab 2 is told `changed`. The page, the htmx answer, and whether tab 2 was told. -/
def twoTabs (port : UInt16) : IO (Http.Response × Option Http.Response × Bool) := do
  let tab1Home ← Http.Client.fetch port getHome
  let some token := tab1Home.header? Http.Live.tokenHeader | return (tab1Home, none, false)
  let some tab2 ← Testing.Live.subscribe port testOrigin [token] | return (tab1Home, none, false)
  let answer ← IO.mkRef none
  let events ← tab2.watch port do answer.set (some (← Http.Client.fetch port postIncrement.fromHtmx))
  return (tab1Home, ← answer.get, events.any (·.event == some "changed"))

/-- The server on memory: increments to the limit, a second tab told of a change, `/metrics`, and
a fresh store from zero. -/
def inMemory : IO (List (String × Bool)) := do
  let calls ← Db.Counts.new
  let mem ← Db.Memory.Database.new (counts := some calls) (migrations := migrations)
  let (tab1Home, r1, told, r2, r3, counted, metrics) ← try
    let .ok () ← mem.declareSchema CounterDb.schema
      | return [("counter: memory schema declared", false)]
    let running ← serve (mem.store CounterDb CounterError CounterDb.schema.liveTables)
      (liveOptions { listen := mem.listen } calls.metrics)
    let port := running.port
    try
      let (tab1Home, r1, told) ← twoTabs port
      let r2 ← Http.Client.fetch port postIncrement
      let r3 ← Http.Client.fetch port postIncrement
      let counted ← Http.Client.fetch port getHome
      let metrics ← Http.Client.fetch port getMetrics
      pure (tab1Home, r1, told, r2, r3, counted, metrics)
    finally Lanes.block running.stop
  finally mem.close
  let fresh ← Db.Memory.Database.new (migrations := migrations)
  let lost ← try
    let .ok () ← fresh.declareSchema CounterDb.schema
      | return [("counter: fresh memory schema declared", false)]
    let restarted ← serve (fresh.store CounterDb CounterError CounterDb.schema.liveTables)
    try Http.Client.fetch restarted.port getHome finally Lanes.block restarted.stop
  finally fresh.close
  return [
    ("counter: memory server answers an htmx increment with Count: 1, outside the live region",
      (r1.map fun r => r.status == 200 && shows (text r) "Count: 1"
        && page r (·.byId Web.countId |>.isNone)) == some true),
    ("counter: memory server sends a form increment back to the page with 303", r2.status == 303),
    ("counter: memory server refuses the third increment with 422", r3.status == 422),
    ("counter: memory server's page shows Count: 2", shows (text counted) "Count: 2"),
    ("counter: the page's live region is swapped by innerHTML, so it survives the swap",
      page tab1Home (fun p =>
        (p.byId Web.countId).any (·.attr? "data-lanes-live" |>.isSome)
          && (p.formFor? Web.Routes.increment ()).any (·.has (Hx.swap .innerHTML)))),
    ("counter: an increment on one tab pushes changed to a second", told),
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
      ("counter: sqlite prepareSchema on a new file, and again on it", ps1.isEmpty && ps2.isEmpty),
      ("counter: sqlite server increments to 2", r1.status == 303 && r2.status == 303
        && shows (text counted) "Count: 2"),
      ("counter: sqlite server refuses the third increment with 422", r3.status == 422),
      ("counter: sqlite server keeps Count: 2 across a restart", shows (text kept) "Count: 2") ]
  finally
    IO.FS.removeDirAll dir

/-! ## The server on PostgreSQL: two instances sharing a live query -/

/-- Whether B is told of an increment on A: a subscription made on A, with the token of A's page,
watched on B while A increments. -/
def watchedAcross (srvA srvB : Http.Running) : IO Bool := do
  let page ← Http.Client.fetch srvA.port getHome
  let some token := page.header? Http.Live.tokenHeader | return false
  let some sub ← Testing.Live.subscribe srvA.port testOrigin [token] | return false
  let events ← sub.watch srvB.port (discard <| Http.Client.fetch srvA.port postIncrement)
  return events.any (·.event == some "watching") && events.any (·.event == some "changed")

/-- What `onPostgres` asks of instances A and B, which share only the database and the live key:
an increment on A that B is told of, the page on B, two more increments on A, and A's metrics. -/
def twoInstances (srvA srvB : Http.Running) :
    IO (Bool × Http.Response × Http.Response × Http.Response × String) := do
  let told ← watchedAcross srvA srvB
  let afterB ← Http.Client.fetch srvB.port getHome
  let inc2 ← Http.Client.fetch srvA.port postIncrement
  let inc3 ← Http.Client.fetch srvA.port postIncrement
  let metrics ← Http.Client.fetch srvA.port getMetrics
  return (told, inc2, inc3, afterB, text metrics)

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
        liveOk),
      ("counter: B's page shows A's increment", shows (text afterB) "Count: 1"),
      ("counter: on PostgreSQL, a second increment is sent back to the page with 303", inc2.status == 303),
      ("counter: on PostgreSQL, the third increment is refused with 422, saying why",
        inc3.status == 422 && shows (text inc3) "at its limit (2)"),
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

set_option compiler.extract_closed false in
/-- The proofs built, then the tests, then the model check and the searches (D7). Nothing here is
a constant computed as the program starts: each check runs when its turn comes. -/
def main (args : List String) : IO UInt32 := do
  if let some find := Find.command args searches then return ← find
  let built ← Testing.build "the proofs and their axiom gate" ["Proofs.Axioms"]
  let tests := loopback () ++ (← parity) ++ (← inMemory) ++ (← onSqlite) ++ (← onPostgres)
    ++ (← served)
  let checks := modelCheck () :: searches.map (·.result)
  Testing.report args (built :: Testing.Result.tests tests ++ checks)
