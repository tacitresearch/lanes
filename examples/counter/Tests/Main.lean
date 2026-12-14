import Lanes
import Lanes.Testing
import Counter.Serve
import Tests.Service

/-!
`lake test`: the proofs and their axiom gate built, the router in `Loopback`, a live server on
memory (including two-tab live updates and `Serve.app` as `main` runs it), then the model check
and the counterexample search (`Tests/Service.lean`).
-/

open Lanes Counter Counter.ServiceTests Std.Async
open Lanes.Testing (text shows page)

/-- A server on a port of its own. -/
def server : Http.ServerConfig :=
  { port := 0, cores := 1, poll_ms := 20 }

/-- `Web.router` served from `store` on `server`; ready once it returns. -/
def serve (store : Db.Store CounterDb CounterError) (opts : Http.RouterOptions := {}) :
    IO Http.Running :=
  App.start (writes config) (Web.router testOrigin) store server (opts := opts)

/-- `GET /`, the page, its count in its live region. -/
def getHome : Http.Request := Web.Routes.home.request () ()

/-- `POST /increment` from `origin`, the page's own unless given. -/
def postIncrement (origin := testOrigin) : Http.Request :=
  Web.Routes.increment.request () () [("origin", origin)]

/-- A path no route serves. -/
def getMissing : Http.Request := { method := .get, path := ["missing"] }

/-! ## The router in `Loopback` -/

open Http.Loopback (fetch peek) in
/-- The router in `Loopback`, from the empty database: the page, an increment by htmx and by a
form, the refusals (another origin, a wrong method, the limit), and a path no route serves. -/
def loopback : IO (List (String × Bool)) := do
  let lb := Http.Loopback.ofSchema (Web.router testOrigin) (cmdHandler config).run CounterDb.empty
  return lb.session do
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

/-! ## Live server smoke tests -/

/-- A live server on memory: an increment on one tab pushes `changed` to a second tab watching
`/_lanes/live`, and increments stop at the limit. -/
def inMemory : IO (List (String × Bool)) := do
  let key := Hmac.Key.of "counter-live-test-key-thirty-two-bytes!".toUTF8
  let mem ← Db.Memory.Database.new (migrations := migrations)
  let (r1, told, r2, r3, counted) ← try
    let .ok () ← mem.declareSchema CounterDb.schema
      | return [("counter: memory schema declared", false)]
    let running ← serve (mem.store CounterDb CounterError CounterDb.schema.liveTables)
      { live := { keys := [⟨0, key⟩], recheck_ms := 600000 }
        announcements := some { listen := mem.listen } }
    let port := running.port
    try
      let tab1Home ← Http.Client.fetch port getHome
      let some token := tab1Home.header? Http.Live.tokenHeader
        | return [("counter: live token header present", false)]
      let some tab2 ← Testing.Live.subscribe port testOrigin [token]
        | return [("counter: live subscription opens", false)]
      let answer ← IO.mkRef none
      let events ← tab2.watch port do
        answer.set (some (← Http.Client.fetch port postIncrement.fromHtmx))
      let r2 ← Http.Client.fetch port postIncrement
      let r3 ← Http.Client.fetch port postIncrement
      let counted ← Http.Client.fetch port getHome
      pure (← answer.get, events.any (·.event == some "changed"), r2, r3, counted)
    finally Lanes.block running.stop
  finally mem.close
  return [
    ("counter: memory server answers an htmx increment with Count: 1",
      (r1.map fun r => r.status == 200 && shows (text r) "Count: 1") == some true),
    ("counter: an increment on one tab pushes changed to a second", told),
    ("counter: memory server sends a form increment back to the page with 303", r2.status == 303),
    ("counter: memory server refuses the third increment with 422", r3.status == 422),
    ("counter: memory server's page shows Count: 2", shows (text counted) "Count: 2") ]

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

/-- The proofs built, then the tests, then the model check and the searches, each when its turn
comes. -/
def main (args : List String) : IO UInt32 := do
  if let some find := Find.command args searches then return ← find
  Testing.run args
    [ .build "the proofs and their axiom gate" ["Proofs.Axioms"],
      .tests [loopback, inMemory, served],
      .checks [modelCheck],
      .searches searches ]
