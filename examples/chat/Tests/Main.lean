import Chat.Serve
import Lanes.Services.Postgres
import Lanes.Services.Postgres.Testing
import Lanes.Services.Sqlite
import Lanes.Testing
import Tests.Service

/-!
`lake test`: the proofs and their axiom gate built, the room over `Http.Loopback` (no socket), the
room served in memory, on SQLite, and on two instances of one PostgreSQL when `LANES_POSTGRES`
names it (a line said on one is told on the other's live route), what `main` serves, then the
model checks and the counterexample search (`Tests/Service.lean`). `lake exe check find` runs the
search alone.
-/

open Lanes Lanes.Db Chat Chat.Web
open Lanes.Testing (text shows page)

open Chat.ServiceTests (config testOrigin lid)

/-- What `Main` would read in the tests' environment: the room the tests check, on `testOrigin`. -/
def testSetup : Setup :=
  { env := { host := "127.0.0.1", origin := some testOrigin, idle_ms := 10000, drain_ms := 1000
             database := none, liveKey := none, uses := .live }
    config }

/-- What `Main` serves in the tests' environment. Its migrations, the tables its live route
watches and its router are what the served tests run. -/
def app : App.Config ChatDb ChatError Cmd := Serve.app testSetup

/-- The key the served tests sign live tokens with. -/
def key : Auth.Signer := ⟨0, Hmac.Key.of "the chat's tests key, thirty-two bytes or more of it".toUTF8⟩

/-- A server on a port of its own. -/
def server : Http.ServerConfig := { port := 0, cores := 1, poll_ms := 20 }

/-- `Serve.app testSetup`, what `Main` serves, served from `store` on `server`, its live queries
signed with `key` and told of commits by `announcements`; ready once it returns. -/
def serve (store : Db.Store ChatDb ChatError) (announcements : Db.Announcements) : IO Http.Running :=
  App.start app.writes (app.router testOrigin) store server
    { live := { keys := [key], origin := some testOrigin }, announcements := some announcements }

/-- A browser's post of the form, without htmx, with `headers`: the page's origin unless given. -/
def formPost (fields : List (String × String))
    (headers : List (String × String) := [("origin", testOrigin)]) : Http.Request :=
  Web.Routes.say.formRequest () () fields headers

/-- The same post by htmx. -/
def htmxPost (fields : List (String × String)) : Http.Request :=
  (formPost fields).fromHtmx

/-- `GET /`, the page. -/
def getHome : Http.Request := Web.Routes.home.request () ()

/-- The line with the id `n`, which must be above zero. -/
def lineAt (n : Int64) (body : String) (h : 0 < n := by decide) : ChatLine := { id := lid n h, body }

/-- The lines a page, or a piece of one, shows, in its order: each line's id and text. -/
def linesOf (r : Http.Response) (lines : List (Html.Id × String)) : Bool :=
  page r fun p =>
    (p.elements "li").map (fun e => (e.attr? "id", e.text)) == lines.map fun (i, t) => (some i.name, t)

/-- Whether a page, or a piece of one, shows the line `line`. -/
def showsLine (r : Http.Response) (line : String) : Bool :=
  page r fun p => (p.elements "li").any (·.text == line)

/-- Whether `r` is the form alone, as htmx is answered it, not a page. -/
def formAlone (r : Http.Response) : Bool :=
  page r fun p => (p.byId Web.sayId).isSome && (p.elements "html").isEmpty

/-- Whether `r` is the whole page, with its lines, and every element its htmx targets on it. -/
def wholePage (r : Http.Response) : Bool :=
  page r fun p =>
    (p.elements "html").length == 1 && (p.byId Web.linesId).isSome && p.missingTargets.isEmpty

open Http.Loopback (fetch peek) in
/-- The room over `Http.Loopback`, in a room that keeps two lines: the page and its assets, a line
said by a form and by htmx, the lines refused and why, the refusals of the router, and a line said
past the two the room keeps. -/
def front : IO (List (String × Bool)) :=
  return (Http.Loopback.ofSchema (Web.router testOrigin) (cmdHandler config).run ChatDb.empty).session do
    let home0 ← fetch getHome
    let css ← fetch Web.stylesheet.request
    let htmxJs ← fetch Hx.script.request
    let formOk ← fetch (formPost [("line", "hi")])
    let afterForm ← fetch getHome
    let htmxOk ← fetch (htmxPost [("line", "hello")])
    let afterHtmx ← fetch getHome
    let emptyBad ← fetch (htmxPost [("line", "")])
    let missingFormField ← fetch (formPost [])
    let longBad ← fetch (formPost [("line", String.ofList (List.replicate (line_max + 1) 'x'))])
    let multiBad ← fetch (formPost [("line", "a\nb")])
    let crossOrigin ← fetch (formPost [("line", "cross")] [("origin", "https://evil.example")])
    let noOrigin ← fetch (formPost [("line", "cross")] [])
    let htmxReadsFail ← peek fun lb =>
      ({ lb with runQuery := fun _ _ _ => .failed .unavailable }.send (htmxPost [("line", "")])).2
    let missing ← fetch { method := .get, path := ["missing"] }
    let wrongMethod ← fetch { Web.Routes.say.request () () with method := .get }
    -- Two lines are said above, and the room keeps two: one more deletes the oldest.
    let atMost ← peek fun lb => lb.db.lines.size
    let last ← fetch (formPost [("line", "one more")])
    let kept ← peek fun lb => lb.db
    let rendered := (LinesView [lineAt 1 "a", lineAt 2 "<b>"]).render
    return [ ("chat: setup reads the environment Serve.app runs on (App.Config.checkEnv)",
          ((Serve.app testSetup).checkEnv testSetup.env).toBool),
        ("chat: pinned Day-1 migrations produce ChatDb.schema",
          Testing.migrationsDeclare app.migrations ChatDb.schema),
        ("chat: GET / server-renders its lines in a live region that watches its own route",
          home0.status == 200
            && page home0 (·.byId Web.linesId |>.any fun ul => ul.tag == "ul"
              && ul.attr? "data-lanes-live" == some (Web.Routes.home.link ())
              && (ul.attr? "data-lanes-version").isSome)),
        ("chat: GET / loads live.js",
          page home0 (·.elements "script" |>.any (·.attr? "src" == some Http.Live.scriptAsset.url))),
        ("chat: GET / sends the router's security headers",
          home0.header? "x-content-type-options" == some "nosniff"),
        ("chat: GET /style.css serves the stylesheet", css.status == 200 && shows (text css) "#lines"),
        ("chat: GET / links the stylesheet",
          page home0 (·.elements "link" |>.any (·.attr? "href" == some Web.stylesheet.url))),
        ("chat: GET / loads the htmx the router serves",
          htmxJs.status == 200
            && page home0 (·.elements "script" |>.any (·.attr? "src" == some Hx.script.url))),
        ("chat: GET / has the form, which htmx posts",
          page home0 (·.formFor? Web.Routes.say () |>.any (·.has (Hx.request Web.Routes.say ())))),
        ("chat: GET / has every element its htmx targets", page home0 (·.missingTargets.isEmpty)),
        ("chat: POST /say from a form redirects (303) to the page",
          formOk.status == 303 && formOk.header? "location" == some (Web.Routes.home.link ())),
        ("chat: the page after a form's POST /say shows the line",
          linesOf afterForm [(Web.lineId (lid 1), "hi")]),
        ("chat: POST /say from htmx answers 200 with no HX-Redirect",
          htmxOk.status == 200 && htmxOk.header? "hx-redirect" == none),
        ("chat: POST /say from htmx answers the form alone, empty",
          formAlone htmxOk && page htmxOk (·.byId Web.fieldId |>.any (·.attr? "value" == some ""))),
        ("chat: the page after an htmx POST /say shows both lines",
          linesOf afterHtmx [(Web.lineId (lid 1), "hi"), (Web.lineId (lid 2), "hello")]),
        ("chat: an empty line by htmx is refused 422 with why",
          emptyBad.status == 422 && shows (text emptyBad) "a line must not be empty"),
        ("chat: an empty line by htmx is answered the form alone", formAlone emptyBad),
        ("chat: a form posted with no line is refused 422 with why",
          missingFormField.status == 422 && shows (text missingFormField) "a line must not be empty"),
        ("chat: a form posted with no line is answered the whole page", wholePage missingFormField),
        ("chat: a line past line_max is refused 422 with why",
          longBad.status == 422 && shows (text longBad) s!"a line is at most {line_max} bytes"),
        ("chat: a line on two lines is refused 422 with why",
          multiBad.status == 422 && shows (text multiBad) "a line must be on one line"),
        ("chat: a refused text with a line break is not given back in the field, which would drop it",
          page multiBad (·.byId Web.fieldId |>.any (·.attr? "value" == some ""))
            && !shows (text multiBad) "a\nb"),
        ("chat: a line refused to htmx reads nothing: it is answered 422 with why while the store fails reads",
          htmxReadsFail.status == 422 && shows (text htmxReadsFail) "a line must not be empty"),
        ("chat: POST /say from another origin is refused with 403", crossOrigin.status == 403),
        ("chat: POST /say with no Origin is refused with 403", noOrigin.status == 403),
        ("chat: GET /say is answered 405", wrongMethod.status == 405),
        ("chat: a path no route serves is answered 404", missing.status == 404),
        ("chat: the room holds config.kept lines before the last is said", atMost == config.kept.val),
        ("chat: a line said past config.kept lines is answered 303", last.status == 303),
        ("chat: a line said past config.kept lines deletes the oldest",
          kept.lines.size == config.kept.val && (kept.lines.get (lid 1)).isNone
            && (kept.lines.get (lid 2)).isSome),
        ("chat: a line said past config.kept lines is stored under the next id",
          ((kept.lines.get (lid 3)).map (·.body)) == some "one more"),
        ("chat: LinesView renders each line as an item keyed by its id",
          page rendered (fun p => (p.elements "li").map (fun e => (e.attr? "id", e.text))
            == [(some (Web.lineId (lid 1)).name, "a"), (some (Web.lineId (lid 2)).name, "<b>")])),
        ("chat: LinesView escapes HTML", !shows rendered "<b>") ]

/-- A room whose latest line has the greatest `Int64`: no id is left for another. -/
def lastRoom : ChatDb :=
  { lines := TableMap.empty.upsert (lid Int64.maxValue) (lineAt Int64.maxValue "the last") }

open Http.Loopback (fetch peek) in
/-- The room over `Http.Loopback` with no id left: a line said by a form and by htmx is refused
with why, and nothing is stored. -/
def noIdLeft : IO (List (String × Bool)) :=
  return (Http.Loopback.ofSchema (Web.router testOrigin) (cmdHandler config).run lastRoom).session do
    let plain ← fetch (formPost [("line", "past the last")])
    let htmx ← fetch (htmxPost [("line", "past the last")])
    let stored ← peek fun lb => lb.db.lines.size
    return [
      ("chat: a room with no id left refuses a form's line 422 with why",
        plain.status == 422 && shows (text plain) "the room has no id left for a line"),
      ("chat: a room with no id left answers a form's line on the whole page", wholePage plain),
      ("chat: a room with no id left refuses an htmx line 422 with why",
        htmx.status == 422 && shows (text htmx) "the room has no id left for a line"),
      ("chat: a room with no id left answers an htmx line the form alone", formAlone htmx),
      ("chat: a room with no id left stores nothing", stored == 1) ]

/-- An over-bound room (4 lines stored while `config.kept` is 2) shrinks back to `config.kept` on a
single say. -/
def overBoundRoom : ChatDb :=
  { lines := TableMap.ofList
      [ (lid 1, lineAt 1 "one"), (lid 2, lineAt 2 "two"),
        (lid 3, lineAt 3 "three"), (lid 4, lineAt 4 "four") ] }

open Http.Loopback (fetch peek) in
def shrinkOverBound : IO (List (String × Bool)) :=
  return (Http.Loopback.ofSchema (Web.router testOrigin) (cmdHandler config).run overBoundRoom).session do
    let r ← fetch (formPost [("line", "five")])
    let db ← peek fun lb => lb.db
    return [
      ("chat: saying a line in an over-bound room succeeds (303)", r.status == 303),
      ("chat: saying a line in an over-bound room shrinks it back to config.kept",
        db.lines.size == config.kept.val
          && (db.lines.get (lid 1)).isNone
          && (db.lines.get (lid 2)).isNone
          && (db.lines.get (lid 3)).isNone
          && ((db.lines.get (lid 4)).map (·.body)) == some "four"
          && ((db.lines.get (lid 5)).map (·.body)) == some "five") ]

/-- Say `s` on the server at `port`, by a form without htmx. -/
def say (port : UInt16) (s : String) : IO Http.Response :=
  Http.Client.fetch port (formPost [("line", s)])

/-- On `a`'s port a line is said once a stream on `b`'s port watches the page: whether the stream
was told it changed, and whether `b`'s page immediately shows the line after. -/
def tellsAcross (a b : UInt16) (s : String) : IO (Bool × Bool) := do
  let first ← Http.Client.fetch b getHome
  let some token := first.header? Http.Live.tokenHeader | return (false, false)
  let some sub ← Testing.Live.subscribe b testOrigin [token] | return (false, false)
  let events ← sub.watch b (discard <| say a s)
  let told := events.any (·.event == some "changed")
  let shown := showsLine (← Http.Client.fetch b getHome) s
  return (told, shown)

/-- The room served in memory: the page's live token, a refused line's page, and a line said,
shown, and told on the page's live route. The store and the server are closed however it ends. -/
def servedInMemory : IO (List (String × Bool)) := do
  let db ← Memory.Database.new (migrations := app.migrations)
  try
    let .ok () ← db.declareSchema ChatDb.schema
      | return [("chat: memory schema declared", false)]
    let running ← serve (db.store ChatDb ChatError app.liveTables) { listen := db.listen }
    try
      let port := running.port
      let home0 ← Http.Client.fetch port getHome
      let refused ← Http.Client.fetch port (formPost [])
      let r ← say port "hi"
      let home1 ← Http.Client.fetch port getHome
      let (told, shown) ← tellsAcross port port "again"
      return [
        ("chat: GET / hydrates the live watch token on initial SSR",
          (home0.header? Http.Live.tokenHeader).isSome
            && page home0 (·.byId Web.linesId |>.any (·.attr? "data-lanes-token" |>.isSome))),
        ("chat: a refused line's page, to a browser without htmx, which runs no script, is not live",
          refused.status == 422 && (refused.header? Http.Live.tokenHeader).isNone
            && page refused (·.byId Web.linesId |>.any (·.attr? "data-lanes-live" |>.isNone))),
        ("chat: a line said over HTTP is answered 303", r.status == 303),
        ("chat: a line said over HTTP is on the page at once", showsLine home1 "hi"),
        ("chat: a line said is told on the page's live route", told),
        ("chat: the page told of a line shows it", shown) ]
    finally Lanes.block running.stop
  finally db.close

/-- The room served on SQLite, then started again on the same file: it pushes live updates, and
what it stored is there after the restart. Each store and server is closed by the `finally` of
the `try` it is opened in front of, and the file's directory is removed however it ends. -/
def onSqlite : IO (List (String × Bool)) := do
  let dir ← IO.FS.createTempDir
  let path := (dir / "chat_sqlite.db").toString
  let sqliteMigrations := Db.Migration.sqliteFiles app.migrations
  try
    let sq1 ← Sqlite.Database.open path sqliteMigrations
    let (ps1, r, told, shown) ← try
      let ps1 ← (sq1.prepareSchema ChatDb.schema).block
      let srv1 ← serve (sq1.store ChatDb ChatError app.liveTables) { listen := sq1.listen }
      try
        let r ← say srv1.port "hi-sqlite"
        let (told, shown) ← tellsAcross srv1.port srv1.port "live-sqlite"
        pure (ps1, r, told, shown)
      finally Lanes.block srv1.stop
    finally sq1.close
    let sq2 ← Sqlite.Database.open path sqliteMigrations
    let (ps2, kept) ← try
      let ps2 ← (sq2.prepareSchema ChatDb.schema).block
      let srv2 ← serve (sq2.store ChatDb ChatError app.liveTables) { listen := sq2.listen }
      try pure (ps2, ← Http.Client.fetch srv2.port getHome)
      finally Lanes.block srv2.stop
    finally sq2.close
    return [
      ("chat: on SQLite, Migration.sqliteFiles prepares the schema, and again after a restart",
        ps1.isEmpty && ps2.isEmpty),
      ("chat: on SQLite a line said is answered 303", r.status == 303),
      ("chat: on SQLite a line said is told on the page's live route, which then shows it",
        told && shown),
      ("chat: on SQLite the lines said are on the page after a restart",
        showsLine kept "hi-sqlite" && showsLine kept "live-sqlite") ]
  finally
    IO.FS.removeDirAll dir

/-- The room on two instances of one PostgreSQL, which share only the database and the live key:
a line said on one is told on the other's live route and on its page at once. Each database and
server is closed by the `finally` of the `try` it is opened in front of. -/
def onPostgres : IO (List (String × Bool)) :=
  Postgres.Testing.withReset "chat on PostgreSQL" ChatDb.schema app.migrations fun client => do
    let pgMigrations := Db.Migration.postgresFiles app.migrations
    let dbA ← Postgres.Database.open
      { pool := ← Postgres.Pool.new client, migrations := pgMigrations, live := { poll_ms := 30 } }
    try
      let psA ← (dbA.prepareSchema ChatDb.schema app.liveTables).block
      let dbB ← Postgres.Database.open
        { pool := ← Postgres.Pool.new client, migrations := pgMigrations, live := { poll_ms := 30 } }
      try
        let psB ← (dbB.prepareSchema ChatDb.schema app.liveTables).block
        let srvA ← serve (dbA.store ChatDb ChatError app.liveTables) { listen := dbA.listen }
        try
          let srvB ← serve (dbB.store ChatDb ChatError app.liveTables) { listen := dbB.listen }
          try
            let (told, shown) ← tellsAcross srvA.port srvB.port "hi-from-instance-a"
            let second ← say srvA.port "second-line"
            let seenOnB := showsLine (← Http.Client.fetch srvB.port getHome) "second-line"
            return [
              ("chat: on PostgreSQL both instances prepare the schema", psA.isEmpty && psB.isEmpty),
              ("chat: on two instances of one PostgreSQL, a line said on one is told on the other's live route",
                told),
              ("chat: on two instances of one PostgreSQL, the other's page told of a line shows it", shown),
              ("chat: on two instances of one PostgreSQL, a line said on one is answered 303",
                second.status == 303),
              ("chat: on two instances of one PostgreSQL, a line said on one is on the other's page at once",
                seenOnB) ]
          finally Lanes.block srvB.stop
        finally Lanes.block srvA.stop
      finally Lanes.block dbB.close
    finally Lanes.block dbA.close

/-- `App.run` of `Serve.app`, the configuration `main` runs, in memory: it starts with no store
but memory, says a line, and shows it. -/
def served : IO (List (String × Bool)) := do
  let answers ← IO.mkRef (none : Option (Http.Response × Http.Response))
  -- An error escaping a fetch ends the run as failed checks, not the whole `lake test`.
  let exit ← try
      App.run
        { app with
          waitForStop := some fun srv => do
            try
              let said ← say srv.port "served"
              answers.set (some (said, ← Http.Client.fetch srv.port getHome))
            finally Lanes.block srv.stop }
        ["--memory", "0"]
    catch e => do
      IO.eprintln s!"chat served: {e}"
      pure 1
  let answers ← answers.get
  return [
    ("chat: Serve.app, as main runs it, serves --memory and stops with 0",
      exit == 0 && answers.isSome),
    ("chat: Serve.app, as main runs it, answers a line said 303",
      answers.any (·.1.status == 303)),
    ("chat: Serve.app, as main runs it, shows the line said", answers.any (showsLine ·.2 "served")) ]

/-- The proofs built, then the tests, then the model checks and the searches (D7), each when its
turn comes. -/
def main (args : List String) : IO UInt32 := do
  if let some find := Find.command args Chat.ServiceTests.searches then return ← find
  Lanes.Testing.run args
    [ .build "the proofs, their axiom gate, and the theorems applied to the runs checked" ["Proofs.Axioms"],
      .tests [front, noIdLeft, shrinkOverBound, servedInMemory, onSqlite, onPostgres, served],
      .checks [Chat.ServiceTests.modelCheck, Chat.ServiceTests.refused],
      .results Chat.ServiceTests.liveResults,
      .searches Chat.ServiceTests.searches ]
