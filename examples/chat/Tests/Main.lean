import Chat.Migrations
import Chat.Web
import Lanes.Services.Postgres
import Lanes.Services.Postgres.Testing
import Lanes.Services.Sqlite
import Lanes.Testing
import Tests.Service

/-!
`lake test`.

1. The proofs and their axiom gate.
2. The room in `Check.Service.model` (`Tests/Service.lean`): requests through its router, with
   a crash and store calls failed and not answered.
3. The room over `Http.Loopback` (no socket).
4. The room served in memory, on SQLite, and on two instances of one PostgreSQL when
   `LANES_POSTGRES` names it: a line said on one is told on the other's live route.
-/

open Lanes Lanes.Db Chat Chat.Web
open Lanes.Testing (text shows page)

def testOrigin : String := "http://127.0.0.1:8080"

def serve (store : Db.Store ChatDb ChatError) (keys : List Auth.Signer)
    (announcements : Db.Announcements) (config : Http.ServerConfig) : IO Http.Running :=
  App.start writes (Web.router testOrigin) store config
    { live := { keys, origin := some testOrigin }, announcements := some announcements }

def formPost (fields : List (String × String)) (headers := ServiceTests.formHeaders) : Http.Request :=
  Web.Routes.say.request () () headers (Http.encodeForm fields).toUTF8

/-- `GET /`, the page. -/
def getHome : Http.Request := Web.Routes.home.request () ()

/-- `GET /lines`, the lines after the one `after` names when given. -/
def getLines (after : Option Int64 := none) : Http.Request := Web.Routes.lines.request () after

/-- The lines a page, or a piece of one, shows, in its order: each line's id and text. -/
def linesOf (r : Http.Response) (lines : List (Html.Id × String)) : Bool :=
  page r fun p =>
    (p.elements "li").map (fun e => (e.attr? "id", e.text)) == lines.map fun (i, t) => (some i.name, t)

/-- Whether a page, or a piece of one, shows the line `line`. -/
def showsLine (r : Http.Response) (line : String) : Bool :=
  page r fun p => (p.elements "li").any (·.text == line)

open Http.Loopback (fetch peek) in
def front : List (String × Bool) :=
  (Http.Loopback.ofSchema (Web.router testOrigin) cmdHandler.run ChatDb.empty).session do
    let home0 ← fetch getHome
    let lines0 ← fetch getLines
    let css ← fetch Web.stylesheet.request
    let htmxJs ← fetch Hx.script.request
    let formOk ← fetch (formPost [("line", "hi")])
    let afterForm ← fetch getLines
    let htmxOk ← fetch (formPost [("line", "hello")] (ServiceTests.formHeaders ++ [("hx-request", "true")]))
    let afterHtmx ← fetch getLines
    let cursorPage ← fetch (getLines (some 1))
    let emptyBad ← fetch (formPost [("line", "")] (ServiceTests.formHeaders ++ [("hx-request", "true")]))
    let missingFormField ← fetch (formPost [])
    let longBad ← fetch (formPost [("line", String.ofList (List.replicate (line_max + 1) 'x'))])
    let multiBad ← fetch (formPost [("line", "a\nb")])
    let noOrigin ← fetch (formPost [("line", "cross")] [("content-type", "application/x-www-form-urlencoded")])
    let htmxReadsFail ← peek fun lb =>
      ({ lb with runQuery := fun _ _ _ => .failed .unavailable }.send
        (formPost [("line", "")] (ServiceTests.formHeaders ++ [("hx-request", "true")]))).2
    let missing ← fetch { method := .get, path := ["missing"] }
    let rendered := (LinesView [{ id := 1, body := "a" }, { id := 2, body := "<b>" }]).render
    return [ ("chat: pinned Day-1 migrations produce ChatDb.schema",
          (migrations.foldl (fun s m => m.schema s) []) == ChatDb.schema),
        ("chat: GET / server-renders its lines in a live region on the page itself, loads live.js, and sends default security headers",
          home0.status == 200
            && page home0 (fun p =>
              (p.byId Web.linesId).any (fun ul => ul.tag == "ul"
                && ul.attr? "data-lanes-live" == some (Web.Routes.home.link ())
                && (ul.attr? "data-lanes-version").isSome)
              && (p.elements "script").any (·.attr? "src" == some Http.Live.scriptAsset.url))
            && home0.header? "x-content-type-options" == some "nosniff"
            && lines0.status == 200),
        ("chat: GET /style.css serves the stylesheet the page links, and the page loads the htmx it serves",
          css.status == 200 && shows (text css) "#lines" && htmxJs.status == 200
            && page home0 (fun p =>
              (p.elements "link").any (·.attr? "href" == some Web.stylesheet.url)
                && (p.elements "script").any (·.attr? "src" == some Hx.script.url)
                && (p.formFor? Web.Routes.say ()).any (·.has (Hx.request Web.Routes.say ()))
                && p.missingTargets.isEmpty)),
        ("chat: POST /say from a form redirects (303), from htmx sends HX-Redirect, with immediate read-your-writes",
          formOk.status == 303 && formOk.header? "location" == some "/"
            && linesOf afterForm [(Web.lineId 1, "hi")]
            && htmxOk.status == 200 && htmxOk.header? "hx-redirect" == some (Web.Routes.home.link ())
            && linesOf afterHtmx [(Web.lineId 1, "hi"), (Web.lineId 2, "hello")]),
        ("chat: GET /lines?after=<cursor> returns keyset-paginated lines strictly after cursor",
          cursorPage.status == 200 && linesOf cursorPage [(Web.lineId 2, "hello")]),
        ("chat: a refused line answers the form 422 with the error beside the field, alone to htmx and on the page otherwise",
          emptyBad.status == 422 && shows (text emptyBad) "a line must not be empty"
            && page emptyBad (fun p => (p.byId Web.sayId).isSome && (p.elements "html").isEmpty)
            && missingFormField.status == 422 && shows (text missingFormField) "a line must not be empty"
            && page missingFormField (fun p =>
              (p.elements "html").length == 1 && (p.byId Web.linesId).isSome && p.missingTargets.isEmpty)
            && longBad.status == 422 && shows (text longBad) s!"a line is at most {line_max} bytes"
            && multiBad.status == 422 && shows (text multiBad) "a line must be on one line"),
        ("chat: a refused text with a line break is not given back in the field, which would drop it",
          page multiBad (·.byId Web.fieldId |>.any (·.attr? "value" == some ""))
            && !shows (text multiBad) "a\nb"),
        ("chat: a line refused to htmx reads nothing: it is answered 422 with its error while the store fails reads",
          htmxReadsFail.status == 422 && shows (text htmxReadsFail) "a line must not be empty"),
        ("chat: a cross-origin POST is 403 and an unknown path 404",
          noOrigin.status == 403 && missing.status == 404),
        ("chat: LinesView renders keyed <li> items and escapes HTML",
          page rendered (fun p => (p.elements "li").map (fun e => (e.attr? "id", e.text))
            == [(some (Web.lineId 1).name, "a"), (some (Web.lineId 2).name, "<b>")])
            && !shows rendered "<b>") ]

def key : Auth.Signer := ⟨0, Hmac.Key.of "the chat's tests key, thirty-two bytes or more of it".toUTF8⟩

def say (port : UInt16) (s : String) : IO Http.Response :=
  Http.Client.fetch port (formPost [("line", s)])

def postLiveSub (port : UInt16) (req : Http.Live.SubRequest) : IO Http.Response :=
  Http.Client.fetch port {
    method := .post
    path := Http.Live.streamPath
    headers := [("origin", testOrigin), ("content-type", "application/json")]
    body := req.toJson.compress.toUTF8
  }

def parseSubHandle (r : Http.Response) : String :=
  match (String.fromUTF8? r.body).bind fun s =>
    match Json.parse s with
    | .ok j => (Http.Live.SubResponse.ofJson? j).toOption
    | .error _ => none with
  | some (.subscribed h _ _ _) => h
  | _ => ""

/-- On `a`'s port a line is said once a stream on `b`'s port watches the page: whether the stream
was told it changed, and whether `b`'s page immediately shows the line after. -/
def tellsAcross (a b : UInt16) (s : String) : IO (Bool × Bool) := do
  let first ← Http.Client.fetch b getHome
  let token := (first.header? Http.Live.tokenHeader).getD ""
  let subRes ← postLiveSub b (.create [{ id := 0, token }])
  let setCookie := (subRes.header? "set-cookie").getD ""
  let cookiePair := (setCookie.splitOn ";").headD ""
  let subHandle := parseSubHandle subRes
  if subHandle.isEmpty then return (false, false)
  let said ← IO.mkRef false
  let events ← Http.Client.events b
    { method := .get, path := Http.Live.streamPath
      query := [("sub", subHandle)]
      headers := [("cookie", cookiePair)] }
    (fun es => es.any (·.event == some "changed")) (timeout_ms := 5000)
    (onEvent := fun e => do
      let already ← said.get
      if e.event == some "watching" && !already then
        said.set true
        discard <| say a s)
  let told := events.any (·.event == some "changed")
  let shown := showsLine (← Http.Client.fetch b getHome) s
  return (told, shown)

def servedInMemory : IO (List (String × Bool)) := do
  let db ← Memory.Database.new (migrations := migrations)
  let .ok () ← db.declareSchema ChatDb.schema
    | db.close; return [("chat: memory schema declared", false)]
  let server ← serve (db.store ChatDb ChatError ServiceTests.liveTables) [key]
    { listen := db.listen } { port := 0, cores := 1, poll_ms := 20 }
  let port := server.port
  IO.sleep 100
  let home0 ← Http.Client.fetch port getHome
  let hydrated := (home0.header? Http.Live.tokenHeader).isSome
    && page home0 (·.byId Web.linesId |>.any (·.attr? "data-lanes-token" |>.isSome))
  let refused ← Http.Client.fetch port (formPost [])
  let refusedStill := refused.status == 422 && (refused.header? Http.Live.tokenHeader).isNone
    && page refused (·.byId Web.linesId |>.any (·.attr? "data-lanes-live" |>.isNone))
  let r ← say port "hi"
  let linesNow ← Http.Client.fetch port getLines
  let firstId := (Testing.Html.parse (text linesNow)).bind fun p =>
    (p.elements "li").head?.bind (·.attr? "id") |>.bind (·.dropPrefix? "line-") |>.map (·.toString)
  let firstId := firstId.getD ""
  let home1 ← Http.Client.fetch port getHome
  let (told, shown) ← tellsAcross port port "again"
  let afterFirst ← Http.Client.fetch port (getLines (firstId.toInt?.map Int64.ofInt))
  Lanes.block server.stop
  db.close
  return [
    ("chat: GET / hydrates the live watch token on initial SSR", hydrated),
    ("chat: a refused line's page, to a browser without htmx, which runs no script, shows the lines and is not live", refusedStill),
    ("chat: a line said over HTTP is immediately visible on /lines and /",
      r.status == 303 && showsLine linesNow "hi" && showsLine home1 "hi"),
    ("chat: a line said is told on the page's live route, which then shows it", told && shown),
    ("chat: GET /lines?after=<cursor> returns lines strictly after the first id over HTTP",
      !firstId.isEmpty && afterFirst.status == 200
        && showsLine afterFirst "again" && page afterFirst (·.elements "li" |>.all (·.text != "hi")))]

def onSqlite : IO (List (String × Bool)) := do
  let dir ← IO.FS.createTempDir
  let path := (dir / "chat_sqlite.db").toString
  let cleanup : IO Unit := do
    for p in [path, path ++ "-wal", path ++ "-shm"] do
      if ← System.FilePath.pathExists p then IO.FS.removeFile p
  let sqliteMigrations := Db.Migration.sqliteFiles migrations
  try
    let sq1 ← Sqlite.Database.open path sqliteMigrations
    let ps1 ← (sq1.prepareSchema ChatDb.schema).block
    unless ps1.isEmpty do
      sq1.close; cleanup
      return [(s!"chat: sqlite prepareSchema: {ps1}", false)]
    let srv1 ← serve (sq1.store ChatDb ChatError ServiceTests.liveTables) [key]
      { listen := sq1.listen } { port := 0, cores := 1, poll_ms := 20 }
    IO.sleep 50
    let r ← say srv1.port "hi-sqlite"
    let (told, shown) ← tellsAcross srv1.port srv1.port "live-sqlite"
    Lanes.block srv1.stop
    sq1.close
    let sq2 ← Sqlite.Database.open path sqliteMigrations
    let ps2 ← (sq2.prepareSchema ChatDb.schema).block
    let srv2 ← serve (sq2.store ChatDb ChatError ServiceTests.liveTables) [key]
      { listen := sq2.listen } { port := 0, cores := 1, poll_ms := 20 }
    let kept ← Http.Client.fetch srv2.port getLines
    Lanes.block srv2.stop
    sq2.close
    cleanup
    return [
      ("chat: served on SQLite via Migration.sqliteFiles pushes live updates and persists across restart",
        ps2.isEmpty && r.status == 303 && told && shown
          && showsLine kept "hi-sqlite" && showsLine kept "live-sqlite")]
  catch e =>
    cleanup
    throw e

def onPostgres : IO (List (String × Bool)) :=
  Postgres.Testing.withServer "chat on PostgreSQL" fun client => do
    let pgMigrations := Db.Migration.postgresFiles migrations
    let errors ← (Postgres.Database.once client (Postgres.reset ChatDb.schema (pgMigrations.map (·.1)))).block
    unless errors.isEmpty do return [(s!"chat: the tables are dropped: {errors}", false)]
    let startInstance : IO (Option (UInt16 × Std.Async.Async Unit)) := do
      let db ← Postgres.Database.open
        { pool := ← Postgres.Pool.new client, migrations := pgMigrations
          live := { poll_ms := 30 } }
      let ps ← (db.prepareSchema ChatDb.schema ServiceTests.liveTables).block
      unless ps.isEmpty do
        Lanes.block db.close
        return none
      let server ← serve (db.store ChatDb ChatError ServiceTests.liveTables) [key]
        { listen := db.listen } { port := 0, cores := 1, poll_ms := 20 }
      return some (server.port, do server.stop; db.close)
    let instA ← startInstance
    let instB ← startInstance
    let (result, stops) ← match instA, instB with
      | some (a, stopA), some (b, stopB) =>
        IO.sleep 300
        let r ← tellsAcross a b "hi-from-instance-a"
        let immediate ← say a "second-line"
        let seenOnB := shows (text (← Http.Client.fetch b getLines)) "second-line"
        pure (r.1 && r.2 && immediate.status == 303 && seenOnB, [stopA, stopB])
      | a?, b? =>
        pure (false, (a?.map (·.2)).toList ++ (b?.map (·.2)).toList)
    for s in stops do Lanes.block s
    return [("chat: on two instances of one PostgreSQL, a line said on one is immediately visible and "
      ++ "pushed to the other's live page", result)]

def main (args : List String) : IO UInt32 := do
  Lanes.Testing.report args
    ([← Lanes.Testing.build "the proofs, their axiom gate, and the theorems applied to the runs checked" ["Proofs.Axioms", "Proofs.Checked"],
      Chat.ServiceTests.result, Chat.ServiceTests.refused]
      ++ Chat.ServiceTests.liveResults
      ++ Lanes.Testing.Result.tests (front ++ (← servedInMemory) ++ (← onSqlite) ++ (← onPostgres)))
