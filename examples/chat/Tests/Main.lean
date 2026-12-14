import Chat.Migrations
import Chat.Web
import Lanes.Services.Postgres
import Lanes.Services.Postgres.Testing
import Lanes.Services.Sqlite
import Lanes.Testing
import Tests.Service

/-!
`lake test`: the proofs and their axiom gate built, the room over `Http.Loopback` (no socket), the
room served in memory, on SQLite, and on two instances of one PostgreSQL when `LANES_POSTGRES`
names it (a line said on one is told on the other's live route), then the model checks and the
counterexample search (`Tests/Service.lean`). `lake exe check find` runs the search alone.
-/

open Lanes Lanes.Db Chat Chat.Web
open Lanes.Testing (text shows page)

open Chat.ServiceTests (config testOrigin)

/-- The tables `/_lanes/live` watches: those the schema marks `live`, as `App.Config` takes them. -/
def liveTables : List String := (ChatDb.schema.filter (·.live)).map (·.name)

/-- `Web.router` served from `store` on `server`, its live queries signed with `keys` and told
of commits by `announcements`; ready once it returns. -/
def serve (store : Db.Store ChatDb ChatError) (keys : List Auth.Signer)
    (announcements : Db.Announcements) (server : Http.ServerConfig) : IO Http.Running :=
  App.start (writes config) (Web.router testOrigin) store server
    { live := { keys, origin := some testOrigin }, announcements := some announcements }

/-- A browser's post of the form, without htmx. -/
def formHeaders : List (String × String) :=
  [("origin", testOrigin), ("content-type", "application/x-www-form-urlencoded")]

/-- `POST /say` of the form's `fields`. -/
def formPost (fields : List (String × String)) (headers := formHeaders) : Http.Request :=
  Web.Routes.say.request () () headers (Http.encodeForm fields).toUTF8

/-- `POST /say` of the form's `fields` by htmx. -/
def htmxPost (fields : List (String × String)) : Http.Request :=
  formPost fields (formHeaders ++ [("hx-request", "true")])

/-- `GET /`, the page. -/
def getHome : Http.Request := Web.Routes.home.request () ()

/-- The id `n`, which must be above zero. -/
def lid (n : Int64) (h : 0 < n := by decide) : LineId := ⟨n, h⟩

/-- The line with the id `n`, which must be above zero. -/
def lineAt (n : Int64) (body : String) (h : 0 < n := by decide) : ChatLine := { id := ⟨n, h⟩, body }

/-- The lines a page, or a piece of one, shows, in its order: each line's id and text. -/
def linesOf (r : Http.Response) (lines : List (Html.Id × String)) : Bool :=
  page r fun p =>
    (p.elements "li").map (fun e => (e.attr? "id", e.text)) == lines.map fun (i, t) => (some i.name, t)

/-- Whether a page, or a piece of one, shows the line `line`. -/
def showsLine (r : Http.Response) (line : String) : Bool :=
  page r fun p => (p.elements "li").any (·.text == line)

open Http.Loopback (fetch peek) in
def front : List (String × Bool) :=
  (Http.Loopback.ofSchema (Web.router testOrigin) (cmdHandler config).run ChatDb.empty).session do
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
    let noOrigin ← fetch (formPost [("line", "cross")] [("content-type", "application/x-www-form-urlencoded")])
    let htmxReadsFail ← peek fun lb =>
      ({ lb with runQuery := fun _ _ _ => .failed .unavailable }.send (htmxPost [("line", "")])).2
    let missing ← fetch { method := .get, path := ["missing"] }
    let wrongMethod ← fetch { method := .get, path := ["say"] }
    -- Two lines are said above, and the room keeps two: one more deletes the oldest.
    let atMost ← peek fun lb => lb.db.lines.size
    let last ← fetch (formPost [("line", "one more")])
    let kept ← peek fun lb => lb.db
    let rendered := (LinesView [lineAt 1 "a", lineAt 2 "<b>"]).render
    return [ ("chat: pinned Day-1 migrations produce ChatDb.schema",
          (migrations.foldl (fun s m => m.schema s) []) == ChatDb.schema),
        ("chat: GET / server-renders its lines in a live region on the page itself, loads live.js, and sends default security headers",
          home0.status == 200
            && page home0 (fun p =>
              (p.byId Web.linesId).any (fun ul => ul.tag == "ul"
                && ul.attr? "data-lanes-live" == some (Web.Routes.home.link ())
                && (ul.attr? "data-lanes-version").isSome)
              && (p.elements "script").any (·.attr? "src" == some Http.Live.scriptAsset.url))
            && home0.header? "x-content-type-options" == some "nosniff"),
        ("chat: GET /style.css serves the stylesheet the page links, and the page loads the htmx it serves",
          css.status == 200 && shows (text css) "#lines" && htmxJs.status == 200
            && page home0 (fun p =>
              (p.elements "link").any (·.attr? "href" == some Web.stylesheet.url)
                && (p.elements "script").any (·.attr? "src" == some Hx.script.url)
                && (p.formFor? Web.Routes.say ()).any (·.has (Hx.request Web.Routes.say ()))
                && p.missingTargets.isEmpty)),
        ("chat: POST /say from a form redirects (303) to the page, which shows the line at once",
          formOk.status == 303 && formOk.header? "location" == some (Web.Routes.home.link ())
            && linesOf afterForm [(Web.lineId (lid 1), "hi")]),
        ("chat: POST /say from htmx answers an empty form (200), and the page shows the line at once",
          htmxOk.status == 200 && htmxOk.header? "hx-redirect" == none
            && page htmxOk (fun p => (p.elements "html").isEmpty
              && (p.byId Web.fieldId).any (·.attr? "value" == some ""))
            && linesOf afterHtmx [(Web.lineId (lid 1), "hi"), (Web.lineId (lid 2), "hello")]),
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
        ("chat: a cross-origin POST is 403, GET /say 405, and an unknown path 404",
          noOrigin.status == 403 && wrongMethod.status == 405 && missing.status == 404),
        ("chat: the room keeps its latest config.kept lines: the line said past them deletes the oldest",
          atMost == config.kept.val && last.status == 303 && kept.lines.size == config.kept.val
            && (kept.lines.get ⟨1, by decide⟩).isNone
            && (kept.lines.get ⟨2, by decide⟩).isSome
            && ((kept.lines.get ⟨3, by decide⟩).map (·.body)) == some "one more"),
        ("chat: LinesView renders keyed <li> items and escapes HTML",
          page rendered (fun p => (p.elements "li").map (fun e => (e.attr? "id", e.text))
            == [(some (Web.lineId (lid 1)).name, "a"), (some (Web.lineId (lid 2)).name, "<b>")])
            && !shows rendered "<b>") ]

/-- A room whose latest line has the greatest `Int64`: no id is left for another. -/
def lastRoom : ChatDb :=
  { lines := TableMap.empty.upsert ⟨Int64.maxValue, by decide⟩ (lineAt Int64.maxValue "the last") }

open Http.Loopback (fetch peek) in
def noIdLeft : List (String × Bool) :=
  (Http.Loopback.ofSchema (Web.router testOrigin) (cmdHandler config).run lastRoom).session do
    let plain ← fetch (formPost [("line", "past the last")])
    let htmx ← fetch (htmxPost [("line", "past the last")])
    let stored ← peek fun lb => lb.db.lines.size
    return [("chat: a room with no id left answers the form 422 with why, on the page or alone to htmx, and stores nothing",
      plain.status == 422 && page plain (fun p => (p.elements "html").length == 1 && (p.byId Web.linesId).isSome)
        && shows (text plain) "the room has no id left for a line"
        && htmx.status == 422 && page htmx (fun p => (p.elements "html").isEmpty && (p.byId Web.sayId).isSome)
        && shows (text htmx) "the room has no id left for a line"
        && stored == 1)]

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
      if e.event == some "watching" && !(← said.get) then
        said.set true
        discard <| say a s)
  let told := events.any (·.event == some "changed")
  let shown := showsLine (← Http.Client.fetch b getHome) s
  return (told, shown)

def servedInMemory : IO (List (String × Bool)) := do
  let db ← Memory.Database.new (migrations := migrations)
  let .ok () ← db.declareSchema ChatDb.schema
    | db.close; return [("chat: memory schema declared", false)]
  let server ← serve (db.store ChatDb ChatError liveTables) [key]
    { listen := db.listen } { port := 0, cores := 1, poll_ms := 20 }
  let port := server.port
  let home0 ← Http.Client.fetch port getHome
  let hydrated := (home0.header? Http.Live.tokenHeader).isSome
    && page home0 (·.byId Web.linesId |>.any (·.attr? "data-lanes-token" |>.isSome))
  let refused ← Http.Client.fetch port (formPost [])
  let refusedStill := refused.status == 422 && (refused.header? Http.Live.tokenHeader).isNone
    && page refused (·.byId Web.linesId |>.any (·.attr? "data-lanes-live" |>.isNone))
  let r ← say port "hi"
  let home1 ← Http.Client.fetch port getHome
  let (told, shown) ← tellsAcross port port "again"
  Lanes.block server.stop
  db.close
  return [
    ("chat: GET / hydrates the live watch token on initial SSR", hydrated),
    ("chat: a refused line's page, to a browser without htmx, which runs no script, shows the lines and is not live", refusedStill),
    ("chat: a line said over HTTP is immediately visible on the page",
      r.status == 303 && showsLine home1 "hi"),
    ("chat: a line said is told on the page's live route, which then shows it", told && shown)]

/-- The room served on SQLite, then started again on the same file: it pushes live updates, and
what it stored is there after the restart. The file's directory is removed however it ends. -/
def onSqlite : IO (List (String × Bool)) := do
  let dir ← IO.FS.createTempDir
  let path := (dir / "chat_sqlite.db").toString
  let sqliteMigrations := Db.Migration.sqliteFiles migrations
  try
    let sq1 ← Sqlite.Database.open path sqliteMigrations
    let ps1 ← (sq1.prepareSchema ChatDb.schema).block
    unless ps1.isEmpty do
      sq1.close
      return [(s!"chat: sqlite prepareSchema: {ps1}", false)]
    let srv1 ← serve (sq1.store ChatDb ChatError liveTables) [key]
      { listen := sq1.listen } { port := 0, cores := 1, poll_ms := 20 }
    let r ← say srv1.port "hi-sqlite"
    let (told, shown) ← tellsAcross srv1.port srv1.port "live-sqlite"
    Lanes.block srv1.stop
    sq1.close
    let sq2 ← Sqlite.Database.open path sqliteMigrations
    let ps2 ← (sq2.prepareSchema ChatDb.schema).block
    let srv2 ← serve (sq2.store ChatDb ChatError liveTables) [key]
      { listen := sq2.listen } { port := 0, cores := 1, poll_ms := 20 }
    let kept ← Http.Client.fetch srv2.port getHome
    Lanes.block srv2.stop
    sq2.close
    return [
      ("chat: served on SQLite via Migration.sqliteFiles pushes live updates and persists across restart",
        ps2.isEmpty && r.status == 303 && told && shown
          && showsLine kept "hi-sqlite" && showsLine kept "live-sqlite")]
  finally
    IO.FS.removeDirAll dir

def onPostgres : IO (List (String × Bool)) :=
  Postgres.Testing.withServer "chat on PostgreSQL" fun client => do
    let pgMigrations := Db.Migration.postgresFiles migrations
    let errors ← (Postgres.Database.once client (Postgres.reset ChatDb.schema (pgMigrations.map (·.1)))).block
    unless errors.isEmpty do return [(s!"chat: the tables are dropped: {errors}", false)]
    let startInstance : IO (Option (UInt16 × Std.Async.Async Unit)) := do
      let db ← Postgres.Database.open
        { pool := ← Postgres.Pool.new client, migrations := pgMigrations
          live := { poll_ms := 30 } }
      let ps ← (db.prepareSchema ChatDb.schema liveTables).block
      unless ps.isEmpty do
        Lanes.block db.close
        return none
      let server ← serve (db.store ChatDb ChatError liveTables) [key]
        { listen := db.listen } { port := 0, cores := 1, poll_ms := 20 }
      return some (server.port, do server.stop; db.close)
    let instA ← startInstance
    let instB ← startInstance
    let (result, stops) ← match instA, instB with
      | some (a, stopA), some (b, stopB) =>
        let r ← tellsAcross a b "hi-from-instance-a"
        let immediate ← say a "second-line"
        let seenOnB := showsLine (← Http.Client.fetch b getHome) "second-line"
        pure (r.1 && r.2 && immediate.status == 303 && seenOnB, [stopA, stopB])
      | a?, b? =>
        pure (false, (a?.map (·.2)).toList ++ (b?.map (·.2)).toList)
    for s in stops do Lanes.block s
    return [("chat: on two instances of one PostgreSQL, a line said on one is immediately visible and "
      ++ "pushed to the other's live page", result)]

def main (args : List String) : IO UInt32 := do
  if let some find := Find.command args Chat.ServiceTests.searches then return ← find
  Lanes.Testing.report args
    ([← Lanes.Testing.build "the proofs, their axiom gate, and the theorems applied to the runs checked" ["Proofs.Axioms", "Proofs.Checked"]]
      ++ Lanes.Testing.Result.tests (front ++ noIdLeft ++ (← servedInMemory) ++ (← onSqlite) ++ (← onPostgres))
      ++ [Chat.ServiceTests.modelCheck, Chat.ServiceTests.refused]
      ++ Chat.ServiceTests.liveResults
      ++ Chat.ServiceTests.searches.map (·.result))
