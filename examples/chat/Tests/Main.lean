import Chat.Web
import Lanes.Services.Postgres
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

def text (r : Http.Response) : String := (String.fromUTF8? r.body).getD ""

def shows (haystack needle : String) : Bool := (haystack.splitOn needle).length > 1

def testOrigin : String := "http://127.0.0.1:8080"

def serve (store : Db.Store ChatDb ChatError) (keys : List Auth.Signer)
    (announcements : Db.Announcements) (config : Http.ServerConfig) : IO Http.Running :=
  App.start spec (Web.router testOrigin) store config
    { live := { keys, origin := some testOrigin }, announcements := some announcements }

def front : List (String × Bool) :=
  let lb0 := Http.Loopback.ofSchema (Web.router testOrigin) cmdHandler.run ChatDb.empty
  let (lb1, home0) := lb0.send { method := .get, path := [] }
  let (lb2, lines0) := lb1.send { method := .get, path := ["lines"] }
  let (_, css) := lb1.send { method := .get, path := ["style.css"] }
  let (lb3, rawOk) := lb2.send {
    method := .post, path := ["say"]
    headers := [("origin", testOrigin)], body := "hi".toUTF8 }
  let (lb4, afterRaw) := lb3.send { method := .get, path := ["lines"] }
  let (lb5, formOk) := lb4.send {
    method := .post, path := ["say"]
    headers := [("origin", testOrigin), ("content-type", "application/x-www-form-urlencoded")]
    body := (Http.encodeForm [("line", "hello")]).toUTF8 }
  let (lb6, afterForm) := lb5.send { method := .get, path := ["lines"] }
  let (lb7, cursorPage) := lb6.send { method := .get, path := ["lines"], query := [("after", "1")] }
  let (lb8, emptyBad) := lb7.send {
    method := .post, path := ["say"]
    headers := [("origin", testOrigin)], body := "".toUTF8 }
  let (lb9, missingFormField) := lb8.send {
    method := .post, path := ["say"]
    headers := [("origin", testOrigin), ("content-type", "application/x-www-form-urlencoded")]
    body := (Http.encodeForm []).toUTF8 }
  let (lb10, longBad) := lb9.send {
    method := .post, path := ["say"]
    headers := [("origin", testOrigin)]
    body := (String.ofList (List.replicate (line_max + 1) 'x')).toUTF8 }
  let (lb11, multiBad) := lb10.send {
    method := .post, path := ["say"]
    headers := [("origin", testOrigin)], body := "a\nb".toUTF8 }
  let (lb12, noOrigin) := lb11.send { method := .post, path := ["say"], body := "cross".toUTF8 }
  let (_, missing) := lb12.send { method := .get, path := ["missing"] }
  let wsReq (orig : Option String) : Http.Request :=
    { method := .get, path := ["ws"]
      headers :=
        [("upgrade", "websocket"), ("connection", "Upgrade"),
         ("sec-websocket-key", "dGhlIHNhbXBsZSBub25jZQ=="), ("sec-websocket-version", "13")]
        ++ (orig.map fun o => [("origin", o)]).getD [] }
  let (lb13, wsCross) := lb12.connectWs (wsReq (some "http://evil.example"))
  let (lb14, wsNotUpgrade) := lb13.connectWs { method := .get, path := ["ws"], headers := [("origin", testOrigin)] }
  let (lb15, wsA?) := lb14.connectWs (wsReq (some testOrigin))
  let (lb16, wsB?) := lb15.connectWs (wsReq (some testOrigin))
  let wsOk := match wsA?, wsB? with
    | .ok (connA, initA), .ok (connB, initB) =>
      let (lb17, connA, repliesA) := connA.send lb16 (.text "from-ws")
      let (_, pushedB) := connB.pollWatch lb17
      let (_, connA, badReply) := connA.send lb17 (.text "bad\nline")
      let (_, connA, _) := connA.send lb17 (.binary "bin".toUTF8)
      initA.length == 2 && initB.length == 2
        && repliesA.any (fun | .text s => shows s "from-ws" | _ => false)
        && pushedB.any (fun | .text s => shows s "from-ws" | _ => false)
        && badReply.any (fun | .text s => shows s "one line" | _ => false)
        && connA.closed && connA.closeCode == some 1003
    | _, _ => false
  let rendered := (LinesView [{ id := 1, body := "a" }, { id := 2, body := "<b>" }]).render
  [ ("chat: pinned Day-1 migrations produce ChatDb.schema",
      (migrations.foldl (fun s m => m.schema s) []) == ChatDb.schema),
    ("chat: GET / server-renders with live region, live.js, and default security headers",
      home0.status == 200 && shows (text home0) "data-lanes-live=\"/lines\""
        && shows (text home0) "/_lanes/live.js"
        && home0.header? "x-content-type-options" == some "nosniff"
        && lines0.status == 200),
    ("chat: GET /style.css serves the stylesheet the page links",
      css.status == 200 && shows (text home0) "href=\"/style.css\"" && shows (text css) "#lines"),
    ("chat: POST /say accepts raw text (204) and HTML form posts (303 redirect) with immediate read-your-writes",
      rawOk.status == 204 && rawOk.headers.isEmpty && shows (text afterRaw) "<li id=\"line-1\">hi</li>"
        && formOk.status == 303 && formOk.header? "location" == some "/"
        && shows (text afterForm) "<li id=\"line-1\">hi</li><li id=\"line-2\">hello</li>"),
    ("chat: GET /lines?after=<cursor> returns keyset-paginated lines strictly after cursor",
      cursorPage.status == 200 && text cursorPage == "<li id=\"line-2\">hello</li>"),
    ("chat: a line that is empty, missing from form, longer than line_max or on two lines is refused, and cross-origin POST is 403",
      emptyBad.status == 400 && missingFormField.status == 400 && longBad.status == 413
        && multiBad.status == 400 && noOrigin.status == 403 && missing.status == 404),
    ("chat: /ws rejects cross-origin (403) and non-upgrade (400), and runs bidirectional JSON frames + watch push",
      (match wsCross with | .error r => r.status == 403 | .ok _ => false)
        && (match wsNotUpgrade with | .error r => r.status == 400 | .ok _ => false)
        && wsOk),
    ("chat: LinesView renders keyed <li> items and escapes HTML",
      rendered == "<li id=\"line-1\">a</li><li id=\"line-2\">&lt;b&gt;</li>") ]

def key : Auth.Signer := ⟨0, Hmac.Key.of "the chat's tests key, thirty-two bytes or more of it".toUTF8⟩

def get (port : UInt16) (path : List String) (query : List (String × String) := []) : IO Http.Response :=
  Http.Client.fetch port { method := .get, path, query }

def say (port : UInt16) (s : String) : IO Http.Response :=
  Http.Client.fetch port {
    method := .post, path := ["say"]
    headers := [("origin", testOrigin)], body := s.toUTF8 }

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

/-- On `a`'s port a line is said once a stream on `b`'s port watches the route: whether the stream
was told it changed, and whether `b` immediately shows the line after. -/
def tellsAcross (a b : UInt16) (s : String) : IO (Bool × Bool) := do
  let first ← get b ["lines"]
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
  let shown := shows (text (← get b ["lines"])) s
  return (told, shown)

private def wsMaskedText (s : String) : ByteArray :=
  WebSocket.encode { fin := true, opcode := .text, mask := some #v[1, 2, 3, 4], payload := s.toUTF8 }

private def wsDecodeFrames (bytes : ByteArray) : List WebSocket.Frame := Id.run do
  let mut out := []
  let mut rest := bytes
  for _ in [0:bytes.size] do
    match WebSocket.decode { maxPayload := 1 <<< 20, maxMessage := 1 <<< 20 } rest (some false) with
    | .frame f n =>
      out := out ++ [f]
      rest := rest.extract n rest.size
    | _ => break
  return out

open Std Std.Async in
def wsLiveCheck (port : UInt16) : IO Bool := do
  let run : Async Bool := do
    let sock ← TCP.Socket.Client.mk
    sock.connect (.v4 ⟨.ofParts 127 0 0 1, port⟩)
    let reqWire := WebSocket.upgradeWire "127.0.0.1" ["ws"] "dGhlIHNhbXBsZSBub25jZQ=="
      [("Origin", testOrigin)]
    sock.send (reqWire ++ wsMaskedText "from-live-ws")
    let splitHead (b : ByteArray) : Option (String × ByteArray) := Id.run do
      for i in [0:b.size] do
        if i + 3 < b.size && b[i]! == 13 && b[i+1]! == 10 && b[i+2]! == 13 && b[i+3]! == 10 then
          let head := (String.fromUTF8? (b.extract 0 (i + 4))).getD ""
          return some (head, b.extract (i + 4) b.size)
      return none
    let mut buf := ByteArray.empty
    for _ in [0:20] do
      let chunk? ← Async.race (sock.recv? 4096) (do Async.sleep 1000; return none)
      match chunk? with
      | some b =>
        buf := buf ++ b
        if let some (_, rest) := splitHead buf then
          let texts := (wsDecodeFrames rest).filterMap fun f =>
            if f.opcode == .text then String.fromUTF8? f.payload else none
          if texts.any (fun s => shows s "from-live-ws") then break
      | none => break
    let ok := match splitHead buf with
      | none => false
      | some (headStr, rest) =>
        let texts := (wsDecodeFrames rest).filterMap fun f =>
          if f.opcode == .text then String.fromUTF8? f.payload else none
        headStr.startsWith "HTTP/1.1 101"
          && texts.any (fun s => shows s "hi")
          && texts.any (fun s => shows s "from-live-ws")
    try sock.shutdown catch _ => pure ()
    return ok
  Lanes.block run

def servedInMemory : IO (List (String × Bool)) := do
  let db ← Memory.Database.new (migrations := migrations)
  let .ok () ← db.declareSchema ChatDb.schema
    | db.close; return [("chat: memory schema declared", false)]
  let server ← serve (db.store ChatDb ChatError liveTables) [key]
    { listen := db.listen } { port := 0, cores := 1, poll_ms := 20 }
  let port := server.port
  IO.sleep 100
  let home0 ← get port []
  let hydrated := (home0.header? Http.Live.tokenHeader).isSome
    && shows (text home0) "data-lanes-token=\""
  let r ← say port "hi"
  let linesNow ← get port ["lines"]
  let firstId :=
    match (text linesNow).splitOn "id=\"line-" with
    | _ :: rest :: _ => (rest.splitOn "\"").headD ""
    | _ => ""
  let home1 ← get port []
  let (told, shown) ← tellsAcross port port "again"
  let afterFirst ← get port ["lines"] [("after", firstId)]
  let wsLiveOk ← wsLiveCheck port
  let linesAfterWs ← get port ["lines"]
  Lanes.block server.stop
  db.close
  return [
    ("chat: GET / hydrates the live watch token on initial SSR", hydrated),
    ("chat: a line said over HTTP is immediately visible on /lines and /",
      r.status == 204 && shows (text linesNow) ">hi</li>" && shows (text home1) ">hi</li>"),
    ("chat: a line said is told on the page's live route, which then shows it", told && shown),
    ("chat: GET /lines?after=<cursor> returns lines strictly after the first id over HTTP",
      !firstId.isEmpty && afterFirst.status == 200
        && shows (text afterFirst) ">again</li>" && !shows (text afterFirst) ">hi</li>"),
    ("chat: live /ws upgrades (101), streams initial lines, commits a frame, and shows it on /lines",
      wsLiveOk && shows (text linesAfterWs) ">from-live-ws</li>")]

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
    let srv1 ← serve (sq1.store ChatDb ChatError liveTables) [key]
      { listen := sq1.listen } { port := 0, cores := 1, poll_ms := 20 }
    IO.sleep 50
    let r ← say srv1.port "hi-sqlite"
    let (told, shown) ← tellsAcross srv1.port srv1.port "live-sqlite"
    Lanes.block srv1.stop
    sq1.close
    let sq2 ← Sqlite.Database.open path sqliteMigrations
    let ps2 ← (sq2.prepareSchema ChatDb.schema).block
    let srv2 ← serve (sq2.store ChatDb ChatError liveTables) [key]
      { listen := sq2.listen } { port := 0, cores := 1, poll_ms := 20 }
    let kept ← get srv2.port ["lines"]
    Lanes.block srv2.stop
    sq2.close
    cleanup
    return [
      ("chat: served on SQLite via Migration.sqliteFiles pushes live updates and persists across restart",
        ps2.isEmpty && r.status == 204 && told && shown
          && shows (text kept) ">hi-sqlite</li>" && shows (text kept) ">live-sqlite</li>")]
  catch e =>
    cleanup
    throw e

def onPostgres : IO (List (String × Bool)) := do
  let some pgSpec ← IO.getEnv "LANES_POSTGRES"
    | return ← Lanes.Testing.skip "chat on PostgreSQL" .postgres
  let [host, portText] := pgSpec.splitOn ":" | return [("LANES_POSTGRES is host:port", false)]
  let client : Postgres.Client.Config :=
    { host, port := (portText.toNat?.getD 5432).toUInt16, sslmode := .disable,
      conn := { user := "lanes_trust", database := "lanes_test" } }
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
      IO.sleep 300
      let r ← tellsAcross a b "hi-from-instance-a"
      let immediate ← say a "second-line"
      let seenOnB := shows (text (← get b ["lines"])) "second-line"
      pure (r.1 && r.2 && immediate.status == 204 && seenOnB, [stopA, stopB])
    | a?, b? =>
      pure (false, (a?.map (·.2)).toList ++ (b?.map (·.2)).toList)
  for s in stops do Lanes.block s
  return [("chat: on two instances of one PostgreSQL, a line said on one is immediately visible and "
    ++ "pushed to the other's live route", result)]

def main (args : List String) : IO UInt32 := do
  Lanes.Testing.report args
    ([← Lanes.Testing.build "the proofs and their axiom gate" ["Proofs.Axioms"],
      Chat.ServiceTests.result]
      ++ Chat.ServiceTests.liveResults
      ++ Lanes.Testing.Result.tests (front ++ (← servedInMemory) ++ (← onSqlite) ++ (← onPostgres)))
