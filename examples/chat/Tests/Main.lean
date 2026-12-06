import Chat.Serve
import Lanes.Services.Postgres
import Lanes.Testing

/-!
Run by `lake test`: pure `EffectRouter.Loopback` tests, the proofs and their axiom gate, immediate
read-your-writes & keyset cursor pagination on Memory, and the room served over HTTP on-loop
(`App.serveEffect`) with full-SSR live hydration and live SSE updates (on Memory and across two
independent instances of PostgreSQL when `LANES_POSTGRES` names one).
-/

open Lanes Lanes.Db Chat Chat.Web

def text (r : Http.Response) : String := (String.fromUTF8? r.body).getD ""

def shows (haystack needle : String) : Bool := (haystack.splitOn needle).length > 1

def line (s : String) : Line :=
  if h : s.utf8ByteSize ≤ line_max ∧ '\n' ∉ s.toList ∧ '\x00' ∉ s.toList then ⟨s, h⟩ else ⟨"", by decide⟩

def makeLoopback :
    Http.Effect.Loopback ChatQuery ChatTxn ChatDb Http.Effect.NoExt ChatError where
  router := Web.router
  runQuery m db q :=
    match q.runQuery m db with
    | .ok a => .ok a
    | .error e => .aborted e
  runCmd m ids db t :=
    match t.run m ids 0 db with
    | .ok res => .ok res
    | .error e => .aborted e
  db := ChatDb.empty

/-- Pure front-end tests through `Http.Effect.Loopback`, with no socket: validation, HTML escaping,
immediate read-your-writes, keyset cursor pagination, form vs raw POST, security headers, and
full-SSR page rendering. -/
def front : List (String × Bool) :=
  let lb0 := makeLoopback
  let (lb1, home0) := lb0.send { method := .get, path := [] }
  let (lb2, lines0) := lb1.send { method := .get, path := ["lines"] }
  let (lb3, rawOk) := lb2.send { method := .post, path := ["say"], body := "hi".toUTF8 }
  let (lb4, afterRaw) := lb3.send { method := .get, path := ["lines"] }
  let (lb5, formOk) := lb4.send {
    method := .post, path := ["say"]
    headers := [("content-type", "application/x-www-form-urlencoded")]
    body := (Http.encodeForm [("line", "hello")]).toUTF8 }
  let (lb6, afterForm) := lb5.send { method := .get, path := ["lines"] }
  let (lb7, cursorPage) := lb6.send { method := .get, path := ["lines"], query := [("after", "1")] }
  let (lb8, emptyBad) := lb7.send { method := .post, path := ["say"], body := "".toUTF8 }
  let (lb9, longBad) := lb8.send {
    method := .post, path := ["say"]
    body := (String.ofList (List.replicate (line_max + 1) 'x')).toUTF8 }
  let (lb10, multiBad) := lb9.send { method := .post, path := ["say"], body := "a\nb".toUTF8 }
  let (_, missing) := lb10.send { method := .get, path := ["missing"] }
  let rendered := (LinesView [{ id := 1, body := "a" }, { id := 2, body := "<b>" }]).render
  [ ("chat: GET / server-renders with live region, live.js, and default security headers",
      home0.status == 200 && shows (text home0) "data-lanes-live=\"/lines\""
        && shows (text home0) "/_lanes/live.js"
        && home0.header? "x-content-type-options" == some "nosniff"
        && lines0.status == 200),
    ("chat: POST /say accepts raw text (204) and HTML form posts (303 redirect) with immediate read-your-writes",
      rawOk.status == 204 && shows (text afterRaw) "<li id=\"line-1\">hi</li>"
        && formOk.status == 303 && formOk.header? "location" == some "/"
        && shows (text afterForm) "<li id=\"line-1\">hi</li><li id=\"line-2\">hello</li>"),
    ("chat: GET /lines?after=<cursor> returns keyset-paginated lines strictly after cursor",
      cursorPage.status == 200 && text cursorPage == "<li id=\"line-2\">hello</li>"),
    ("chat: a line that is empty, longer than line_max or on two lines is refused",
      emptyBad.status == 400 && longBad.status == 413 && multiBad.status == 400
        && missing.status == 404),
    ("chat: LinesView renders keyed <li> items and escapes HTML",
      rendered == "<li id=\"line-1\">a</li><li id=\"line-2\">&lt;b&gt;</li>") ]

def key : Auth.Signer := ⟨0, Hmac.Key.of "the chat's tests key".toUTF8⟩

def get (port : UInt16) (path : List String) (query : List (String × String) := []) : IO Http.Response :=
  Http.Client.fetch port { method := .get, path, query }

def say (port : UInt16) (s : String) : IO Http.Response :=
  Http.Client.fetch port { method := .post, path := ["say"], body := s.toUTF8 }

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

def servedInMemory : IO (List (String × Bool)) := do
  let db ← Memory.Database.new
  let .ok () ← db.declareSchema ChatDb.schema
    | return [("chat: memory schema declared", false)]
  let server ← serve (db.effectBackendTxnME ChatDb ChatError liveTables) [key]
    { listen := db.listen } { port := 0, cores := 1, poll_ms := 20 }
  let port := server.port
  IO.sleep 100
  let home0 ← get port []
  let hydrated := (home0.header? Http.Live.tokenHeader).isSome
    && shows (text home0) "data-lanes-token=\""
  let r ← say port "hi"
  -- Immediate read-your-writes: no sequencer polling delay needed.
  let linesNow ← get port ["lines"]
  let firstId :=
    match (text linesNow).splitOn "id=\"line-" with
    | _ :: rest :: _ => (rest.splitOn "\"").headD ""
    | _ => ""
  let home1 ← get port []
  let (told, shown) ← tellsAcross port port "again"
  let afterFirst ← get port ["lines"] [("after", firstId)]
  Lanes.block server.stop
  return [
    ("chat: GET / hydrates the live watch token on initial SSR", hydrated),
    ("chat: a line said over HTTP is immediately visible on /lines and /",
      r.status == 204 && shows (text linesNow) ">hi</li>" && shows (text home1) ">hi</li>"),
    ("chat: a line said is told on the page's live route, which then shows it", told && shown),
    ("chat: GET /lines?after=<cursor> returns lines strictly after the first id over HTTP",
      !firstId.isEmpty && afterFirst.status == 200
        && shows (text afterFirst) ">again</li>" && !shows (text afterFirst) ">hi</li>")]

def onPostgres : IO (List (String × Bool)) := do
  let some spec ← IO.getEnv "LANES_POSTGRES"
    | return ← Lanes.Testing.skip "chat on PostgreSQL" .postgres
  let [host, portText] := spec.splitOn ":" | return [("LANES_POSTGRES is host:port", false)]
  let client : Postgres.Client.Config :=
    { host, port := (portText.toNat?.getD 5432).toUInt16, sslmode := .disable,
      conn := { user := "lanes_trust", database := "lanes_test" } }
  let errors ← (Postgres.Typed.reset client ChatDb.schema (postgresMigrations.map (·.1))).block
  unless errors.isEmpty do return [(s!"chat: the tables are dropped: {errors}", false)]
  let startInstance : IO (Option (UInt16 × Std.Async.Async Unit)) := do
    let db : Postgres.Database :=
      { pool := ← Postgres.Pool.new client, migrations := postgresMigrations
        live := { poll_ms := 30 } }
    let ps ← (db.prepareSchema ChatDb.schema liveTables).block
    unless ps.isEmpty do
      Lanes.block db.close
      return none
    let server ← serve (db.effectBackendTxnME ChatDb ChatError liveTables) [key]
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
    ([← Lanes.Testing.build "the proofs and their axiom gate" ["Proofs.Axioms"]]
      ++ Lanes.Testing.Result.tests (front ++ (← servedInMemory) ++ (← onPostgres)))
