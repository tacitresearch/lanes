import Chat.Serve
import Lanes.Services.Postgres
import Lanes.Testing

/-!
Run by `lake test`: pure router loopback tests, the proofs and their axiom gate, the program on the
store in memory (a line said is shown only once numbered, in the order said), and the room served
over HTTP (full-SSR live hydration, a line said numbered by the decoupled sequencer and announced on
the live route, on the store in memory and across two instances of PostgreSQL when `LANES_POSTGRES`
names one).
-/

open Lanes Lanes.Db Chat Chat.Web

def text (r : Http.Response) : String := (String.fromUTF8? r.body).getD ""

def shows (haystack needle : String) : Bool := (haystack.splitOn needle).length > 1

def line (s : String) : Line :=
  if h : s.utf8ByteSize ≤ line_max ∧ '\n' ∉ s.toList then ⟨s, h⟩ else ⟨"", by decide⟩

def bodies : Result Answer → List String
  | .committed (.lines ns) => ns.map (·.row.body)
  | .committed .taken | .failed _ | .unknown => []

def numbered : Result Nat → Option Nat
  | .committed k => some k
  | .failed _ | .unknown => none

/-- Pure front-end tests through `Http.RouterLoopback`, with no socket: validation, HTML escaping,
form vs raw POST, security headers, and full-SSR page rendering. -/
def front : List (String × Bool) :=
  let lb0 := Http.RouterLoopback.program Web.router program
  let (lb1, home) := lb0.get Routes.home ()
  let (lb2, linesResp) := lb1.get Routes.lines ()
  let (lb3, rawOk) := lb2.send { method := .post, path := ["say"], body := "hi".toUTF8 }
  let (lb4, formOk) := lb3.postForm Routes.say () [("line", "hello")]
  let (lb5, emptyBad) := lb4.send { method := .post, path := ["say"], body := "".toUTF8 }
  let (lb6, longBad) := lb5.send {
    method := .post, path := ["say"]
    body := (String.ofList (List.replicate (line_max + 1) 'x')).toUTF8 }
  let (lb7, multiBad) := lb6.send { method := .post, path := ["say"], body := "a\nb".toUTF8 }
  let (_, missing) := lb7.send { method := .get, path := ["missing"] }
  let rendered := (LinesView [{ seq := 1, row := { id := 5, body := "a" } },
    { seq := 2, row := { id := 3, body := "<b>" } }]).render
  [ ("chat: GET / server-renders with live region, live.js, and default security headers",
      home.status == 200 && shows (text home) "data-lanes-live=\"/lines\""
        && shows (text home) "/_lanes/live.js"
        && home.header? "x-content-type-options" == some "nosniff"
        && linesResp.status == 200),
    ("chat: POST /say accepts raw text (204) and HTML form posts (303 redirect)",
      rawOk.status == 204 && formOk.status == 303 && formOk.header? "location" == some "/"),
    ("chat: a line that is empty, longer than line_max or on two lines is refused",
      emptyBad.status == 400 && longBad.status == 413 && multiBad.status == 400
        && missing.status == 404),
    ("chat: LinesView renders keyed <li> items and escapes HTML",
      rendered == "<li id=\"line-1\">a</li><li id=\"line-2\">&lt;b&gt;</li>") ]

def inStore : IO (List (String × Bool)) := do
  let db ← Memory.Database.new
  let .ok calls ← (db.start program).block | return [("chat: the store takes the room's tables", false)]
  let .ok seq ← (db.start messages.program).block | return [("chat: the store takes the sequencer's program", false)]
  discard <| (calls.call (.say (line "a"))).block
  discard <| (calls.call (.say (line "b"))).block
  let before ← (calls.call .recent).block
  let n ← (seq.call 64).block
  let after ← (calls.call .recent).block
  return [("chat: a line said is shown only once numbered, then in the order said",
    bodies before == [] && numbered n == some 2 && bodies after == ["a", "b"])]

def idle : IO (List (String × Bool)) := do
  let db ← Memory.Database.new
  let .ok seq ← (db.start messages.program).block | return [("chat: the store takes the sequencer's program", false)]
  let count ← IO.mkRef 0
  let stop ← Sequencer.start { wake_ms := 200 }
    (fun n => do count.modify (· + 1); return numbered (← seq.call n)) db.written.wait
  IO.sleep 1000
  stop
  let n ← count.get
  return [("chat: an idle sequencer on the store in memory calls only at its timer, not woken by its own calls",
    1 ≤ n && n ≤ 7)]

def within (ms : Nat) (p : IO Bool) : IO Bool := do
  for _ in [0:ms / 20] do
    if ← p then return true
    IO.sleep 20
  p

def key : Auth.Signer := ⟨0, Hmac.Key.of "the chat's tests key".toUTF8⟩

def get (port : UInt16) (path : List String) : IO Http.Response :=
  Http.Client.fetch port { method := .get, path }

def say (port : UInt16) (s : String) : IO Http.Response :=
  Http.Client.fetch port { method := .post, path := ["say"], body := s.toUTF8 }

/-- On `a`'s port a line is said once a stream on `b`'s port watches the route: whether the stream
was told it changed, and whether `b` shows the line after. -/
def tellsAcross (a b : UInt16) (s : String) : IO (Bool × Bool) := do
  let first ← get b ["lines"]
  let token := (first.header? Http.Live.tokenHeader).getD ""
  let said ← IO.mkRef false
  let events ← Http.Client.events b { method := .get, path := Http.Live.streamPath, query := [("w", token)] }
    (fun es => es.any (·.event == some "changed")) (timeout_ms := 5000)
    (onEvent := fun e => do
      if e.event == some "watching" && !(← said.get) then
        said.set true
        discard <| say a s)
  let told := events.any (·.event == some "changed")
  let shown ← within 3000 do return shows (text (← get b ["lines"])) s
  return (told, shown)

def servedInMemory : IO (List (String × Bool)) := do
  let db ← Memory.Database.new
  let .ok server ← (serve db [key] db.written.wait { port := 0, poll_ms := 20 } { wake_ms := 200 }).block
    | return [("chat: the room is served on the store in memory", false)]
  let port := server.port
  -- The first tick after the start resyncs every watch.
  IO.sleep 300
  let home0 ← get port []
  let hydrated := (home0.header? Http.Live.tokenHeader).isSome
    && shows (text home0) "data-lanes-token=\""
  let r ← say port "hi"
  let numbered ← within 3000 do return shows (text (← get port ["lines"])) ">hi</li>"
  let home1 ← get port []
  let (told, shown) ← tellsAcross port port "again"
  server.stop.block
  return [
    ("chat: GET / hydrates the live watch token on initial SSR", hydrated),
    ("chat: a line said over HTTP is taken, numbered by the sequencer and shown on /lines and /",
      r.status == 204 && numbered && shows (text home1) ">hi</li>"),
    ("chat: a line said is told on the page's live route, which then shows it", told && shown)]

def onPostgres : IO (List (String × Bool)) := do
  let some spec ← IO.getEnv "LANES_POSTGRES"
    | return ← Lanes.Testing.skip "chat on PostgreSQL" .postgres
  let [host, portText] := spec.splitOn ":" | return [("LANES_POSTGRES is host:port", false)]
  let client : Postgres.Client.Config :=
    { host, port := (portText.toNat?.getD 5432).toUInt16, sslmode := .disable,
      conn := { user := "lanes_trust", database := "lanes_test" } }
  let ids : Postgres.Sql.Sequence := { name := "lines_ids", block := 64 }
  let migrations ← Postgres.Typed.readMigrations "migrations"
  let some ch := Postgres.Listen.Channel.of? channel | return [("chat: the staged table's channel", false)]
  let errors ← (Postgres.Typed.reset client messages.tables (migrations.map (·.1)) [ids]).block
  unless errors.isEmpty do return [(s!"chat: the tables are dropped: {errors}", false)]
  let stops ← IO.mkRef ([] : List (Std.Async.Async Unit))
  let start : IO (Option UInt16) := do
    let db : Postgres.Database :=
      { pool := ← Postgres.Pool.new client, migrations, source := some (← Postgres.Typed.Source.new ids) }
    let l ← Postgres.Listen.start { client, channel := ch, retry_ms := 200 }
    let .ok server ← (serve db [key] l.wait { port := 0, poll_ms := 20 } { wake_ms := 200 }).block
      | do l.stop.block; db.close.block; return none
    stops.modify ([server.stop, l.stop, db.close] ++ ·)
    return some server.port
  let ports := [← start, ← start].filterMap id
  IO.sleep 1500
  let result ← match ports with
    | [a, b] => tellsAcross a b "hi"
    | _ => pure (false, false)
  for s in ← stops.get do s.block
  return [("chat: on two instances of one PostgreSQL, a line said on one is numbered and told on the "
    ++ "other's live route, which then shows it", result.1 && result.2)]

def main (args : List String) : IO UInt32 := do
  Lanes.Testing.report args
    ([← Lanes.Testing.build "the proofs and their axiom gate" ["Proofs.Axioms"]]
      ++ Lanes.Testing.Result.tests (front ++ (← inStore) ++ (← idle) ++ (← servedInMemory) ++ (← onPostgres)))
