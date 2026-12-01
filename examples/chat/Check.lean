import Chat.Serve
import Chat.Store
import Lanes.Testing

/-!
Run by `lake test`. The front: what the bridge makes of requests, and of the room's answers; the
program on the store in memory: a line said is shown only once numbered, in the order said; and
the room served: a line said over HTTP is numbered by the sequencer and told on the page's live
route, on the store in memory and, when `LANES_POSTGRES` names a server, from one instance of one
PostgreSQL to the other.
-/

open Lanes Lanes.Db Chat Chat.Web

def req (method : Http.Method) (path : List String) (body : String := "") : Http.Request :=
  { method, path, body := body.toUTF8 }

def refusedWith (status : Nat) : Except Http.Response (Relay.In Request Answer) → Bool
  | .error r => r.status == status
  | .ok _ => false

def isRecent : Except Http.Response (Relay.In Request Answer) → Bool
  | .ok (.request 1 .recent) => true
  | .ok _ | .error _ => false

def saidLine : Except Http.Response (Relay.In Request Answer) → Option String
  | .ok (.request _ (.say l)) => some l.val
  | .ok _ | .error _ => none

def front : List (String × Bool) :=
  [("chat: the page, the live route and a line said are what the bridge makes of their requests",
      refusedWith 200 (decode 1 (req .get []))
        && isRecent (decode 1 (req .get ["lines"]))
        && saidLine (decode 1 (req .post ["say"] "hi")) == some "hi"),
    ("chat: a line that is empty, longer than line_max or on two lines is refused",
      refusedWith 400 (decode 1 (req .post ["say"] ""))
        && refusedWith 413 (decode 1 (req .post ["say"] (String.ofList (List.replicate (line_max + 1) 'x'))))
        && refusedWith 413 (decode 1 (req .post ["say"] "a\nb"))),
    ("chat: the lines shown are their bodies, a line each",
      shown [{ seq := 1, row := (5, "a") }, { seq := 2, row := (3, "b") }] == "a\nb\n")]

def line (s : String) : Line :=
  if h : s.utf8ByteSize ≤ line_max ∧ '\n' ∉ s.toList then ⟨s, h⟩ else ⟨"", by decide⟩

def bodies : Result Answer → List String
  | .committed (.lines ns) => ns.map (·.row.2)
  | .committed .taken | .committed (.numbered _) | .failed _ | .unknown => []

def inStore : IO (List (String × Bool)) := do
  let db ← Memory.Database.new
  let .ok calls ← (db.start program).block | return [("chat: the store takes the room's tables", false)]
  discard <| (calls.call (.say (line "a"))).block
  discard <| (calls.call (.say (line "b"))).block
  let before ← (calls.call .recent).block
  let n ← (calls.call (.number 64)).block
  let after ← (calls.call .recent).block
  return [("chat: a line said is shown only once numbered, then in the order said",
    bodies before == [] && numbered n == some 2 && bodies after == ["a", "b"])]

def idle : IO (List (String × Bool)) := do
  let db ← Memory.Database.new
  let .ok calls ← (db.start program).block | return [("chat: the store takes the room's tables", false)]
  let count ← IO.mkRef 0
  let stop ← Sequencer.start { wake_ms := 200 }
    (fun n => do count.modify (· + 1); return numbered (← calls.call (.number n))) db.written.wait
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

def text (r : Http.Response) : String := (String.fromUTF8? r.body).getD ""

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
  let shows ← within 3000 do return ((text (← get b ["lines"])).splitOn "\n").contains s
  return (told, shows)

def servedInMemory : IO (List (String × Bool)) := do
  let db ← Memory.Database.new
  let .ok server ← (serve db [key] db.written.wait { port := 0, poll_ms := 20 } { wake_ms := 200 }).block
    | return [("chat: the room is served on the store in memory", false)]
  let some port := server.port | return [("chat: the room listens", false)]
  -- The first tick after the start resyncs every watch.
  IO.sleep 300
  let r ← say port "hi"
  let numbered ← within 3000 do return text (← get port ["lines"]) == "hi\n"
  let (told, shows) ← tellsAcross port port "again"
  server.stop.block
  return [
    ("chat: a line said over HTTP is taken, numbered by the sequencer and shown", r.status == 204 && numbered),
    ("chat: a line said is told on the page's live route, which then shows it", told && shows)]

def onPostgres : IO (List (String × Bool)) := do
  let some spec ← IO.getEnv "LANES_POSTGRES"
    | return ← Lanes.Testing.skip "chat on PostgreSQL" .postgres
  let [host, portText] := spec.splitOn ":" | return [("LANES_POSTGRES is host:port", false)]
  let client : Postgres.Client.Config :=
    { host, port := (portText.toNat?.getD 5432).toUInt16, sslmode := .disable,
      conn := { user := "lanes_trust", database := "lanes_test" } }
  let some ch := Postgres.Listen.Channel.of? channel | return [("chat: the staged table's channel", false)]
  let errors ← (Postgres.Typed.reset client messages.tables [migration.1] [ids]).block
  unless errors.isEmpty do return [(s!"chat: the tables are dropped: {errors}", false)]
  let stops ← IO.mkRef ([] : List (Std.Async.Async Unit))
  let start : IO (Option UInt16) := do
    let db : Postgres.Database :=
      { pool := ← Postgres.Pool.new client, migrations := [migration], source := some (← Postgres.Typed.Source.new ids) }
    let l ← Postgres.Listen.start { client, channel := ch, retry_ms := 200 }
    let .ok server ← (serve db [key] l.wait { port := 0, poll_ms := 20 } { wake_ms := 200 }).block | return none
    stops.modify ([server.stop, l.stop] ++ ·)
    return server.port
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
    (Lanes.Testing.Result.tests (front ++ (← inStore) ++ (← idle) ++ (← servedInMemory) ++ (← onPostgres)))
