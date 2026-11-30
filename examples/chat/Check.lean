import Chat.Web
import Lanes.Testing
import Lanes.Services.Postgres

/-!
Run by `lake test`. The room model-checked against itself as the spec, on joins, lines, lines
heard from the feed, leaves and drops in any order (rule 5.1); the front: what the bridge makes
of the requests the server hands it for a socket, and of the rest; and the wiring: a line written
through the store in memory reaches the room as `heard` for each member followed, and for none
that is not; and, when `LANES_POSTGRES` names a server, on two instances of one PostgreSQL.
`Tests/WebSocket.lean` in Lanes gives an input from outside to a room like this one
over a real socket.
-/

open Lanes Lanes.Db Chat Chat.Web

instance : sig.Inspect := {}
instance : (system { members_max := 1 }).Inspect := {}

def requests : List Request :=
  [.join 1, .join 2, .say 3 1 "hi", .heard 1 "hi", .heard 2 "hi", .leave 4 1]

def check : Lanes.Testing.Result :=
  let report := Check.system (system { members_max := 1 })
    { driver := (service { members_max := 1 }).monitored (Driver.anyOrder requests) }
    [ Check.refines "every output is allowed by the spec",
      .always "the room holds at most one member" fun w =>
        let m : State := w.state.state (); m.length ≤ 1,
      .always "a line goes only to sockets that asked to join" fun w =>
        w.state.outbox.all fun
          | .reply req (.line _) => req == 1 || req == 2
          | _ => true,
      .sometimes "a line a member says is written to the feed" fun w =>
        w.state.outbox.any (· == .publish "hi"),
      .sometimes "a line heard is sent to its member" fun w =>
        w.state.outbox.any (· == .reply 1 (.line "hi")),
      .sometimes "a line heard for a socket that is not a member stops its lines" fun w =>
        w.state.outbox.any (· == .unfollow 2),
      .sometimes "a member beyond the bound is refused" fun w =>
        w.state.outbox.any (· == .reply 2 .full) ]
  .check "chat: the room refines itself as the spec, on requests in any order" report
    report.renderSystem

def head : Http.Request :=
  { method := .get, path := ["chat"]
    headers := [("host", "x"), ("upgrade", "websocket"), ("connection", "Upgrade"),
      ("sec-websocket-key", "dGhlIHNhbXBsZSBub25jZQ=="), ("sec-websocket-version", "13")] }

def front : List (String × Bool) :=
  let said := Http.Stream.tag ((WebSocket.Ask.message (.text "hi")).request head 0) 7
  let gone := Http.Stream.tag ((WebSocket.Ask.closed 1001).request head 1) 7
  [ ("the request that opens a socket joins", bridge.decode 3 head matches .ok (.join 3)),
    ("a handshake without its key is refused 400 before the system sees it",
      match bridge.decode 3 { head with headers := head.headers.filter (·.1 != "sec-websocket-key") } with
      | .error r => r.status == 400
      | .ok _ => false),
    ("a line a socket sends is said by that socket", bridge.decode 8 said matches .ok (.say 8 7 "hi")),
    ("a socket that ends leaves", bridge.decode 9 gone matches .ok (.leave 9 7)),
    ("a line for a member is a text to its socket",
      (WebSocket.Send.ofResponse? (encode (.line "hi"))) matches some (.message (.text "hi"))),
    ("a member that is behind is closed",
      (WebSocket.Send.ofResponse? (encode .closed)) matches some (.close 4000 _)),
    ("an output to the store answers no request", (answer (.publish "hi")).isNone),
    ("the page is served", match bridge.decode 1 { method := .get, path := [] } with
      | .error r => r.status == 200
      | .ok _ => false) ]

/-- Until `p` holds, at most `ms`. -/
def within (ms : Nat) (p : IO Bool) : IO Bool := do
  for _ in [0:ms / 10] do
    if ← p then return true
    IO.sleep 10
  return false

def wired : IO (List (String × Bool)) := do
  let db ← Memory.Database.new
  let .ok calls ← (db.start program).block | return [("chat: the store takes the room's feed", false)]
  let heard ← IO.mkRef ([] : List Request)
  let w ← Serve.wire { wake_ms := 200 } calls db.written.wait fun x => do heard.modify (· ++ [x]); pure true
  w.onOutput (.follow 1)
  w.onOutput (.follow 2)
  -- The hub connects a member once its read of the feed's head is answered.
  IO.sleep 300
  w.onOutput (.publish "hi")
  let both ← within 2000 do
    let h ← heard.get
    return h.contains (.heard 1 "hi") && h.contains (.heard 2 "hi")
  w.onOutput (.unfollow 2)
  IO.sleep 100
  w.onOutput (.publish "bye")
  let one ← within 2000 do return (← heard.get).contains (.heard 1 "bye")
  IO.sleep 300
  let none2 := !(← heard.get).contains (.heard 2 "bye")
  w.fanout.stop
  return [("chat: a line written through the store reaches the room for each member followed",
      both),
    ("chat: a member no longer followed is handed no more lines", one && none2)]

/-- Two instances on PostgreSQL, each its own pool and listener: a line written on one reaches the
room of each, for its member. -/
def onPostgres : IO (List (String × Bool)) := do
  let some spec ← IO.getEnv "LANES_POSTGRES"
    | return ← Lanes.Testing.skip "chat on PostgreSQL" .postgres
  let [host, portText] := spec.splitOn ":" | return [("LANES_POSTGRES is host:port", false)]
  let client : Postgres.Client.Config :=
    { host, port := (portText.toNat?.getD 5432).toUInt16, sslmode := .disable,
      conn := { user := "lanes_trust", database := "lanes_test" } }
  let some channel := Postgres.Listen.Channel.of? feed.name | return [("chat: the feed is a channel", false)]
  let errors ← (Postgres.Typed.reset client [feed.table] [migration.1]).block
  unless errors.isEmpty do return [(s!"chat: the tables are dropped: {errors}", false)]
  let heard ← IO.mkRef ([] : List (Nat × Request))
  let start (n : Nat) : IO (Option (Serve.Wired × Postgres.Listen.Listener)) := do
    let db : Postgres.Database := { pool := ← Postgres.Pool.new client, migrations := [migration] }
    let .ok calls ← (db.start program).block | return none
    let l ← Postgres.Listen.start { client, channel, retry_ms := 200 }
    let w ← Serve.wire { wake_ms := 5000 } calls l.wait fun x => do heard.modify (· ++ [(n, x)]); pure true
    return some (w, l)
  let some (a, la) ← start 0 | return [("chat: an instance starts on PostgreSQL", false)]
  let some (b, lb) ← start 1 | return [("chat: a second instance starts on PostgreSQL", false)]
  a.onOutput (.follow 1)
  b.onOutput (.follow 2)
  IO.sleep 500
  a.onOutput (.publish "hi")
  let both ← within 3000 do
    let h ← heard.get
    return h.contains (0, .heard 1 "hi") && h.contains (1, .heard 2 "hi")
  for (w, l) in [(a, la), (b, lb)] do
    w.fanout.stop
    l.stop.block
  return [("chat: on two instances of one PostgreSQL, a line written on one reaches the members of "
    ++ "both, woken by their listeners before their timers", both)]

def main (args : List String) : IO UInt32 := do
  Lanes.Testing.report args (check :: Lanes.Testing.Result.tests (front ++ (← wired) ++ (← onPostgres)))
