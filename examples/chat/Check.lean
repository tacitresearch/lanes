import Chat.Web
import Lanes.Testing
import Lanes.Services.Postgres

/-!
Run by `lake test`. The room model-checked against itself as the spec, on joins, lines, heads,
lines from the feed, leaves and drops in any order (rule 5.1); the front: what the bridge makes
of the requests the server hands it for a socket, and of the rest; what the room is told of the
store's answers; and the room run over its wiring, whose offers to the room are refused every
other time: on the store in memory, and, when `LANES_POSTGRES` names a server, on two instances
of one PostgreSQL. `Tests/WebSocket.lean` in Lanes gives an input from outside to a room like
this one over a real socket.
-/

open Lanes Lanes.Db Chat Chat.Web

instance : sig.Inspect := {}
instance : (system { members_max := 1 }).Inspect := {}

/-- The room checked on `requests` in any order, with the checks every scenario has, and what
`always` and `sometimes` add, each over the members and what the room has yet to send. -/
def roomCheck (name : String) (requests : List Request)
    (always sometimes : List (String × (State → List Out → Bool))) :
    Lanes.Testing.Result :=
  let report := Check.system (system { members_max := 1 })
    { driver := (service { members_max := 1 }).monitored (Driver.anyOrder requests) }
    ([ Check.refines "every output is allowed by the spec",
      .always "the room holds at most one member" fun w =>
        let m : State := w.state.state (); m.length ≤ 1 ]
      ++ always.map (fun (n, p) => .always n fun w => p (w.state.state ()) w.state.outbox)
      ++ sometimes.map (fun (n, p) => .sometimes n fun w => p (w.state.state ()) w.state.outbox))
  .check s!"chat: the room refines itself as the spec, on {name} in any order" report
    report.renderSystem

def lines : Lanes.Testing.Result :=
  roomCheck "lines" [.join 1, .join 2, .say 3 1 "hi", .heard 1 "hi", .heard 2 "hi", .leave 4 1]
    [ ("a line goes to socket 2, which never leaves, only while it is a member",
        fun m o => !o.contains (.reply 2 (.line "hi")) || m.contains 2) ]
    [ ("a line a member says is written to the feed", fun _ o => o.contains (.publish 1 "hi")),
      ("a line of the feed is sent to its member", fun _ o => o.contains (.reply 1 (.line "hi"))),
      ("a line for a socket that is not a member stops its lines",
        fun m o => o.contains (.unfollow 2) && !m.contains 2),
      ("a member beyond the bound is refused", fun _ o => o.contains (.reply 2 .full)) ]

def following : Lanes.Testing.Result :=
  roomCheck "heads and drops" [.join 1, .join 2, .head 1 0, .head 2 0, .drop 1]
    [ ("socket 2, which never leaves, is followed only while it is a member",
        fun m o => !o.contains (.follow 2 0) || m.contains 2) ]
    [ ("a member is followed from the head read for it", fun _ o => o.contains (.follow 1 0)),
      ("a member dropped is closed, and its lines stop", fun _ o =>
        o.contains (.reply 1 .closed) && o.contains (.unfollow 1)),
      ("a member beyond the bound is refused", fun _ o => o.contains (.reply 2 .full)) ]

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
    ("a member dropped is closed", (WebSocket.Send.ofResponse? (encode .closed)) matches some (.close 4000 _)),
    ("an output to the store answers no request", (answer (.publish 1 "hi")).isNone),
    ("the page is served", match bridge.decode 1 { method := .get, path := [] } with
      | .error r => r.status == 200
      | .ok _ => false) ]

def told : List (String × Bool) :=
  [ ("a line written tells the room nothing", written 7 (.committed (.inl ())) == none),
    ("a line whose write failed drops its member", written 7 (.failed .unavailable) == some (.drop 7)),
    ("a line whose write is unknown drops its member", written 7 .unknown == some (.drop 7)),
    ("a head read is told to the room", headed 7 (some (.head 4)) == .head 7 4),
    ("a line whose call answered a read drops its member",
      written 7 (.committed (.inr (.head 1))) == some (.drop 7)),
    ("a head that could not be read drops its member", headed 7 none == .drop 7),
    ("a head answered with lines drops its member", headed 7 (some (.events [])) == .drop 7),
    ("a head answered with what waits drops its member", headed 7 (some (.waiting true)) == .drop 7),
    ("a head answered with what was numbered drops its member", headed 7 (some (.numbered 1)) == .drop 7) ]

/-- Until `p` holds, at most `ms`. -/
def within (ms : Nat) (p : IO Bool) : IO Bool := do
  for _ in [0:ms / 10] do
    if ← p then return true
    IO.sleep 10
  return false

structure Room where
  wired : Serve.Wired
  /-- What the room sent to sockets. -/
  sent : IO.Ref (List Out)
  /-- An input as a request brings it. -/
  give : Request → IO Unit

/-- The room run in place of its system, one step at a time, over its wiring. An offer to it is
refused every other time, so that each handoff is tried again. -/
def Room.start (calls : Calls program) (wait : Nat → Std.Async.Async Bool) : IO Room := do
  let members ← IO.mkRef ([] : State)
  let sent ← IO.mkRef ([] : List Out)
  let wired ← IO.mkRef (none : Option Serve.Wired)
  let turn ← Std.BaseMutex.new
  let tries ← IO.mkRef 0
  let step (x : Request) : IO Unit := do
    turn.lock
    let (m, outs) := (service {}).step (← members.get) x
    members.set m
    for o in outs do
      match o, ← wired.get with
      | .reply .., _ => sent.modify (· ++ [o])
      | _, some w => w.onOutput o
      | _, none => pure ()
    turn.unlock
  let offer (x : Request) : BaseIO Bool := do
    if (← tries.modifyGet fun n => (n, n + 1)) % 2 == 0 then return false
    match ← (step x).toBaseIO with
    | .ok () => return true
    | .error _ => return false
  let w ← Serve.wire {} { wake_ms := 200, retry_ms := 5 } calls wait offer
  wired.set (some w)
  return { wired := w, sent, give := step }

def got (r : Room) (o : Out) : IO Bool := return (← r.sent.get).contains o

def inMemory : IO (List (String × Bool)) := do
  let db ← Memory.Database.new
  let .ok calls ← (db.start program).block | return [("chat: the store takes the room's feed", false)]
  let r ← Room.start calls db.written.wait
  r.give (.join 1)
  r.give (.join 2)
  -- The members are followed once their heads are read and told to the room.
  IO.sleep 300
  r.give (.say 10 1 "hi")
  let both ← within 3000 do return (← got r (.reply 1 (.line "hi"))) && (← got r (.reply 2 (.line "hi")))
  r.give (.leave 11 2)
  r.give (.say 12 1 "bye")
  let one ← within 3000 do got r (.reply 1 (.line "bye"))
  IO.sleep 300
  let notTwo := !(← got r (.reply 2 (.line "bye")))
  r.give (.join 3)
  r.give (.leave 13 3)
  r.give (.say 14 1 "after")
  let after ← within 3000 do got r (.reply 1 (.line "after"))
  IO.sleep 300
  let notThree := !(← r.sent.get).any fun | .reply 3 (.line _) => true | _ => false
  r.wired.fanout.stop
  return [
    ("chat: a line said reaches every member through the store, each handoff refused once",
      both),
    ("chat: a member that left is handed no more lines", one && notTwo),
    ("chat: a member that leaves at once is never handed a line", after && notThree)]

/-- Two instances on PostgreSQL, each its own pool and listener: a line said on one reaches the
members of both. -/
def onPostgres : IO (List (String × Bool)) := do
  let some spec ← IO.getEnv "LANES_POSTGRES"
    | return ← Lanes.Testing.skip "chat on PostgreSQL" .postgres
  let [host, portText] := spec.splitOn ":" | return [("LANES_POSTGRES is host:port", false)]
  let client : Postgres.Client.Config :=
    { host, port := (portText.toNat?.getD 5432).toUInt16, sslmode := .disable,
      conn := { user := "lanes_trust", database := "lanes_test" } }
  let some channel := Postgres.Listen.Channel.of? feed.name | return [("chat: the feed is a channel", false)]
  let errors ← (Postgres.Typed.reset client feed.tables [migration.1] [{}]).block
  unless errors.isEmpty do return [(s!"chat: the tables are dropped: {errors}", false)]
  let listeners ← IO.mkRef ([] : List Postgres.Listen.Listener)
  let start : IO (Option Room) := do
    let db : Postgres.Database :=
      { pool := ← Postgres.Pool.new client, migrations := [migration], source := some (← Postgres.Typed.Source.new {}) }
    let .ok calls ← (db.start program).block | return none
    let l ← Postgres.Listen.start { client, channel, retry_ms := 200 }
    listeners.modify (l :: ·)
    return some (← Room.start calls l.wait)
  let rooms := [← start, ← start].filterMap id
  let result ← match rooms with
    | [a, b] => do
      a.give (.join 1)
      b.give (.join 2)
      IO.sleep 500
      a.give (.say 10 1 "hi")
      within 3000 do return (← got a (.reply 1 (.line "hi"))) && (← got b (.reply 2 (.line "hi")))
    | _ => pure false
  for r in rooms do r.wired.fanout.stop
  for l in ← listeners.get do l.stop.block
  return [("chat: on two instances of one PostgreSQL, a line said on one reaches the members of "
    ++ "both, woken by their listeners before their timers", result)]

def main (args : List String) : IO UInt32 := do
  Lanes.Testing.report args
    (lines :: following :: Lanes.Testing.Result.tests (front ++ told ++ (← inMemory) ++ (← onPostgres)))
