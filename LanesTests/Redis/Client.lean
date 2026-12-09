/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lanes.Services.Redis.IO.Pool
import Lanes.Services.Redis.IO.Subscriber
import Lanes.Testing
import LanesTests.Redis.Server
import LanesTests.Tls
import LanesTests.Oracle.Basic

/-!
The Redis client. Pure: the connection's start, its matching of replies to commands in order,
its refusals and limits, its failure; what each reply means to each command; the subscriber.
Generated runs of the connection check that each command is answered at most once, and every
one by the time it closes. Live, with `redis-server` (`Testing.Need.redis`): the commands,
`AUTH` and `SELECT`, a deadline that passes, a connection killed, the pool, the subscriber
across a killed connection, and TLS when `openssl` is there too.
-/

namespace LanesTests.Redis.Client

open Lanes Lanes.Redis Std.Async

def b (s : String) : ByteArray := s.toUTF8

def v3 (v : Value) : ByteArray := v.encode .resp3

def helloReply : ByteArray := v3 (.map [(.bulk (b "server"), .bulk (b "redis"))])

def stepAll (cfg : Conn.Config) (c : Conn) : List Conn.Event → Conn × List Conn.Action
  | [] => (c, [])
  | e :: es =>
    let (c, first) := c.step cfg e
    let (c, rest) := stepAll cfg c es
    (c, first ++ rest)

def sent : List Conn.Action → List ByteArray
  | [] => []
  | .send bytes :: rest => bytes :: sent rest
  | _ :: rest => sent rest

def replies : List Conn.Action → List (Nat × Option Value)
  | [] => []
  | .reply id (.value v) :: rest => (id, some v) :: replies rest
  | .reply id _ :: rest => (id, none) :: replies rest
  | _ :: rest => replies rest

def opened (actions : List Conn.Action) : Bool := actions.any (· matches .opened)

def closed (actions : List Conn.Action) : Bool := actions.any (· matches .close _)

def refusal (actions : List Conn.Action) : Option Conn.Refusal :=
  actions.findSome? fun | .reply _ (.refused why) => some why | _ => none

def ready (cfg : Conn.Config := {}) : Conn := (stepAll cfg (Conn.start cfg).1 [.received helloReply]).1

def pureTests : List (String × Bool) :=
  let cfg : Conn.Config := {}
  let auth : Conn.Config := { auth := some { password := ⟨"pw"⟩ }, database := 2 }
  let (c, first) := stepAll cfg (Conn.start cfg).1 [.submit 0 [b "PING"], .received helloReply]
  let (_, two) := stepAll cfg (ready cfg)
    [.submit 1 [b "GET", b "k"], .submit 2 [b "PING"],
      .received (v3 (.bulk (b "v")) ++ v3 (.push [.bulk (b "message")]) ++ v3 (.simple "PONG"))]
  let chunks := (v3 (.array [.int 1, .bulk (b "xyz")])).data.toList.map fun x => Conn.Event.received ⟨#[x]⟩
  let (_, slow) := stepAll cfg (ready cfg) (.submit 7 [b "X"] :: chunks)
  let small : Conn.Config := { inflight_max := 1, buffer_max_bytes := 4 }
  [("redis conn: HELLO 3 first, no command before it is open, open after its map",
      sent (Conn.start cfg).2 == [Command.encode [b "HELLO", b "3"]]
        && refusal first == some .notReady && opened first && c.phase == .ready),
    ("redis conn: a password is sent with HELLO as the default user's, then SELECT",
      sent (Conn.start auth).2 == [Command.encode [b "HELLO", b "3", b "AUTH", b "default", b "pw"]]
        && (let (c, a) := stepAll auth (Conn.start auth).1 [.received helloReply]
            sent a == [Command.encode [b "SELECT", b "2"]] && !opened a
              && opened (stepAll auth c [.received (v3 (.simple "OK"))]).2)),
    ("redis conn: Repr redacts Secret password in Conn.Auth",
      let rendered := toString (repr ({ user := "app", password := ⟨"redis-top-secret"⟩ } : Conn.Auth))
      (rendered.splitOn "redis-top-secret").length == 1 && (rendered.splitOn "<secret>").length > 1),
    ("redis conn: an error to HELLO closes it",
      closed (stepAll cfg (Conn.start cfg).1 [.received (v3 (.error "NOAUTH x"))]).2),
    ("redis conn: replies go to commands in the order sent, and a push to neither",
      replies two == [(1, some (.bulk (b "v"))), (2, some (.simple "PONG"))]
        && two.any (· matches .pushed [.bulk _])),
    ("redis conn: a reply that comes a byte at a time is answered once whole",
      replies slow == [(7, some (.array [.int 1, .bulk (b "xyz")]))]),
    ("redis conn: past inflight_max a command is refused busy, and one with no name invalid",
      refusal (stepAll small (ready small) [.submit 1 [b "A"], .submit 2 [b "B"]]).2 == some .busy
        && refusal (stepAll cfg (ready cfg) [.submit 1 []]).2 == some .invalid),
    ("redis conn: a subscription waits for a confirmation per channel, and an error to it is its refusal",
      let confirm (ch : String) := v3 (.push [.bulk (b "subscribe"), .bulk (b ch), .int 1])
      let (_, ok) := stepAll cfg (ready cfg) [.subscribe [b "a", b "c"] false, .submit 1 [b "PING"],
        .received (confirm "a" ++ confirm "c" ++ v3 (.simple "PONG"))]
      let (_, no) := stepAll cfg (ready cfg) [.subscribe [b "a"] false, .submit 1 [b "PING"],
        .received (v3 (.error "NOPERM x") ++ v3 (.simple "PONG"))]
      replies ok == [(1, some (.simple "PONG"))] && sent ok == [Command.encode [b "SUBSCRIBE", b "a", b "c"],
          Command.encode [b "PING"]]
        && replies no == [(1, some (.simple "PONG"))] && no.any (· matches .refusedSubscription "NOPERM x")),
    ("redis conn: a reply no command waits for closes it",
      closed (stepAll cfg (ready cfg) [.received (v3 (.int 1))]).2),
    ("redis conn: bytes that are not RESP close it, and every command in flight is unknown",
      let (_, a) := stepAll cfg (ready cfg) [.submit 1 [b "A"], .submit 2 [b "B"], .received (b "?x\r\n")]
      replies a == [(1, none), (2, none)] && closed a),
    ("redis conn: buffer_max_bytes of a reply not yet whole closes it, at the bound it waits",
      let (_, a) := stepAll small (ready small) [.submit 1 [b "A"], .received (b "$9\r\n")]
      let (_, a') := stepAll small (ready small) [.submit 1 [b "A"], .received (b "$9\r\nx")]
      !closed a && closed a'),
    ("redis conn: the end, a broken socket and stop answer every command in flight unknown",
      [Conn.Event.ended, .broken, .stop].all fun e =>
        let (_, a) := stepAll cfg (ready cfg) [.submit 1 [b "A"], e]
        replies a == [(1, none)] && closed a)]

def answerTests : List (String × Bool) :=
  let k := b "k"
  [("redis answers: GET a value or none, SET stored or not, MGET in order",
      (Request.get k).answer (.bulk (b "v")) == .value (some (b "v"))
        && (Request.get k).answer .null == .value none
        && (Request.set k k none .absent).answer (.simple "OK") == .stored true
        && (Request.set k k none .absent).answer .null == .stored false
        && (Request.mget k [k]).answer (.array [.null, .bulk k]) == .values [none, some k]),
    ("redis answers: counts, EXPIRE's 1 and 0, PONG",
      (Request.del k []).answer (.int 1) == .count 1
        && (Request.countWindow k 1000 (by decide)).answer (.int 3) == .count 3
        && (Request.expire k (.ms 5)).answer (.int 0) == .applied false
        && Request.ping.answer (.simple "PONG") == .pong),
    ("redis answers: an error reply is its text, a shape the command does not give unexpected",
      (Request.incrBy k 1).answer (.error "WRONGTYPE x") == .error "WRONGTYPE x"
        && (Request.get k).answer (.int 1) == .unexpected
        && (Request.mget k [k]).answer (.array [.null]) == .unexpected
        && (Request.expire k (.ms 5)).answer (.int 2) == .unexpected),
    ("redis answers: SET's bytes carry its expiry and condition",
      (Request.set k k (some (.ms 250)) .present).command == [b "SET", k, k, b "PX", b "250", b "XX"])]

def subscriberTests : List (String × Bool) :=
  let cfg : Subscriber.Config :=
    { channels := [b "c"], patterns := [b "p*"], retry_ms := 100, retry_max_ms := 1000
      quiet_ms := 1000, answer_ms := 300 }
  let (s, opened) := Subscriber.step cfg {} .opened
  let confirm (kind ch : String) : Subscriber.Event := .pushed [.bulk (b kind), .bulk (b ch), .int 1]
  let (s1, first) := Subscriber.step cfg s (confirm "subscribe" "c")
  let (s2, second) := Subscriber.step cfg s1 (confirm "psubscribe" "p*")
  let delays := (List.range 6).map fun n => Subscriber.delay cfg n
  let failing := (List.range 3).foldl (fun st _ =>
    let (st, _) := Subscriber.step cfg st .opened
    let (st, _) := Subscriber.step cfg st (.refused "NOPERM")
    (Subscriber.step cfg st .closed).1) ({} : Subscriber.State)
  [("redis subscriber: opened, it says opening and subscribes; gap once every subscription is confirmed",
      opened matches [.opening, .subscribe [_] false, .subscribe [_] true]
        && first.isEmpty && second matches [.gap] && s2.failures == 0),
    ("redis subscriber: a message and a pattern's message are handed on",
      (Subscriber.step cfg {} (.pushed [.bulk (b "message"), .bulk (b "c"), .bulk (b "x")])).2
          matches [.message _]
        && (Subscriber.step cfg {} (.pushed [.bulk (b "pmessage"), .bulk (b "p*"), .bulk (b "pa"),
          .bulk (b "x")])).2 matches [.message ⟨_, _, some _⟩]),
    ("redis subscriber: a refused subscription, a push of another kind, a confirmation not awaited restart it",
      (Subscriber.step cfg s (.refused "NOPERM")).2 matches [.restart]
        && (Subscriber.step cfg {} (.pushed [.bulk (b "invalidate"), .null])).2 matches [.restart]
        && (Subscriber.step cfg {} (confirm "subscribe" "c")).2 matches [.restart]),
    ("redis subscriber: the delay doubles from retry_ms to retry_max_ms, and grows while subscriptions are refused",
      delays == [100, 200, 400, 800, 1000, 1000] && Subscriber.delay cfg 1000 == 1000
        && failing.failures == 3),
    ("redis subscriber: the probe sleeps until quiet_ms, asks, and gives up answer_ms after asking",
      let p : Subscriber.Probe := { heard_ms := 0 }
      let (p1, w1) := p.wake cfg 400
      let (p2, w2) := p1.wake cfg 1000
      let (p3, w3) := p2.wake cfg 1200
      let (_, w4) := p3.wake cfg 1300
      let (_, w5) := (p3.heard 1250).wake cfg 1300
      w1 matches .sleep 600 && w2 matches .ask && w3 matches .sleep 100 && w4 matches .dead
        && w5 matches .sleep 950),
    ("redis tls: default uses plaintext on loopback and system TLS on remote hosts",
      TlsMode.default.trustFor "127.0.0.1" == none
        && TlsMode.default.trustFor "::1" == none
        && TlsMode.default.trustFor "localhost" == none
        && TlsMode.default.trustFor "redis.example.com" == some .system
        && TlsMode.default.trustFor "10.0.0.5" == some .system
        && (TlsMode.require .system).trustFor "127.0.0.1" == some .system
        && TlsMode.disable.trustFor "redis.example.com" == none)]

/-! ## Generated runs -/

open LanesTests.Oracle in
/-- A run: commands, replies to them whole or in pieces, pushes, and an end. -/
def genRun : Gen (List Conn.Event) := do
  let n ← Gen.below 6
  let mut events : List Conn.Event := [.received helloReply]
  let mut bytes := ByteArray.empty
  for i in List.range n do
    events := events ++ [.submit i [b "C"]]
    bytes := bytes ++ (if ← Gen.chance 20 then v3 (.push [.int 1]) else .empty) ++ v3 (.int i)
  let cut ← Gen.below (bytes.size + 1)
  let early := (← Gen.below (bytes.size + 1))
  let pieces := [bytes.extract 0 (min early cut), bytes.extract (min early cut) cut]
  events := events ++ pieces.map .received
  let last : Conn.Event ← match ← Gen.below 4 with
    | 0 => pure .ended
    | 1 => pure .broken
    | 2 => pure .stop
    | _ => pure (.received (b "?"))
  return events ++ [last, .ended]

def answeredOnce (run : List Conn.Event) : Bool :=
  let (_, actions) := stepAll {} (Conn.start {}).1 run
  let ids := run.filterMap fun | .submit id _ => some id | _ => none
  let answered := (replies actions).map (·.1)
  answered.eraseDups.length == answered.length && ids.all answered.contains
    && (replies actions).all fun (id, v) => v.all (· == .int id)

def runTests : List (String × Bool) :=
  let runs := LanesTests.Oracle.Gen.run 11 (LanesTests.Oracle.Gen.list 500 genRun)
  [("redis conn: in 500 generated runs each command is answered once, by its own reply or unknown",
      runs.all answeredOnce)]

def tests : List (String × Bool) := pureTests ++ answerTests ++ subscriberTests ++ runTests

/-! ## Live -/

def exec (s : Session) (r : Request) (timeout_ms : Nat := 2000) : Async (Option Answer) := do
  match ← s.exec timeout_ms r.command with
  | .value v => return some (r.answer v)
  | .unknown | .refused _ => return none

def commands (server : Server) : Async (List (String × Bool)) := do
  let cfg : Client.Config := { server := { host := "127.0.0.1", port := server.port },
                               conn := { auth := some { password := ⟨"pw"⟩ }, database := 3 } }
  let refused ← connect { cfg with conn := {} }
  let some s ← connect cfg | return [("redis live: connect with AUTH and SELECT", false)]
  let k := b "k"
  let results ← [Request.set k (b "v") (some (.seconds 60)) .always, .get k, .set k (b "w") none .absent,
    .incrBy (b "n") 41, .incrBy (b "n") 1, .mget k [b "absent"], .expire k (.ms 50000),
    .countWindow (b "w") 1000 (by decide), .countWindow (b "w") 1000 (by decide), .del k [b "n"],
    .get k, .ping,
    .incrBy (b "w") 1].mapM (exec s ·)
  let db ← server.cli #["-a", "pw", "--no-auth-warning", "-n", "3", "PTTL", "w"]
  s.close
  return [("redis live: without the password HELLO is refused and nothing opens", refused.isNone),
    ("redis live: every command answers as Redis does",
      results == [some (.stored true), some (.value (some (b "v"))), some (.stored false),
        some (.count 41), some (.count 42), some (.values [some (b "v"), none]), some (.applied true),
        some (.count 1), some (.count 2), some (.count 2), some (.value none), some .pong,
        some (.count 3)]),
    ("redis live: SELECT chose the database, and the window's key has a time to live",
      (db.toNat?.getD 0) > 0)]

def faults (server : Server) : Async (List (String × Bool)) := do
  let cfg : Client.Config := { server := { host := "127.0.0.1", port := server.port }, timeout_ms := 1000 }
  let some s ← connect cfg | return [("redis live: connect", false)]
  let late ← s.exec 100 [b "DEBUG", b "SLEEP", b "0.5"]
  let lateClosed ← s.closed
  let some sShort ← connect { cfg with timeout_ms := 10000 } | return [("redis live: connect", false)]
  let firstPing ← exec sShort .ping (timeout_ms := 10000)
  let t0 ← IO.monoMsNow
  let shortLate ← sShort.exec 100 [b "DEBUG", b "SLEEP", b "0.5"]
  let elapsed_ms := (← IO.monoMsNow) - t0
  let shortClosed ← sShort.closed
  let some s2 ← connect cfg | return [("redis live: connect", false)]
  discard <| exec s2 .ping
  let id ← exec s2 (.incrBy (b "x") 0)
  discard <| server.cli #["CLIENT", "KILL", "TYPE", "normal"]
  let killed ← s2.exec 1000 [b "PING"]
  let pool ← Pool.new cfg { max := 2 }
  let pooled ← (List.range 10).mapM fun i =>
    pool.exec 1000 (Request.incrBy (b "p") (Int.ofNat i))
  return [("redis live: a command past its deadline is unknown, and the connection closes",
      late matches .unknown && lateClosed),
    ("redis live: a shorter per-command timeout wakes early after a longer timeout",
      firstPing == some .pong && shortLate matches .unknown && shortClosed && elapsed_ms < 400),
    ("redis live: a connection CLIENT KILL ends answers unknown", id.isSome && killed matches .unknown),
    ("redis live: the pool runs commands on its connections",
      pooled.getLast? matches some (.value (.int 45)))]

def subscriber (server : Server) : Async (List (String × Bool)) := do
  let cfg : Client.Config := { server := { host := "127.0.0.1", port := server.port } }
  let got ← IO.mkRef ([] : List String)
  let h ← Subscriber.start cfg { channels := [b "c"], retry_ms := 50 } fun
    | .opening => got.modify (· ++ ["opening"])
    | .gap => got.modify (· ++ ["gap"])
    | .message m => got.modify (· ++ [String.fromUTF8! m.payload])
  let pool ← Pool.new cfg
  let publish (msg : String) : Async Unit := discard <| pool.exec 1000 (Request.publish (b "c") (b msg))
  let waitFor (n : Nat) : Async Unit := do
    for _ in [0:200] do
      if (← got.get).length ≥ n then break
      Std.Async.sleep (.ofNat 10)
  waitFor 2
  publish "1"; publish "2"
  waitFor 4
  discard <| server.cli #["CLIENT", "KILL", "TYPE", "pubsub"]
  waitFor 6
  publish "3"
  waitFor 7
  h.stop
  let seen ← got.get
  return [("redis live: the subscriber gets messages in order, and says opening and gap again after its connection was killed",
      seen == ["opening", "gap", "1", "2", "opening", "gap", "3"])]

def refusedSubscription : Async (List (String × Bool)) := do
  let server ← Server.start #["--user", "default", "off", "--user", "app", "on", ">pw", "~*",
    "&allowed", "+@all"]
  try
    let cfg : Client.Config := { server := { host := "127.0.0.1", port := server.port },
                                 conn := { auth := some { user := "app", password := ⟨"pw"⟩ } } }
    let got ← IO.mkRef ([] : List String)
    let h ← Subscriber.start cfg { channels := [b "denied"], retry_ms := 20, retry_max_ms := 2000 }
      fun d => got.modify (· ++ [match d with | .opening => "opening" | .gap => "gap" | .message _ => "m"])
    Std.Async.sleep (.ofNat 700)
    h.stop
    let seen ← got.get
    return [("redis live: a subscription the ACL refuses is retried with a growing delay, and never says gap",
      !seen.contains "gap" && seen.length ≥ 2 && seen.length ≤ 7)]
  finally server.stop

def tlsTest : Async (List (String × Bool)) := do
  let dir ← LanesTests.Live.scratch "redis-tls"
  IO.FS.createDirAll dir
  try
    IO.FS.writeFile (dir / "ca.cnf") LanesTests.Tls.config
    LanesTests.Tls.authority dir "ca"
    LanesTests.Tls.leaf dir "good" "ca" "DNS:localhost,IP:127.0.0.1"
    let server ← Server.start (tls := true) #["--tls-cert-file", (dir / "good.pem").toString,
      "--tls-key-file", (dir / "good.key").toString, "--tls-auth-clients", "no"]
    try
      let cfg : Client.Config :=
        { server := { host := "127.0.0.1", port := server.port, tls := .require (.file (dir / "ca.pem")) } }
      let ok ← match ← connect cfg with
        | some s => do let a ← exec s .ping; s.close; pure (a == some .pong)
        | none => pure false
      LanesTests.Tls.authority dir "other"
      let wrong ← connect { cfg with server := { cfg.server with tls := .require (.file (dir / "other.pem")) } }
      return [("redis live: over TLS, a certificate of the trust is taken and one of another refused",
        ok && wrong.isNone)]
    finally server.stop
  finally
    IO.FS.removeDirAll dir

def live : Async (List (String × Bool)) := do
  unless ← hasRedis do return ← Lanes.Testing.skip "redis: the client against redis-server" .redis
  let server ← Server.start #["--requirepass", "pw"]
  let first ← try commands server finally server.stop
  let plain ← Server.start #["--enable-debug-command", "local"]
  let second ← try (return (← faults plain) ++ (← subscriber plain)) finally plain.stop
  let third ← refusedSubscription
  let tls ← if ← LanesTests.Tls.hasOpenssl then tlsTest
    else Lanes.Testing.skip "redis: the client over TLS" .openssl
  return first ++ second ++ third ++ tls

end LanesTests.Redis.Client
