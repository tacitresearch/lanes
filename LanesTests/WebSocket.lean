/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lanes
import Lanes.Web.Http.WebSocketSession
import Lanes.Testing

/-!
WebSockets: frames, a connection's reading, the session alone, and (`live`) one `Http.Endpoint.ws`
route served over TCP: the `101`, its first frames and a text frame each way.
-/

namespace LanesTests.WebSocket

open Lanes Lanes.Http Lanes.WebSocket

def crlfTests : List (String × Bool) :=
  let wsHead : Http.Request :=
    { method := .get, path := ["chat"]
      headers := [("host", "x"), ("upgrade", "websocket"), ("connection", "Upgrade"),
        ("sec-websocket-key", "dGhlIHNhbXBsZSBub25jZQ=="), ("sec-websocket-version", "13")] }
  let injected := Session.start {} 0 wsHead (WebSocket.accept (some "chat\r\nSet-Cookie: evil=1"))
  let injectedText := (String.fromUTF8? injected.hello).getD ""
  [ ("websocket: Session.start strips CRLF-injected Sec-WebSocket-Protocol",
      injectedText.startsWith "HTTP/1.1 101" && !injectedText.contains "Set-Cookie") ]

/-! ### The session alone -/

def head : Http.Request :=
  { method := .get, path := ["chat"]
    headers := [("host", "x"), ("upgrade", "websocket"), ("connection", "Upgrade"),
      ("sec-websocket-key", "dGhlIHNhbXBsZSBub25jZQ=="), ("sec-websocket-version", "13")] }

def masked (op : Opcode) (b : ByteArray) (fin : Bool := true) : ByteArray :=
  encode { fin, opcode := op, mask := some #v[1, 2, 3, 4], payload := b }

/-- The frames of what a server writes. -/
def framesOf (bytes : ByteArray) : List Frame := Id.run do
  let mut out := []
  let mut rest := bytes
  for _ in [0:bytes.size] do
    match Lanes.WebSocket.decode { maxPayload := 1 <<< 30, maxMessage := 1 <<< 30 } rest (some false) with
    | .frame f n =>
      out := out ++ [f]
      rest := rest.extract n rest.size
    | _ => break
  return out

def writes (actions : List Session.Action) : ByteArray :=
  actions.foldl (fun acc a => match a with | .write b => acc ++ b | _ => acc) .empty

def delivers (actions : List Session.Action) : List (Nat × Session.Incoming) :=
  actions.filterMap fun | .deliver i m => some (i, m) | _ => none

def run (cfg : Session.Config) (s : Session) (events : List (Nat × Session.Input)) :
    Session × List Session.Action :=
  events.foldl (fun (s, out) (now, e) => let (s, a) := Session.step cfg now s e; (s, out ++ a))
    (s, [])

def opened (cfg : Session.Config := {}) : Session × List Session.Action :=
  run cfg (Session.start cfg 0 head accept) [(0, .attached .empty)]

def closeCode (f : Frame) : Nat := f.payload[0]!.toNat * 256 + f.payload[1]!.toNat

def bytesOf (n : Nat) : ByteArray := ⟨(Array.range n).map (·.toUInt8)⟩

/-- Whether `fragments` writes `n` bytes as frames a client reads back as those bytes: each at
most `cap`, the first with the opcode, the others continuations, only the last final. -/
def fragmentsRead (cap n : Nat) : Bool :=
  let fs := framesOf (Session.fragments cap .binary (bytesOf n))
  fs.foldl (fun (acc : ByteArray) (f : Frame) => acc ++ f.payload) .empty == bytesOf n
    && fs.all (·.payload.size ≤ cap)
    && fs.map (·.opcode) == .binary :: List.replicate (fs.length - 1) .continuation
    && fs.map (·.fin) == List.replicate (fs.length - 1) false ++ [true]

/-- The texts a connection reads from `bytes`, and whether it wrote anything back. -/
def readBack (c : Lanes.WebSocket.Conn) (bytes : ByteArray) : List String × Bool :=
  let events := (c.receive bytes).2
  (events.filterMap fun | .message (.text s) => some s | _ => none,
    events.any fun | .send _ => true | _ => false)

def frameTests : List (String × Bool) :=
  let (closing, _) := ({} : Lanes.WebSocket.Conn).close
  [ ("websocket frames: a message of three fragments is read whole, and the next after it",
      readBack {} (masked .text "a".toUTF8 (fin := false) ++ masked .continuation "b".toUTF8 (fin := false)
          ++ masked .continuation "c".toUTF8 ++ masked .text "d".toUTF8)
        == (["abc", "d"], false)),
    ("websocket frames: once this side has closed, the peer's ping and close are not answered",
      readBack closing (masked .ping "p".toUTF8) == ([], false)
        && readBack closing (masked .close (closePayload 1000 "")) == ([], false)
        && readBack {} (masked .close (closePayload 1000 "")) == ([], true)) ]

def sessionTests : List (String × Bool) :=
  let (_, hello) := opened
  let helloText := (String.fromUTF8? (writes hello)).getD ""
  let (_, said) := run {} (opened).1 [(1, .sent), (2, .received (masked .text "hi".toUTF8))]
  let (s, again) := run {} (opened).1 [(1, .sent), (2, .received (masked .text "a".toUTF8 ++ masked .text "b".toUTF8)),
    (3, .answered 0 .retry), (4, .tick), (1005, .tick)]
  let (_, next) := run {} s [(1006, .answered 0 .ok)]
  let (_, ponged) := run {} (opened).1 [(1, .sent), (2, .received (masked .ping "p".toUTF8))]
  let (closedS, closing) := run {} (opened).1 [(1, .sent),
    (2, .received (masked .text "last".toUTF8 ++ masked .close (closePayload 1000 "bye")))]
  let (closedS, _) := run {} closedS [(3, .answered 0 .ok), (4, .answered 1 .ok)]
  let small : Session.Config := { frame_max := 200 }
  let (_, long) := run small (opened small).1 [(1, .sent), (2, .push (.text (String.ofList (List.replicate 500 'x'))))]
  let tight : Session.Config := { outbox_max := 100 }
  let (_, over) := run tight (opened tight).1 [(2, .push (.text (String.ofList (List.replicate 200 'x'))))]
  let room : Session.Config := { outbox_max := 12 }
  let (_, fits) := run room (opened room).1 [(1, .sent), (2, .push (.text "0123456789"))]
  let (_, spills) := run room (opened room).1 [(1, .sent), (2, .push (.text "0123456789a"))]
  let (_, refused) := run {} (opened).1 [(1, .sent), (2, .received (masked .text "x".toUTF8)),
    (3, .answered 0 (.close policyViolation ""))]
  let (_, quiet) := run {} (opened).1 [(1, .sent), (20001, .tick)]
  let (_, silent) := run {} (opened).1 [(1, .sent), (20001, .tick), (20002, .sent), (60001, .tick)]
  let (_, reasoned) := run {} (opened).1 [(1, .sent),
    (2, .push (.close 1000 (String.ofList (List.replicate 100 'é'))))]
  let (unanswered, _) := run {} (opened).1 [(1, .sent), (2, .push (.close 1000 "")), (5003, .tick)]
  [ ("websocket session: the answer to the head is RFC 6455's",
      helloText.startsWith "HTTP/1.1 101" && (helloText.splitOn "s3pPLMBiTxaQ9kYGzzhZRbK+xOo=").length == 2),
    ("websocket session: a message is delivered to the system",
      delivers said == [(0, .text "hi")]),
    ("websocket session: a message the system is too busy for is delivered again after poll_ms, and the next only once it is taken",
      delivers again == [(0, .text "a"), (0, .text "a")] && delivers next == [(1, .text "b")]),
    ("websocket session: a ping is answered by a pong with its payload",
      (framesOf (writes ponged)).any fun f => f.opcode == .pong && f.payload == "p".toUTF8),
    ("websocket session: a close is echoed and the socket closes, after the message before it; the system is told once",
      (framesOf (writes closing)).any (fun f => f.opcode == .close && closeCode f == 1000)
        && closing.getLast? matches some .close
        && delivers closing == [(0, .text "last")] && closedS.closed),
    ("websocket session: a long message is sent in fragments that make it up",
      let fs := framesOf (writes long)
      fs.length == 3 && fs.all (·.payload.size ≤ 200) && (fs.map (·.fin)) == [false, false, true]
        && (fs.map (·.opcode)) == [.text, .continuation, .continuation]
        && (fs.foldl (fun (acc : ByteArray) (f : Frame) => acc ++ f.payload) .empty).size == 500),
    ("websocket session: a message of every size up to three frames and a byte is read back from its fragments",
      [1, 2, 125, 126].all fun cap => (List.range (3 * cap + 2)).all (fragmentsRead cap)),
    ("websocket session: a message that fills outbox_max is written whole, and one a byte longer closes the socket 1008",
      (framesOf (writes fits)).map (·.payload) == ["0123456789".toUTF8]
        && (framesOf (writes spills)).map closeCode == [policyViolation]),
    ("websocket session: a peer too slow to take what is sent is closed 1008",
      (framesOf (writes over)).any (fun f => f.opcode == .close && closeCode f == policyViolation)),
    ("websocket session: a message the system refuses closes the socket 1008",
      (framesOf (writes refused)).any (fun f => f.opcode == .close && closeCode f == policyViolation)),
    ("websocket session: a quiet peer is pinged, and one that stays quiet is closed 1011",
      (framesOf (writes quiet)).any (·.opcode == .ping)
        && (framesOf (writes silent)).any (fun f => f.opcode == .close && closeCode f == internalError)),
    ("websocket session: a close's reason is cut to fit 125 bytes, on a character's boundary",
      (framesOf (writes reasoned)).any fun f => f.opcode == .close && f.payload.size ≤ 125
        && (String.fromUTF8? (f.payload.extract 2 f.payload.size)).isSome),
    ("websocket session: the peer's close is waited for close_ms, then the socket ends",
      unanswered.ended == some 1006),
    ("websocket session: a bad handshake is refused before the system sees it",
      (match WebSocket.check { head with headers := head.headers.filter (·.1 != "sec-websocket-key") } with
        | .error r => r.response.status == 400 | _ => false)
      && (match WebSocket.check { head with headers := head.headers.map fun (n, v) =>
            if n == "sec-websocket-version" then (n, "12") else (n, v) } with
        | .error r => r.response.status == 426 | _ => false)),
    ("websocket session: handshake headers match case-insensitively",
      let mixed : Http.Request :=
        { method := .get, path := ["chat"]
          headers := [("Host", "x"), ("Upgrade", "WebSocket"), ("Connection", "keep-alive, Upgrade"),
            ("Sec-WebSocket-Key", "dGhlIHNhbXBsZSBub25jZQ=="), ("Sec-WebSocket-Version", "13"),
            ("Sec-WebSocket-Protocol", "chat, superchat")] }
      (match WebSocket.check mixed with
        | .ok _ => true | .error _ => false)
        && WebSocket.protocols mixed == ["chat", "superchat"]),
    ("websocket session: 10000 small masked frames in one packet preserve order linearly",
      let one := masked .text "x".toUTF8
      let many := (List.range 10000).foldl (fun acc _ => acc ++ one) ByteArray.empty
      let (s, _) := run {} (opened).1 [(1, .received many)]
      s.inbox.length == 9999 && s.asked.isSome),
    ("websocket session: a ping flood past outbox_max closes the socket 1008",
      let ping := masked .ping "0123456789".toUTF8
      let flood := (List.range 20).foldl (fun acc _ => acc ++ ping) ByteArray.empty
      let (s, a) := run { outbox_max := 64 } (opened { outbox_max := 64 }).1 [(1, .received flood)]
      s.ended == some policyViolation
        && (framesOf (writes a)).any (fun f => f.opcode == .close && closeCode f == policyViolation)) ]

/-! ### Stateless `Endpoint.ws` (Loopback + live TCP upgrade) -/

def wsEchoRouter (origin : Option String := some "http://ws.test") : Http.Router Unit String Db.NoCmd :=
  let auth : Http.AuthScheme Unit String String := {
    verify := fun _ req =>
      (req.header? "x-user").map fun u => { cred := u, source := .header }
    origin
    onUnauthenticated := fun _ => .text "unauthorized\n" 401
    onForbidden := fun _ => .text "forbidden\n" 403 }
  let sub : Http.SubRouter Unit String Db.NoCmd String Unit := {
    auth
    endpoints := [
      .ws "echo" (.get (.seg "ws")) .required none {}
        (onConnect := fun () () _ who =>
          return .accept who.user [.text s!"hello:{who.user}"])
        (onMessage := fun () () _ _ user msg =>
          match msg with
          | .text "bye" => return .close 1000 "done" [.text "cya"]
          | .text s => return .reply user [.text s!"{user}:{s}"]
          | .binary b => return .reply user [.binary b])
    ] }
  Http.Router.of sub.mount

def endpointWsTests : List (String × Bool) :=
  let wsReq (hdrs : List (String × String)) : Http.Request :=
    { method := .get, path := ["ws"]
      headers := [("upgrade", "websocket"), ("connection", "Upgrade"),
        ("sec-websocket-key", "dGhlIHNhbXBsZSBub25jZQ=="), ("sec-websocket-version", "13")] ++ hdrs }
  let lb := Http.Loopback.ofUnit (wsEchoRouter (some "http://ws.test"))
  let (_, noUpgrade) := lb.connectWs { method := .get, path := ["ws"], headers := [("origin", "http://ws.test"), ("x-user", "alice")] }
  let (_, badOrigin) := lb.connectWs (wsReq [("origin", "http://evil.test"), ("x-user", "alice")])
  let (_, noAuth) := lb.connectWs (wsReq [("origin", "http://ws.test")])
  -- Fail-closed CSWSH: when `scheme.origin = none`, any browser `Origin` header is refused (403).
  let lbNoOrigin := Http.Loopback.ofUnit (wsEchoRouter none)
  let (_, unconfiguredOrigin) := lbNoOrigin.connectWs (wsReq [("origin", "http://evil.test"), ("x-user", "alice")])
  let (lb, ok?) := lb.connectWs (wsReq [("origin", "http://ws.test"), ("x-user", "alice")])
  let exchanged := match ok? with
    | .ok (conn, init) =>
      let (lb, conn, r1) := conn.send lb (.text "hi")
      let (_, conn, r2) := conn.send lb (.text "bye")
      (match init, r1, r2 with
        | [.text "hello:alice"], [.text "alice:hi"], [.text "cya"] => true
        | _, _, _ => false)
        && conn.closed && conn.closeCode == some 1000
    | .error _ => false
  [ ("websocket endpoint: rejects non-upgrade (400), cross-origin (403), unconfigured origin (403), and unauthenticated (401)",
      (match noUpgrade with | .error r => r.status == 400 | .ok _ => false)
        && (match badOrigin with | .error r => r.status == 403 | .ok _ => false)
        && (match unconfiguredOrigin with | .error r => r.status == 403 | .ok _ => false)
        && (match noAuth with | .error r => r.status == 401 | .ok _ => false)),
    ("websocket endpoint: accepts authenticated same-origin upgrade, sends initial frames, replies, and closes",
      exchanged) ]

open Std Std.Async in
def live : Async (List (String × Bool)) := do
  let mem ← Db.Memory.Database.new
  let store := mem.store Unit String
  let server ← Http.serve (Http.Site.serve (wsEchoRouter (some "http://ws.test")) store (fun c => nomatch c))
    { port := 0, cores := 1, tick_ms := 20 }
  let ok ← try
    let sock ← TCP.Socket.Client.mk
    sock.connect (.v4 ⟨.ofParts 127 0 0 1, server.port⟩)
    let reqWire := WebSocket.upgradeWire "127.0.0.1" ["ws"] "dGhlIHNhbXBsZSBub25jZQ=="
      [("Origin", "http://ws.test"), ("X-User", "alice")]
    sock.send (reqWire ++ masked .text "ping-ws".toUTF8)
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
          let texts := (framesOf rest).filterMap fun f =>
            if f.opcode == .text then String.fromUTF8? f.payload else none
          if texts.length ≥ 2 then break
      | none => break
    let ok := match splitHead buf with
      | none => false
      | some (headStr, rest) =>
        let texts := (framesOf rest).filterMap fun f =>
          if f.opcode == .text then String.fromUTF8? f.payload else none
        headStr.startsWith "HTTP/1.1 101"
          && (headStr.splitOn "s3pPLMBiTxaQ9kYGzzhZRbK+xOo=").length == 2
          && texts == ["hello:alice", "alice:ping-ws"]
    pure ok
  finally
    server.stop
    mem.close
  return [("websocket live: 101 upgrade, initial frames, and bidirectional text frame over Cores/Loop", ok)]

def tests : List (String × Bool) := frameTests ++ sessionTests ++ crlfTests ++ endpointWsTests

end LanesTests.WebSocket
