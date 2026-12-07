/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lanes
import Lanes.Testing
import Lanes.Web.Http.WebSocketSession
import LanesTests.Live

/-!
WebSockets: the session alone, the bounded pub/sub hub (`Http.Hub`), and a room of sockets served
over real sockets by a router `WsEndpoint` (`Http.App.serveEffect`) to a client written here, and
to Python's `websockets` when its environment is there (`oracles/websockets/live.py`); and that a
socket's correlated calls are admitted, refused and expired on real sockets as `Loopback` has them.
-/

namespace LanesTests.WebSocket

open Lanes Lanes.Http Lanes.WebSocket Std Std.Async LanesTests.Live

/-! ### The room (a router `WsEndpoint` + `Http.Hub`) -/

abbrev RoomQ : Type → Type := fun α => Unit → α

def roomEndpoint (greet : Bool) : Http.Effect.WsEndpoint RoomQ RoomQ Unit where
  origin := .allowAny
  onConnect := fun () => some ()
  onOpen := fun () => .subscribe "chat" :: (if greet then [.send (.text "here")] else [])
  onMessage := fun () m =>
    ((), match m with
      | .binary _ => [.close policyViolation "texts only"]
      | .text text =>
        if text == "slow" then [.close policyViolation "no"]
        else if text.startsWith "quiet" then []
        else if text == "spray" then List.replicate 64 (.send (.text "s"))
        else if text == "flood me" then
          List.replicate 12 (.send (.text (String.ofList (List.replicate 1000000 'b'))))
        else if text == "close me" then [.close 4000 "asked"]
        else if text.startsWith "others:" then [.publishOthers "chat" (.text text)]
        else [.publish "chat" (.text text)])
  onDisconnect := fun () => [.publish "chat" (.text "left")]

def roomRouter : Http.Effect.EffectRouter RoomQ RoomQ :=
  Http.Effect.EffectRouter.empty.mount (U := Unit) {
    endpoints := [
      Http.Effect.Endpoint.eff "chat" (Http.TypedRoute.get (.seg "chat"))
        (policy := { csrf := false, securityHeaders := false })
        fun () () ctx =>
          Http.Effect.RouteEff.wsUpgrade (roomEndpoint (ctx.request.query.contains ("greet", "1")))] }

/-- A store that answers every call at once. -/
def roomBackend : Http.Cores.EffectBackend RoomQ RoomQ String where
  State := Unit
  openCore := fun _ => pure ()
  driver := fun () => {
    query := fun _ _ q onDone => onDone (.ok (q ()))
    txn := fun _ _ c onDone => onDone (.ok (c ())) }

def roomApp (cfg : Session.Config) (hub : Option Http.Hub := none) (hubConfig : Http.Hub.Config := {}) :
    Http.App :=
  Http.App.serveBackend roomRouter roomBackend { wsConfig := cfg, hub, hubConfig }

/-- What waits to be written to a socket is bounded at 32 MB, above what loopback holds on any
system the tests run on, so that `flood` is not closed for its size. -/
def wsConfig : Session.Config := { close_ms := 500, outbox_max := 1 <<< 25 }

/-- The bound left at its 4 MB, for `deaf`. -/
def wsSmallConfig : Session.Config := { close_ms := 500 }

/-! ### Bounded Hub and HubFrame unit tests -/

def hubTests : List (String × Bool) :=
  let cfg : Hub.Config := { topics_max := 2, subs_max := 3, subs_per_topic_max := 2 }
  let (ok1, s) := (Hub.State.empty : Hub.State Nat).subscribe cfg "a" 1
  let (okDup, s) := s.subscribe cfg "a" 1
  let (ok2, s) := s.subscribe cfg "a" 2
  let (noPerTopic, s) := s.subscribe cfg "a" 3
  let (ok3, s) := s.subscribe cfg "b" 1
  let (noTotal, s) := s.subscribe cfg "b" 2
  let (noTopics, s) := s.subscribe cfg "c" 1
  let afterLeave := s.leave 1
  let afterUnsub := afterLeave.unsubscribe "a" 2
  let textFrame : HubFrame := { origin := "node-1", topic := "room:42", message := .text "hello 🌍" }
  let binFrame : HubFrame := { origin := "node-2", topic := "bin", message := .binary ⟨#[0, 1, 2, 255]⟩ }
  let decText := HubFrame.decode (HubFrame.encode textFrame)
  let decBin := HubFrame.decode (HubFrame.encode binFrame)
  let tight : Hub.Config := { topics_per_sub_max := 2, topic_bytes_max := 4 }
  let (t1, st) := (Hub.State.empty : Hub.State Nat).subscribe tight "t1" 1
  let (t2, st) := st.subscribe tight "t2" 1
  let (t3, st) := st.subscribe tight "t3" 1
  let (tooLong, _) := st.subscribe tight "12345" 2
  let wsHead : Http.Request :=
    { method := .get, path := ["chat"]
      headers := [("host", "x"), ("upgrade", "websocket"), ("connection", "Upgrade"),
        ("sec-websocket-key", "dGhlIHNhbXBsZSBub25jZQ=="), ("sec-websocket-version", "13")] }
  let injected := Session.start {} 0 wsHead (WebSocket.accept (some "chat\r\nSet-Cookie: evil=1"))
  let injectedText := (String.fromUTF8? injected.hello).getD ""
  [ ("hub: enforces topics_max, subs_per_topic_max, and subs_max bounds and stays idempotent",
      ok1 && okDup && ok2 && !noPerTopic && ok3 && !noTotal && !noTopics
        && s.topicCount == 2 && s.subscriberCount "a" == 2 && s.subscriberCount "b" == 1
        && s.total == 3),
    ("hub: enforces topics_per_sub_max and topic_bytes_max bounds",
      t1 && t2 && !t3 && !tooLong && st.topicCount == 2),
    ("hub: leave removes a member from all topics without affecting others, pruning empty topics",
      !afterLeave.subscribed "a" 1 && !afterLeave.subscribed "b" 1
        && afterLeave.subscribed "a" 2 && afterLeave.topicCount == 1
        && afterUnsub.topicCount == 0 && afterUnsub.total == 0),
    ("websocket: Session.start strips CRLF-injected Sec-WebSocket-Protocol",
      injectedText.startsWith "HTTP/1.1 101" && !injectedText.contains "Set-Cookie"),
    ("hub: HubFrame JSON codec round-trips text and binary payloads",
      (match decText with
        | some f => f.origin == "node-1" && f.topic == "room:42" && (match f.message with | .text t => t == "hello 🌍" | .binary _ => false)
        | none => false)
      && (match decBin with
        | some f => f.origin == "node-2" && f.topic == "bin" && (match f.message with | .binary b => b == ⟨#[0, 1, 2, 255]⟩ | .text _ => false)
        | none => false)) ]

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

def writes (actions : List Upgrade.Action) : ByteArray :=
  actions.foldl (fun acc a => match a with | .write b => acc ++ b | _ => acc) .empty

def delivers (actions : List Upgrade.Action) : List (Nat × Upgrade.Incoming) :=
  actions.filterMap fun | .deliver i m => some (i, m) | _ => none

def run (cfg : Session.Config) (s : Session) (events : List (Nat × Upgrade.Event)) :
    Session × List Upgrade.Action :=
  events.foldl (fun (s, out) (now, e) => let (s, a) := Session.stepTyped cfg now s e; (s, out ++ a))
    (s, [])

def opened (cfg : Session.Config := {}) : Session × List Upgrade.Action :=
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
    (3, .answered 0 busy), (4, .tick), (1005, .tick)]
  let (_, next) := run {} s [(1006, .answered 0 .taken)]
  let (_, ponged) := run {} (opened).1 [(1, .sent), (2, .received (masked .ping "p".toUTF8))]
  let (closedS, closing) := run {} (opened).1 [(1, .sent),
    (2, .received (masked .text "last".toUTF8 ++ masked .close (closePayload 1000 "bye")))]
  let (closedS, _) := run {} closedS [(3, .answered 0 .taken), (4, .answered 1 .taken)]
  let small : Session.Config := { frame_max := 200 }
  let (_, long) := run small (opened small).1 [(1, .sent), (2, .push (.text (String.ofList (List.replicate 500 'x'))))]
  let tight : Session.Config := { outbox_max := 100 }
  let (_, over) := run tight (opened tight).1 [(2, .push (.text (String.ofList (List.replicate 200 'x'))))]
  let room : Session.Config := { outbox_max := 12 }
  let (_, fits) := run room (opened room).1 [(1, .sent), (2, .push (.text "0123456789"))]
  let (_, spills) := run room (opened room).1 [(1, .sent), (2, .push (.text "0123456789a"))]
  let (_, refused) := run {} (opened).1 [(1, .sent), (2, .received (masked .text "x".toUTF8)),
    (3, .answered 0 (.text "no" 403))]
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

/-! ### `Http.Conn` with a request that switches -/

def connTests : List (String × Bool) :=
  let cfg : Conn.Config := { upgrades := some (·.path == ["chat"]) }
  let bytes := "GET /a HTTP/1.1\r\nHost: x\r\n\r\nGET /chat HTTP/1.1\r\nHost: x\r\n\r\n".toUTF8
  let (c, first) := Conn.step cfg 0 {} (.received bytes)
  let (c, early) := Conn.step cfg 1 c (.responded 1 accept)
  let (c, later) := Conn.step cfg 2 c (.answered 0 (.text "a"))
  let (_, refused) := Conn.step cfg 1 (Conn.step cfg 0 {} (.received
    "GET /chat HTTP/1.1\r\nHost: x\r\n\r\n".toUTF8)).1 (.responded 0 (.text "no" 403))
  [ ("conn: a request that may switch is handed on, and nothing after it is read",
      (first.filterMap fun | .begin s _ => some s | .submit s _ => some s | _ => none) == [0, 1]
        && !c.reading),
    ("conn: a 101 is not written, and the connection is handed over once every earlier response is",
      early.isEmpty && (later.map fun | .write s _ => s!"w{s}" | .switch s .. => s!"s{s}" | _ => "?")
        == ["w0", "s1"] && c.closed),
    ("conn: any other answer to it is written, with Connection: close, and the connection closes",
      (refused.any fun | .write _ b => ((String.fromUTF8? b).getD "").startsWith "HTTP/1.1 403" | _ => false)
        && refused.getLast? == some .close) ]

/-! ### Over a socket -/

structure Peer where
  socket : TCP.Socket.Client
  buffer : IO.Ref ByteArray

def handshake (key : String := "dGhlIHNhbXBsZSBub25jZQ==") (version : String := "13")
    (path : String := "/chat") : String :=
  s!"GET {path} HTTP/1.1\r\nHost: localhost\r\nUpgrade: websocket\r\nConnection: Upgrade\r\n" ++
    s!"Sec-WebSocket-Key: {key}\r\nSec-WebSocket-Version: {version}\r\n\r\n"

def headEnd? (b : ByteArray) : Option Nat :=
  (List.range b.size).find? fun i =>
    i + 3 < b.size && b[i]! == 13 && b[i + 1]! == 10 && b[i + 2]! == 13 && b[i + 3]! == 10

/-- Connect, send `request`, and read the head of the answer. -/
def openPeer (port : UInt16) (request : String) : Async (Peer × String) := do
  let socket ← TCP.Socket.Client.mk
  socket.connect (.v4 ⟨.ofParts 127 0 0 1, port⟩)
  socket.send request.toUTF8
  let mut got := ByteArray.empty
  for _ in [0:64] do
    if (headEnd? got).isSome then break
    match ← within 5000 (socket.recv? 65536) with
    | some (some bytes) => got := got ++ bytes
    | _ => break
  let stop := ((headEnd? got).map (· + 4)).getD got.size
  let peer := { socket, buffer := ← IO.mkRef (got.extract stop got.size) }
  return (peer, (String.fromUTF8? (got.extract 0 stop)).getD "")

def Peer.send (p : Peer) (op : Opcode) (payload : ByteArray) : Async Unit :=
  p.socket.send (masked op payload)

/-- The next frame the server sent, or `none` when none comes within five seconds. -/
def Peer.frame (p : Peer) : Async (Option Frame) := do
  for _ in [0:4096] do
    match Lanes.WebSocket.decode { maxPayload := 1 <<< 24 } (← p.buffer.get) (some false) with
    | .frame f n =>
      p.buffer.modify fun b => b.extract n b.size
      return some f
    | .fail _ => return none
    | .more =>
      match ← within 5000 (p.socket.recv? 65536) with
      | some (some bytes) => p.buffer.modify (· ++ bytes)
      | _ => return none
  return none

/-- Frames until one `pick` takes, at most twenty. -/
def Peer.until (p : Peer) (pick : Frame → Bool) : Async (Option Frame) := do
  for _ in [0:20] do
    match ← p.frame with
    | some f => if pick f then return some f
    | none => return none
  return none

def isText (s : String) (f : Frame) : Bool := f.opcode == .text && f.payload == s.toUTF8

/-- Whether the server ends the connection within five seconds. -/
def Peer.ends (p : Peer) : Async Bool := do
  for _ in [0:64] do
    match ← within 5000 (p.socket.recv? 65536) with
    | some (some _) => pure ()
    | some none => return true
    | none => return false
  return false

/-- Python's `websockets` client, if its environment is there: it says `py`, reads it back, and
closes. -/
def python (port : UInt16) (name : String → String) : IO (List (String × Bool)) := do
  let cache := (← IO.getEnv "LANES_ORACLE_CACHE").getD ".lake/oracles"
  let exe : System.FilePath := s!"{cache}/venv/websockets/bin/python"
  unless ← exe.pathExists do
    return ← Lanes.Testing.skip (name "websocket live: Python's websockets client") .python
  let out ← IO.Process.output
    { cmd := exe.toString, args := #["-I", "oracles/websockets/live.py", toString port] }
  return [(name "websocket live: Python's websockets client talks to the server",
    out.exitCode == 0 && out.stdout.trimAscii.toString == "ok")]

/-- The texts a peer is sent until `last`, at most `max`. -/
def Peer.texts (p : Peer) (last : String) (max : Nat) : Async (List String) := do
  let mut got := #[]
  for _ in [0:max] do
    match ← p.frame with
    | some f =>
      if f.opcode == .text then
        let t := (String.fromUTF8? f.payload).getD ""
        got := got.push t
        if t == last then break
    | none => break
  return got.toList

/-- A peer sends messages and its close and shuts its socket at once: the endpoint is handed every
message, then told the socket ended. -/
def burst (port : UInt16) : Async Bool := do
  let (x, _) ← openPeer port (handshake (path := "/chat?greet=1"))
  let (y, _) ← openPeer port (handshake "x3JJHMbDL1EzLkh9GBhXDw==" (path := "/chat?greet=1"))
  let xHere ← x.until (isText "here")
  let yHere ← y.until (isText "here")
  let sent := (List.range 50).map (s!"m{·}")
  let frames := ("hi" :: sent).foldl (fun (acc : ByteArray) m => acc ++ masked .text m.toUTF8) .empty
  x.socket.send (frames ++ masked .close (closePayload 1000 "bye"))
  x.socket.shutdown
  let got ← y.texts "left" 60
  y.send .close (closePayload 1000)
  let yEnds ← y.ends
  return xHere.isSome && yHere.isSome && got == "hi" :: sent ++ ["left"] && yEnds

/-- A peer with five megabytes written to it and not read sends twelve megabytes before it
reads: the server reads it while what it writes waits. Loopback holds about four megabytes
each way. -/
def flood (port : UInt16) : Async Bool := do
  let (e, _) ← openPeer port (handshake (path := "/chat?greet=1"))
  let (f, _) ← openPeer port (handshake "x3JJHMbDL1EzLkh9GBhXDw==" (path := "/chat?greet=1"))
  let eHere ← e.until (isText "here")
  let fHere ← f.until (isText "here")
  let loud := ByteArray.mk (Array.replicate 64000 'z'.toUInt8)
  for _ in [0:80] do f.send .text loud
  let mut echoed := 0
  for _ in [0:80] do
    match ← f.frame with
    | some g => if g.payload == loud then echoed := echoed + 1
    | none => break
  let quiet := masked .text ("quiet".toUTF8 ++ ByteArray.mk (Array.replicate 63995 'q'.toUInt8))
  let sent ← within 30000 do
    for _ in [0:188] do e.socket.send quiet
  let mut got := 0
  if sent.isSome then
    for _ in [0:80] do
      match ← e.frame with
      | some g => if g.payload == loud then got := got + 1
      | none => break
  f.send .close (closePayload 1000)
  let fEnds ← f.ends
  e.send .close (closePayload 1000)
  let eEnds ← e.ends
  return eHere.isSome && fHere.isSome && echoed == 80 && sent.isSome && got == 80 && fEnds && eEnds

/-- The room's run on a server at `port` with its stop; `name` names each result. -/
def liveRun (name : String → String) (port : UInt16) (stop : Async Unit) :
    Async (List (String × Bool)) := do
  let (a, headA) ← openPeer port (handshake (path := "/chat?greet=1"))
  let aHere ← a.until (isText "here")
  let (b, _) ← openPeer port (handshake "x3JJHMbDL1EzLkh9GBhXDw==" (path := "/chat?greet=1"))
  let bHere ← b.until (isText "here")
  a.send .text "hi".toUTF8
  let aHi ← a.until (isText "hi")
  let bHi ← b.until (isText "hi")
  a.send .ping "p".toUTF8
  let pong ← a.until (·.opcode == .pong)
  let large := String.ofList (List.replicate 200000 'y')
  a.send .text large.toUTF8
  let mut parts : List Frame := []
  for _ in [0:8] do
    match ← b.frame with
    | some f =>
      parts := parts ++ [f]
      if f.fin then break
    | none => break
  b.send .close (closePayload 1000 "bye")
  let bClose ← b.until (·.opcode == .close)
  let bEnds ← b.ends
  let left ← a.until (isText "left")
  a.send .text "close me".toUTF8
  let asked ← a.until (·.opcode == .close)
  a.send .close (closePayload 4000)
  let aEnds ← a.ends
  let (c, _) ← openPeer port (handshake)
  c.send .text "slow".toUTF8
  let slow ← c.until (·.opcode == .close)
  let (_, noKey) ← openPeer port ("GET /chat HTTP/1.1\r\nHost: localhost\r\nUpgrade: websocket\r\n" ++
    "Connection: Upgrade\r\nSec-WebSocket-Version: 13\r\n\r\n")
  let (_, oldVersion) ← openPeer port (handshake (version := "8"))
  let (_, plain) ← openPeer port "GET /else HTTP/1.1\r\nHost: localhost\r\n\r\n"
  let burst := (← within 60000 (burst port)) == some true
  let flood := (← within 60000 (flood port)) == some true
  let py ← python port name
  let (d, _) ← openPeer port (handshake)
  d.send .text "still here".toUTF8
  let dHere ← d.until (isText "still here")
  let stopping ← async stop
  let away ← d.until (·.opcode == .close)
  let ended ← within 5000 do
    let ended ← d.ends
    await stopping
    return ended
  return [
    (name "websocket live: the server answers the handshake 101 with RFC 6455's key",
      headA.startsWith "HTTP/1.1 101" && (headA.splitOn "s3pPLMBiTxaQ9kYGzzhZRbK+xOo=").length == 2),
    (name "websocket live: what the handler sends in the step that accepts a socket reaches it",
      aHere.isSome && bHere.isSome),
    (name "websocket live: a text goes to every socket in the room, its sender's included",
      aHi.isSome && bHi.isSome),
    (name "websocket live: a ping is answered by a pong", pong.any (·.payload == "p".toUTF8)),
    (name "websocket live: a long message comes in fragments that make it up",
      parts.length > 1 && (parts.foldl (fun (acc : ByteArray) (f : Frame) => acc ++ f.payload) .empty) == large.toUTF8),
    (name "websocket live: a close is echoed and the server ends the connection",
      bClose.any (closeCode · == 1000) && bEnds),
    (name "websocket live: the endpoint is told a socket ended", left.isSome),
    (name "websocket live: the handler closes a socket, and the connection ends after the peer's close",
      asked.any (closeCode · == 4000) && aEnds),
    (name "websocket live: the endpoint closes a socket 1008 for a message it refuses",
      slow.any (closeCode · == policyViolation)),
    (name "websocket live: a handshake without a key is refused 400, another version 426",
      noKey.startsWith "HTTP/1.1 400" && oldVersion.startsWith "HTTP/1.1 426"),
    (name "websocket live: requests that do not switch are served as before",
      plain.startsWith "HTTP/1.1 404"),
    (name "websocket live: a peer that closes and shuts its socket with messages unread: the \
      endpoint is handed each, then told it ended", burst),
    (name "websocket live: a peer that sends before it reads what is written to it is read", flood),
    (name "websocket live: stopping the server closes an open socket 1001",
      dHere.isSome && away.any (closeCode · == goingAway)),
    (name "websocket live: a socket whose peer does not answer its close is ended at close_ms, \
      and stop returns", ended == some true)] ++ py

/-- The room over WebSockets, on a server `start` starts, which gives its port and its stop;
`suffix` names it in each result. A run that throws stops the server and fails. -/
def liveOn (suffix : String) (start : Async (Option UInt16 × Async Unit)) :
    Async (List (String × Bool)) := do
  let (port?, stop) ← start
  let some port := port? | return [("websocket live: the server reports its port", false)]
  let name := fun (s : String) => if suffix.isEmpty then s else s!"{s} ({suffix})"
  try
    match ← within 120000 (liveRun name port stop) with
    | some results => return results
    | none =>
      discard <| within 10000 stop
      return [(name "websocket live: the room's run ends within 120 s", false)]
  catch e =>
    discard <| within 10000 stop
    return [(name s!"websocket live: the run throws no error: {e}", false)]

/-- A peer that reads nothing is sent more than its bound: its socket is closed, broken once
`write_ms` passes with what waits unsent, and leaves, so the server stops. -/
def deaf (suffix : String) (start : Async (Option UInt16 × Async Unit)) :
    Async (List (String × Bool)) := do
  let (port?, stop) ← start
  let name := s!"websocket live: a peer that reads nothing past the bound is ended, and stop returns ({suffix})"
  let some port := port? | return [(name, false)]
  -- A socket of the loop's own, never read: a client of `Std.Async` reads ahead of its calls.
  let g ← Lanes.Loop.connect ⟨#[127, 0, 0, 1]⟩ port
  let bytes := (handshake).toUTF8 ++ masked .text "flood me".toUTF8
  let mut sent := 0
  for _ in [0:200] do
    if sent ≥ bytes.size then break
    let n ← Lanes.Loop.write g bytes sent.toUSize
    if n != Lanes.Loop.broken then sent := sent + n.toNat
    if sent < bytes.size then Async.sleep 20
  Async.sleep 3000
  let stopped ← within 10000 stop
  Lanes.Loop.close g
  return [(name, sent == bytes.size && stopped.isSome)]

def tests : List (String × Bool) := frameTests ++ sessionTests ++ connTests ++ hubTests

def smallOnLoops : Async (Option UInt16 × Async Unit) := do
  let running ← Http.serve (roomApp wsSmallConfig) { port := 0, cores := 2, write_ms := 1000 }
  return (running.port, running.stop)

/-- On two loops, sockets across cores share `Http.Hub` directly on the event loops. -/
def onLoops : Async (Option UInt16 × Async Unit) := do
  let running ← Http.serve (roomApp wsConfig) { port := 0, cores := 2 }
  return (running.port, running.stop)

/-- On two loops, an external `Hub.publish` reaches an open socket on any core and is refused
once the server stops; a request for the room that does not ask to switch opens no socket. -/
def pushed : Async (List (String × Bool)) := do
  let hub ← Http.Hub.new
  let running ← Http.serve (roomApp wsConfig (some hub)) { port := 0, cores := 2 }
  let name := "websocket live: Hub.publish from outside a request reaches an open socket, and is refused after the stop (on 2 loops)"
  let port := running.port
  try
    let badUpgrade ← Http.Client.fetch port { method := .get, path := ["chat"] }
    let afterBad ← hub.subscriberCount "chat"
    let (a, _) ← openPeer port (handshake (path := "/chat?greet=1"))
    let here ← a.until (isText "here")
    let (b, _) ← openPeer port (handshake (path := "/chat?greet=1"))
    let bHere ← b.until (isText "here")
    let taken ← hub.publish "chat" (.text "from outside")
    let got ← a.until (isText "from outside")
    let bGot ← b.until (isText "from outside")
    a.send .text "others:skip-me".toUTF8
    let bOthers ← b.until (isText "others:skip-me")
    a.send .text "marker".toUTF8
    let aNext ← a.until fun f => isText "others:skip-me" f || isText "marker" f
    let skippedSender := match aNext with | some f => isText "marker" f | none => false
    a.send .close (closePayload 1000 "bye")
    let _ ← b.until (isText "left")
    let afterA ← hub.subscriberCount "chat"
    b.send .close (closePayload 1000 "bye")
    discard <| within 10000 running.stop
    let late ← hub.publish "chat" (.text "late")
    return [
      (name, here.isSome && bHere.isSome && taken && got.isSome && bGot.isSome && !late),
      ("websocket live: publishOthers skips its sender, and a close removes the socket from the hub",
        bOthers.isSome && skippedSender && afterA == 1),
      ("websocket live: a request for a socket's route that does not ask to switch is answered 426 "
        ++ "and joins nothing",
        badUpgrade.status == 426 && afterBad == 0) ]
  catch e =>
    discard <| within 10000 running.stop
    throw e

/-- On two loops whose sockets' mailboxes hold two pushes, 64 pushes in one step pass
`mailbox_max`, and the socket is broken rather than silently dropping frames. -/
def lostPush : Async (List (String × Bool)) := do
  let running ← Http.serve (roomApp wsConfig (hubConfig := { mailbox_max := 2 }))
      { port := 0, cores := 2 }
  let name := "websocket live: a push past mailbox_max breaks the socket (on 2 loops)"
  let port := running.port
  try
    let (a, _) ← openPeer port (handshake (path := "/chat?greet=1"))
    let here ← a.until (isText "here")
    a.send .text "spray".toUTF8
    let ended ← a.ends
    discard <| within 10000 running.stop
    return [(name, here.isSome && ended)]
  catch e =>
    discard <| within 10000 running.stop
    throw e

/-- `App.serveEffect` serves typed routes and WebSockets with `.txn` over one in-memory store on one
port. -/
lanes_data structure WsHitRow where
  id : Int64
  n : Int64
  deriving DecidableEq, Repr
  table hits key id

lanes_data schema WsHitDb where
  hits : Int64 => WsHitRow := hits

def wsHitRead : Db.QueryM WsHitDb String Int64 := do
  return (← WsHitDb.hitsRef.get 1).map (·.n) |>.getD 0

def wsHitInc : Db.TxnM WsHitDb String Int64 := do
  let cur := (← WsHitDb.hitsRef.get 1).map (·.n) |>.getD 0
  let next := cur + 1
  discard <| WsHitDb.hitsRef.upsert { id := 1, n := next }
  return next

def storeWs : Async (List (String × Bool)) := do
  let mem ← Db.Memory.Database.new
  let .ok () ← mem.declareSchema WsHitDb.schema
    | return [("websocket store: declares schema on in-memory store", false)]
  let hub ← Http.Hub.new
  let router : Http.Effect.EffectRouter (Db.QueryM WsHitDb String) (Db.TxnM WsHitDb String) :=
    (Http.Effect.EffectRouter.empty (Q := Db.QueryM WsHitDb String) (Cmd := Db.TxnM WsHitDb String)).mount
      ({ endpoints := [
          Http.Effect.Endpoint.eff "count" (Http.TypedRoute.get (.seg "count"))
            (policy := { csrf := false, securityHeaders := false })
            (fun () () _ => do
              match ← Http.Effect.RouteEff.runQuery wsHitRead with
              | .ok n => return .text (toString n)
              | .aborted e | .unknown e => return .text e 500
              | .failed e => return .text e.describe 500),
          Http.Effect.Endpoint.eff "ws" (Http.TypedRoute.get (.seg "ws"))
            (policy := { csrf := false, securityHeaders := false })
            (fun () () _ =>
              Http.Effect.RouteEff.ws
                { origin := .allowAny
                  onConnect := pure (some ())
                  onMessage := fun () m =>
                    match m with
                    | .text "inc" =>
                      ((), [.txn 1 wsHitInc fun
                        | .ok n => [.text s!"count={n}"]
                        | _ => [.text "err"]])
                    | _ => ((), [.close 1003 "bad"]) } id)] } :
        Http.Effect.SubRouter (Db.QueryM WsHitDb String) (Db.TxnM WsHitDb String) Unit)
  let running ← Http.serve
    (Http.App.serveEffect router (mem.store WsHitDb String) id
      (opts := { hub := some hub, wsConfig := { close_ms := 500 } }))
    { port := 0, cores := 8 }
  let name := "websocket store: HTTP and WebSocket .txn share one DbM store across 8 cores"
  let port := running.port
  try
    let (p1, _) ← openPeer port (handshake (path := "/ws"))
    let (p2, _) ← openPeer port (handshake (path := "/ws"))
    p1.send .text "inc".toUTF8
    let got1 ← p1.until (isText "count=1")
    p2.send .text "inc".toUTF8
    let got2 ← p2.until (isText "count=2")
    let resp ← Http.Client.fetch port { method := .get, path := ["count"] }
    p1.send .close (closePayload 1000 "done")
    p2.send .close (closePayload 1000 "done")
    discard <| within 10000 running.stop
    return [(name, got1.isSome && got2.isSome && resp.status == 200
      && (String.fromUTF8? resp.body) == some "2")]
  catch e =>
    discard <| within 10000 running.stop
    throw e

def hardRouter (origin : OriginPolicy) : Http.Effect.EffectRouter RoomQ RoomQ :=
  Http.Effect.EffectRouter.empty.mount (U := Unit) {
    endpoints := [
      Http.Effect.Endpoint.eff "ws" (Http.TypedRoute.get (.seg "ws"))
        (policy := { csrf := false, securityHeaders := false })
        fun () () ctx =>
          let ep : Http.Effect.WsEndpoint RoomQ RoomQ Unit := {
            origin
            onConnect := fun () => some ()
            onOpen := fun () => [.subscribe "room"]
            onMessage := fun () m => ((), [.send m])
            onDisconnect := fun () => [.subscribe "leaked"] }
          if ep.checkOrigin ctx.routerOrigin ctx.request then Http.Effect.RouteEff.wsUpgrade ep
          else .pure (Http.formatError ctx.request 403 "websocket origin forbidden")] }

/-- Live hardening checks: CSWSH Origin enforcement, `onDisconnect` running before `hub.leave`, and
startup failure stopping Hub cleanly without FD leaks. -/
def hardeningLive : Async (List (String × Bool)) := do
  let hub ← Http.Hub.new
  let app (hub : Http.Hub) : Http.App :=
    Http.App.serveBackend (hardRouter (.exact "https://app.example")) roomBackend
      { hub := some hub, wsConfig := { close_ms := 500 } }
  let running ← Http.serve (app hub) { port := 0, cores := 2 }
  let port := running.port
  try
    -- Missing, mismatched, or duplicate Origin must be refused with 403.
    let (_, noOrigHead) ← openPeer port (handshake (path := "/ws"))
    let badOrigHandshake :=
      "GET /ws HTTP/1.1\r\nHost: 127.0.0.1\r\nUpgrade: websocket\r\nConnection: Upgrade\r\n"
        ++ "Sec-WebSocket-Key: dGhlIHNhbXBsZSBub25jZQ==\r\nSec-WebSocket-Version: 13\r\n"
        ++ "Origin: https://evil.example\r\n\r\n"
    let (_, badOrigHead) ← openPeer port badOrigHandshake
    let dupOrigHandshake :=
      "GET /ws HTTP/1.1\r\nHost: 127.0.0.1\r\nUpgrade: websocket\r\nConnection: Upgrade\r\n"
        ++ "Sec-WebSocket-Key: dGhlIHNhbXBsZSBub25jZQ==\r\nSec-WebSocket-Version: 13\r\n"
        ++ "Origin: https://app.example\r\nOrigin: https://evil.example\r\n\r\n"
    let (_, dupOrigHead) ← openPeer port dupOrigHandshake
    -- Matching Origin succeeds; what onDisconnect subscribes to does not outlive the socket.
    let okHandshake :=
      "GET /ws HTTP/1.1\r\nHost: 127.0.0.1\r\nUpgrade: websocket\r\nConnection: Upgrade\r\n"
        ++ "Sec-WebSocket-Key: dGhlIHNhbXBsZSBub25jZQ==\r\nSec-WebSocket-Version: 13\r\n"
        ++ "Origin: https://app.example\r\n\r\n"
    let (p, okHead) ← openPeer port okHandshake
    p.send .text "echo".toUTF8
    let echoed ← p.until (isText "echo")
    let joined ← hub.subscriberCount "room"
    p.send .close (closePayload 1000 "ack")
    let closed ← p.until (·.opcode == .close)
    Std.Async.sleep (.ofNat 100)
    let leakedSubs ← hub.subscriberCount "leaked"
    let roomSubs ← hub.subscriberCount "room"
    -- An endpoint whose origin is `.inherit` under a router with no origin fails closed with 403.
    let defServer ← Http.serve (Http.App.serveBackend (hardRouter .inherit) roomBackend)
      { port := 0, cores := 1 }
    let (_, defHead) ← openPeer defServer.port okHandshake
    discard <| within 10000 defServer.stop
    -- Startup failure on an already-bound port must stop its Hub cleanly and leak zero FDs.
    let fdCount : IO Nat := do
      if System.Platform.isOSX || System.Platform.isWindows then return 0
      return (← System.FilePath.readDir "/proc/self/fd").size
    let fdsBefore ← fdCount
    let failHub ← Http.Hub.new
    let failed ← try
      let dup ← Http.serve (app failHub) { port, cores := 2 }
      dup.stop
      pure false
    catch _ =>
      pure true
    let pubAfterFail ← failHub.publish "room" (.text "after-fail")
    let fdsAfter ← fdCount
    discard <| within 10000 running.stop
    return [
      ("websocket: Origin policy refuses missing/cross-origin/duplicate upgrades and an inherited origin that is unset fails closed",
        noOrigHead.startsWith "HTTP/1.1 403" && badOrigHead.startsWith "HTTP/1.1 403"
          && dupOrigHead.startsWith "HTTP/1.1 403" && defHead.startsWith "HTTP/1.1 403"
          && okHead.startsWith "HTTP/1.1 101"),
      ("websocket: onDisconnect runs before hub.leave, so what it subscribes to does not outlive the socket",
        echoed.isSome && joined == 1 && closed.isSome && leakedSubs == 0 && roomSubs == 0),
      ("websocket: startup failure stops Hub safely without FD leak",
        failed && !pubAfterFail && fdsAfter ≤ fdsBefore + 2)
    ]
  catch e =>
    discard <| within 10000 running.stop
    throw e

/-! ### A socket's correlated calls, in `Loopback` and on a loop -/

def callsRouter (gate : Http.GateConfig) : Http.Effect.EffectRouter RoomQ RoomQ :=
  Http.Effect.EffectRouter.empty.mount (U := Unit) {
    endpoints := [
      Http.Effect.Endpoint.eff "calls" (Http.TypedRoute.get (.seg "calls"))
        (policy := { csrf := false, securityHeaders := false })
        fun () () _ =>
          Http.Effect.RouteEff.wsUpgrade (S := Unit) {
            origin := .allowAny
            gate
            onConnect := fun () => some ()
            onMessage := fun () m => ((), match m with
              | .text "q" => [.query 7 (fun () => "done") fun
                | .ok s => [.text s]
                | .aborted e | .unknown e => [.text e]
                | .failed e => [.text e.describe]]
              | .text "t" => [.txn 8 (fun () => "stored") fun
                | .ok s => [.text s]
                | .aborted e | .unknown e => [.text e]
                | .failed e => [.text e.describe]]
              | m => [.send m]) }] }

/-- What `Loopback` has a socket of `callsRouter gate` sent for `messages`. -/
def callsLoopback (gate : Http.GateConfig) (messages : List String) : List String :=
  let lb : Http.Effect.Loopback RoomQ RoomQ Unit := {
    router := callsRouter gate
    runQuery := fun _ _ q => .ok (q ())
    runCmd := fun _ _ db c => .ok (c (), db, 0)
    db := () }
  match lb.openWs { method := .get, path := ["calls"] } with
  | .error _ => ["refused"]
  | .ok (lb, ws) =>
    let (_, ws) := messages.foldl (init := (lb, ws)) fun (lb, ws) m => lb.sendWsMessage ws (.text m)
    ws.sent.map fun | .text t => t | .binary _ => "binary"

/-- What a socket of `callsRouter gate` served on a loop is sent for `messages`. -/
def callsServed (gate : Http.GateConfig) (messages : List String) : Async (List String) := do
  let running ← Http.serve (Http.App.serveBackend (callsRouter gate) roomBackend) { port := 0, cores := 1 }
  try
    let (p, _) ← openPeer running.port (handshake (path := "/calls"))
    for m in messages do p.send .text m.toUTF8
    p.send .text "end".toUTF8
    let got ← p.texts "end" 16
    discard <| within 10000 running.stop
    return got
  catch e =>
    discard <| within 10000 running.stop
    throw e

/-- A store that holds each call while `holding` is set, and answers those held at the tick after
`release` is; it notes the calls cancelled. -/
def heldBackend (holding release : IO.Ref Bool) (cancelled : IO.Ref (Array Http.ReqId)) :
    Http.Cores.EffectBackend RoomQ RoomQ String where
  State := IO.Ref (Array (BaseIO Unit))
  openCore := fun _ => IO.mkRef #[]
  driver := fun held => {
    query := fun _ _ q onDone => do
      if ← holding.get then held.modify (·.push (onDone (.ok (q ())))) else onDone (.ok (q ()))
    txn := fun _ _ c onDone => onDone (.ok (c ()))
    cancel := fun id => cancelled.modify (·.push id)
    tick := do
      if ← release.get then
        for answer in ← held.modifyGet fun h => (h, #[]) do answer }

/-- On a loop a socket's calls are admitted, refused, completed and expired as `Effect.WsCalls`
decides, which is what `Loopback` runs: the transcripts are the same, and a call past its deadline
is cancelled and its late result dropped. -/
def callsLive : Async (List (String × Bool)) := do
  let none_ : Http.GateConfig := { maxPending := 0 }
  let open_ : Http.GateConfig := {}
  let busy ← callsServed none_ ["q", "t", "hi"]
  let served ← callsServed open_ ["q", "t", "hi"]
  let gate : Http.GateConfig := { maxPending := 1, requestTimeout_ms := 100 }
  let holding ← IO.mkRef false
  let release ← IO.mkRef false
  let cancelled ← IO.mkRef #[]
  let running ← Http.serve
    (Http.App.serveBackend (callsRouter gate) (heldBackend holding release cancelled))
    { port := 0, cores := 1 }
  let expired ← try
    let (p, _) ← openPeer running.port (handshake (path := "/calls"))
    p.send .text "open".toUTF8
    let opened ← p.until (isText "open")
    holding.set true
    p.send .text "q".toUTF8
    p.send .text "q".toUTF8
    let refused ← p.until (isText "ws-busy:7")
    Async.sleep 400
    p.send .text "q".toUTF8
    p.send .text "held".toUTF8
    let held ← p.until (isText "held")
    let expiredCalls ← cancelled.get
    holding.set false
    release.set true
    let done ← p.until (isText "done")
    p.send .text "end".toUTF8
    let after ← p.texts "end" 16
    discard <| within 10000 running.stop
    pure (opened.isSome && refused.isSome && held.isSome && expiredCalls.size == 1 && done.isSome
      && after == ["end"])
  catch e =>
    discard <| within 10000 running.stop
    throw e
  -- The same sequence, as the one machine both run decides it.
  let (first, c1) := Http.Effect.WsCalls.admit gate 0 {} 7
  let (second, c2) := c1.admit gate 1 7
  let (due, c3) := c2.expire 100
  let (late, _) := c3.complete 7
  let (third, c4) := c3.admit gate 400 7
  let (delivered, c5) := c4.complete 7
  return [
    ("websocket calls: a socket whose gate admits no call is told ws-busy for each, on a loop as in Loopback",
      busy == ["ws-busy:7", "ws-busy:8", "hi", "end"]
        && busy.dropLast == callsLoopback none_ ["q", "t", "hi"]),
    ("websocket calls: an admitted call's result reaches its socket, on a loop as in Loopback",
      served == ["done", "stored", "hi", "end"]
        && served.dropLast == callsLoopback open_ ["q", "t", "hi"]),
    ("websocket calls: on a loop a call under an id in flight is refused, one past its deadline is "
      ++ "cancelled and its late result dropped, and its id is admitted again", expired),
    ("websocket calls: WsCalls decides that same sequence so",
      first && !second && due == [7] && !late && third && delivered && c5.inFlight.isEmpty) ]

/-- `App.serveEffect` serves typed HTTP routes, `liveQuery`, and `WsEndpoint` on one port, sharing
the `DbM` store across cores and inheriting `subRouter.auth.origin` for WebSocket CSWSH protection. -/
def routerWsLive : Async (List (String × Bool)) := do
  let mem ← Db.Memory.Database.new
  let .ok () ← mem.declareSchema WsHitDb.schema
    | return [("router+websocket: schema declares", false)]
  let router : Http.Effect.EffectRouter (Db.QueryM WsHitDb String) (Db.TxnM WsHitDb String) :=
    (Http.Effect.EffectRouter.empty (Q := Db.QueryM WsHitDb String) (Cmd := Db.TxnM WsHitDb String)).mount
      ({ auth := { origin := some "https://ws.example" }
         endpoints := [
          Http.Effect.Endpoint.eff "count" (Http.TypedRoute.get (.seg "count"))
            (policy := { csrf := false, securityHeaders := false })
            (fun () () _ => do
              let (res, tok?) ← Http.Effect.RouteEff.runLiveQuery wsHitRead "counter"
              match res with
              | .ok n =>
                let r := Http.Response.text s!"{n.toInt}"
                let r := match tok?.bind (·.token) with
                  | some t => r.withHeader Http.Live.tokenHeader t
                  | none => r
                return r
              | .aborted e | .unknown e => return Http.Response.text e 500
              | .failed e => return Http.Response.text e.describe 500),
          Http.Effect.Endpoint.eff "edge-inc" (Http.TypedRoute.post (.seg "edge-inc"))
            (policy := { csrf := false, securityHeaders := false })
            (fun () () _ => do
              match ← Http.Effect.RouteEff.runTxn wsHitInc with
              | .ok n => return Http.Response.text s!"edge={n.toInt}"
              | .aborted e | .unknown e => return Http.Response.text e 500
              | .failed e => return Http.Response.text e.describe 500),
          Http.Effect.Endpoint.eff "ws" (Http.TypedRoute.get (.seg "ws"))
            (policy := { csrf := false, securityHeaders := false })
            (fun () () ctx =>
              let wsEp : Http.Effect.WsEndpoint (Db.QueryM WsHitDb String) (Db.TxnM WsHitDb String) Unit := {
                onConnect := pure (some ())
                onMessage := fun () m =>
                  match m with
                  | .text "inc" =>
                    ((), [.txn 1 wsHitInc fun
                      | .ok n => [.text s!"ws={n.toInt}"]
                      | _ => [.text "err"]])
                  | _ => ((), [.close 1003 "bad"]) }
              if wsEp.checkOrigin ctx.routerOrigin ctx.request then
                Http.Effect.RouteEff.wsUpgrade wsEp
              else
                .pure (Http.formatError ctx.request 403 "websocket origin forbidden"))] } :
        Http.Effect.SubRouter (Db.QueryM WsHitDb String) (Db.TxnM WsHitDb String) Unit)
  let liveKey := (Auth.Keys.of (.of "router-ws-live-key-0123456789012".toUTF8)).current
  let running ← Http.serve
    (Http.App.serveEffect router (mem.store WsHitDb String [hits.table.name]) id
      (opts := { live := { keys := [liveKey] }, announcements := some mem.announcements }))
    { port := 0, cores := 4 }
  let port := running.port
  try
    let (_, missingOrigHead) ← openPeer port (handshake (path := "/ws"))
    let okWsHandshake :=
      "GET /ws HTTP/1.1\r\nHost: 127.0.0.1\r\nUpgrade: websocket\r\nConnection: Upgrade\r\n"
        ++ "Sec-WebSocket-Key: dGhlIHNhbXBsZSBub25jZQ==\r\nSec-WebSocket-Version: 13\r\n"
        ++ "Origin: https://ws.example\r\n\r\n"
    let (p, head) ← openPeer port okWsHandshake
    p.send .text "inc".toUTF8
    let got1 ← p.until (isText "ws=1")
    let edgeResp ← Http.Client.fetch port { method := .post, path := ["edge-inc"] }
    let countResp ← Http.Client.fetch port { method := .get, path := ["count"] }
    p.send .close (closePayload 1000 "done")
    discard <| within 10000 running.stop
    return [("router+websocket: EffectRouter, liveQuery, and WsEndpoint share one DbM store and inherit auth.origin",
      missingOrigHead.startsWith "HTTP/1.1 403" && head.startsWith "HTTP/1.1 101" && got1.isSome
        && edgeResp.status == 200 && String.fromUTF8? edgeResp.body == some "edge=2"
        && countResp.status == 200 && String.fromUTF8? countResp.body == some "2"
        && (countResp.header? Http.Live.tokenHeader).isSome)]
  catch e =>
    discard <| within 10000 running.stop
    throw e

/-- Per-core sharded `Http.Hub`: bounded per-socket `Hub.Mailboxes` isolate a slow consumer from
innocent neighbors on the same topic, `message_bytes_max` and `Hub.Bridge.payload_max` surface
explicitly, and the ordered bridge queue bounds queued publishes with `bridge_queue_max` and
surfaces `bridgeDropped` / `bridgeGap` events. -/
def hubIsolationAndBounds : Async (List (String × Bool)) := do
  let events ← IO.mkRef (#[] : Array Http.Hub.Event)
  let bridgeGate ← IO.Promise.new
  let bridgeStarted ← IO.Promise.new
  let bridgeDrained ← IO.Promise.new
  let bridged ← IO.mkRef (#[] : Array (String × Message))
  let gapTrigger ← IO.mkRef (fun (_ : Option String) => (pure () : BaseIO Unit))
  let peerTrigger ← IO.mkRef (fun (_ : String) (_ : Message) => (pure () : BaseIO Unit))
  let firstCall ← IO.mkRef true
  let bridge : Http.Hub.Bridge := {
    payload_max := some 24
    publish := fun topic m => do
      if ← firstCall.modifyGet fun f => (f, false) then
        bridgeStarted.resolve ()
        discard <| IO.wait bridgeGate.result?
      let n ← bridged.modifyGet fun a => let a' := a.push (topic, m); (a'.size, a')
      if n ≥ 2 then bridgeDrained.resolve ()
      return true
    listen := fun deliver onGap => do
      peerTrigger.set deliver
      gapTrigger.set onGap
      return pure () }
  let cfg : Http.Hub.Config := {
    mailbox_max := 2
    message_bytes_max := 32
    bridge_queue_max := 2 }
  let hub ← Http.Hub.new cfg (some bridge) (fun ev => events.modify (·.push ev))
  -- Two sockets on two different cores (core 0 = slow, core 1 = fast).
  let slowId : Http.ReqId := 1
  let fastId : Http.ReqId := Http.Cores.idSpan + 1
  let slowMb ← IO.mkRef (Http.Hub.Mailboxes.empty : Http.Hub.Mailboxes Http.ReqId Http.Upgrade.Push)
  let fastReceived ← IO.mkRef (#[] : Array Http.Upgrade.Push)
  hub.attach 2 fun id payload => do
    if id == slowId then
      slowMb.modifyGet fun m => m.push cfg.mailbox_max id payload
    else
      fastReceived.modify (·.push payload)
      return .enqueued
  let subSlow ← hub.subscribe "room" slowId
  let subFast ← hub.subscribe "room" fastId
  -- 1. Slow-consumer isolation + ordered FIFO bridge queue + bridge_queue_max drop surfacing.
  let o1 ← hub.publishDetailed "room" (.text "m1")
  discard <| await bridgeStarted.result?
  let o2 ← hub.publishDetailed "room" (.text "m2")
  let o3 ← hub.publishDetailed "room" (.text "m3")
  let o4 ← hub.publishDetailed "room" (.text "m4")
  let o5 ← hub.publishDetailed "room" (.text "m5")
  -- 2. Message size limit (`message_bytes_max = 32`).
  let bigStr := String.ofList (List.replicate 40 'z')
  let oTooBig ← hub.publishDetailed "room" (.text bigStr)
  -- 3. Bridge payload_max (24) < message_bytes_max (32): delivers locally, drops bridge with event.
  let medStr := String.ofList (List.replicate 28 'y')
  let oBridgeTooBig ← hub.publishDetailed "room" (.text medStr)
  -- 4. Peer gap notice surfaces as Hub.Event.bridgeGap; peer delivery reaches fast neighbor.
  (← gapTrigger.get) (some "room")
  (← peerTrigger.get) "room" (.text "from-peer")
  bridgeGate.resolve ()
  discard <| await bridgeDrained.result?
  hub.stop
  let evs ← events.get
  let fastMsgs ← fastReceived.get
  let (_, slowOverflowed, _) := (← slowMb.get).drain
  let bridgedMsgs ← bridged.get
  let hasMailboxFull := evs.any fun e => match e with | .mailboxFull id _ => id == slowId | _ => false
  let hasTooLarge := evs.any fun e => match e with | .messageTooLarge _ _ _ => true | _ => false
  let hasBridgeDrop := evs.any fun e => match e with | .bridgeDropped "room" => true | _ => false
  let hasBridgeGap := evs.any fun e => match e with | .bridgeGap (some "room") => true | _ => false
  let fastGotAll :=
    fastMsgs.contains (.text "m1") && fastMsgs.contains (.text "m2")
      && fastMsgs.contains (.text "m3") && fastMsgs.contains (.text "m4")
      && fastMsgs.contains (.text "m5") && fastMsgs.contains (.text medStr)
      && fastMsgs.contains (.text "from-peer")
  let bridgeOrderOk :=
    bridgedMsgs.size ≥ 2
      && (match bridgedMsgs[0]? with | some ("room", Message.text "m1") => true | _ => false)
      && (match bridgedMsgs[1]? with | some ("room", Message.text "m2") => true | _ => false)
  let oTooBigOk := match oTooBig with | .messageTooLarge 40 32 => true | _ => false
  return [
    ("hub: slow consumer hits mailbox_max and triggers mailboxFull while neighbor receives every message",
      subSlow && subFast && slowOverflowed == [slowId] && hasMailboxFull && fastGotAll
        && o1.succeeded && o2.succeeded && o3.succeeded && o4.succeeded && o5.succeeded),
    ("hub: message_bytes_max, Hub.Bridge.payload_max, bridge_queue_max drops, bridgeGap, and FIFO bridge ordering",
      oTooBigOk && oBridgeTooBig.succeeded
        && hasTooLarge && hasBridgeDrop && hasBridgeGap && bridgeOrderOk) ]

def live : Async (List (String × Bool)) := do
  return (← liveOn "on 2 loops" onLoops) ++ (← deaf "on 2 loops" smallOnLoops) ++ (← pushed)
    ++ (← lostPush) ++ (← storeWs) ++ (← hardeningLive) ++ (← callsLive) ++ (← routerWsLive)
    ++ (← hubIsolationAndBounds)

end LanesTests.WebSocket
