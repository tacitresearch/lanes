/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lanes
import Lanes.Web.Http.WebSocketSession
import Lanes.Testing

/-!
WebSockets: frames, a connection's reading, the session alone, and `Http.Endpoint.ws` routes in
`Http.Loopback` and (`live`) served over TCP: an echo behind a login, and `feedRouter`, whose
messages commit through a command and whose `watch` sends each socket what the others committed.
-/

namespace LanesTests.WebSocket

open Lanes Lanes.Db Lanes.Http Lanes.WebSocket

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
    name := "sub"
    auth
    endpoints := [
      .ws "echo" (.get (.seg "ws")) .required
        (onConnect := fun r =>
          return .accept r.me.user [.text s!"hello:{r.me.user}"])
        (onMessage := fun _ user msg =>
          match msg with
          | .text "bye" => return .close 1000 "done" [.text "cya"]
          | .text s => return .reply user [.text s!"{user}:{s}"]
          | .binary b => return .reply user [.binary b])
    ] }
  Http.Router.of [sub.mount]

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

/-! ### A store fault of `onConnect`, as of the request -/

/-- `onConnect` that makes an outside call and then reads, and one that only reads. -/
def wsFaultRouter : Http.Router Unit String Db.NoCmd String String :=
  let sub : Http.SubRouter Unit String Db.NoCmd Unit Unit String String := {
    name := "faults"
    endpoints := [
      .ws "called" (.get (.seg "called")) .anon
        (onConnect := fun _ => do
          let _ ← Http.HandlerM.call "ping" 100
          let _ ← Http.HandlerM.query (pure () : Db.QueryM Unit String Unit)
          return .accept () [])
        (onMessage := fun _ s _ => return .reply s []),
      .ws "plain" (.get (.seg "plain")) .anon
        (onConnect := fun _ => do
          let _ ← Http.HandlerM.query (pure () : Db.QueryM Unit String Unit)
          return .accept () [])
        (onMessage := fun _ s _ => return .reply s []) ] }
  Http.Router.of [sub.mount]

def wsFaultTests : List (String × Bool) :=
  let wsReq (path : String) : Http.Request :=
    { method := .get, path := [path]
      headers := [("upgrade", "websocket"), ("connection", "Upgrade"),
        ("sec-websocket-key", "dGhlIHNhbXBsZSBub25jZQ=="), ("sec-websocket-version", "13")] }
  let lb : Http.Loopback Unit String Db.NoCmd String String :=
    { Http.Loopback.ofUnit wsFaultRouter (fun _ _ _ => .answer "pong") with
      runQuery := fun _ _ _ => .failed .unavailable }
  let status (path : String) : Option Nat :=
    match (lb.connectWs (wsReq path)).2 with
    | .error r => some r.status
    | .ok _ => none
  [ ("websocket endpoint: a store that fails in onConnect after an outside call is answered 504, \
      and with no call before it 503",
      status "called" == some 504 && status "plain" == some 503) ]

/-! ### An `Endpoint.ws` over a table: `onMessage` commits a command, `watch` sends what others committed -/

lanes_data structure FeedRow where
  id : Int64
  body : String
  deriving DecidableEq, Repr
  table lanes_ws_feed key id

lanes_data schema FeedDb where
  feed : lanes_ws_feed

def feedAfter (cursor : Int64) : QueryM FeedDb String (List FeedRow) :=
  FeedDb.feedRef.scanKeyset .true_ lanes_ws_feed.col.id.asc
    (some (KeysetCursor.of1 lanes_ws_feed.col.id cursor .asc)) 50

def postRow (body : String) : TxnM FeedDb String FeedRow := do
  let latest ← FeedDb.feedRef.scanWhere .true_ lanes_ws_feed.col.id.desc 1
  let row : FeedRow := { id := (latest.head?.map (·.id + 1)).getD 1, body }
  if ← FeedDb.feedRef.insert row then return row else DbM.abort "the id is taken"

lanes_data inductive FeedCmd : Type → Type where
  | post (body : String) : FeedCmd FeedRow
  deriving CmdKind

def feedHandler : CmdHandler FeedDb String FeedCmd where
  run
    | .post body => postRow body

/-- The rows after `cursor` as messages, and the cursor after them. -/
def feedMessages (cursor : Int64) (rows : List FeedRow) : Int64 × List WebSocket.Message :=
  ((rows.getLast?.map (·.id)).getD cursor, rows.map fun r => .text s!"{r.id}:{r.body}")

/-- `GET /feed`: the cursor is the id of the last row sent. A text message is posted as a row
through `FeedCmd.post`; `watch` sends the rows committed since the cursor, whoever committed them.
`docs/LIVE.md` shows this endpoint. -/
def feedRouter : Http.Router FeedDb String FeedCmd :=
  let sub : Http.SubRouter FeedDb String FeedCmd := {
    name := "sub"
    auth := { origin := some "http://ws.test" }
    endpoints := [
      .ws "feed" (.get (.seg "feed")) .anon
        -- A store fault here is answered by the sub-router's `formatError` in place of the upgrade.
        (onConnect := fun _ => do
          match ← Http.HandlerM.query (feedAfter 0) with
          | .ok rows =>
            let (cursor, messages) := feedMessages 0 rows
            return .accept cursor messages
          -- An abort is the application's answer, the same on every retry: not a `503`.
          | .error _ => return .reject (.text "The feed cannot be read.\n" 500))
        (onMessage := fun _ cursor msg => do
          match msg with
          | .text body =>
            match ← Http.RouteM.runCmd (FeedCmd.post body) with
            | .ok _ =>
              -- The rows since the cursor, not only the row posted: another socket may have
              -- committed one this socket was not yet sent. If the read fails, `watch` sends them.
              match ← Http.RouteM.runQuery (feedAfter cursor) with
              | .ok rows =>
                let (cursor', messages) := feedMessages cursor rows
                return .reply cursor' messages
              | .aborted _ | .failed _ | .unknown _ => return .reply cursor []
            | .aborted _ | .failed _ => return .reply cursor [.text "not posted"]
            -- It may have committed: say nothing, and `watch` sends the row if it did.
            | .unknown _ => return .reply cursor []
          | .binary _ => return .close 1003 "text frames only")
        (watch := some fun _ cursor => do
          return feedMessages cursor (← feedAfter cursor))
    ] }
  Http.Router.of [sub.mount]

def feedWsTests : List (String × Bool) :=
  let wsReq : Http.Request :=
    { method := .get, path := ["feed"]
      headers := [("upgrade", "websocket"), ("connection", "Upgrade"),
        ("sec-websocket-key", "dGhlIHNhbXBsZSBub25jZQ=="), ("sec-websocket-version", "13"),
        ("origin", "http://ws.test")] }
  let lb := Http.Loopback.ofSchema feedRouter feedHandler.run FeedDb.empty
  let (lb, a?) := lb.connectWs wsReq
  let (lb, b?) := lb.connectWs wsReq
  let cross := match (lb.connectWs { wsReq with
      headers := wsReq.headers.dropLast ++ [("origin", "http://evil.test")] }).2 with
    | .error r => r.status == 403
    | .ok _ => false
  let texts (ms : List WebSocket.Message) : List String :=
    ms.filterMap fun | .text s => some s | .binary _ => none
  let (committed, pushed, own, late, between, closed) := match a?, b? with
    | .ok (a, initA), .ok (b, initB) =>
      let (lb, a, replyA) := a.send lb (.text "one")
      let (b, pushedB) := b.pollWatch lb
      -- `a`'s cursor is past its own row, and `b`'s past the row it was sent: neither is sent it again.
      let (a, againA) := a.pollWatch lb
      let (b, againB) := b.pollWatch lb
      let (lb, b, replyB) := b.send lb (.text "two")
      let (a, pushedA) := a.pollWatch lb
      -- A socket opened after both commits is sent both by `onConnect`.
      let (lb, c?) := lb.connectWs wsReq
      let initC := match c? with | .ok (_, init) => texts init | .error _ => []
      -- `b` has not been sent row 3 when it posts row 4: its answer is both, in order.
      let (lb, a, _) := a.send lb (.text "three")
      let (lb, _, bothB) := b.send lb (.text "four")
      let (_, a, _) := a.send lb (.binary "x".toUTF8)
      (initA.isEmpty && initB.isEmpty && texts replyA == ["1:one"] && texts replyB == ["2:two"]
          && lb.commits == 4,
        texts pushedB == ["1:one"] && texts pushedA == ["2:two"],
        againA.isEmpty && againB.isEmpty,
        initC == ["1:one", "2:two"],
        texts bothB == ["3:three", "4:four"],
        a.closed && a.closeCode == some 1003)
    | _, _ => (false, false, false, false, false, false)
  [ ("websocket endpoint on a table: a message commits through the command and is answered", committed),
    ("websocket endpoint on a table: watch sends another socket the row committed, from its cursor", pushed),
    ("websocket endpoint on a table: watch sends no row twice", own),
    ("websocket endpoint on a table: onConnect sends a new socket the rows already committed", late),
    ("websocket endpoint on a table: a message's answer has the row another socket committed before it",
      between),
    ("websocket endpoint on a table: a binary message closes 1003, and another origin is refused 403",
      closed && cross) ]

open Std Std.Async in
/-- The head of an HTTP answer in `b` and the bytes after it. -/
def splitHead (b : ByteArray) : Option (String × ByteArray) := Id.run do
  for i in [0:b.size] do
    if i + 3 < b.size && b[i]! == 13 && b[i+1]! == 10 && b[i+2]! == 13 && b[i+3]! == 10 then
      let head := (String.fromUTF8? (b.extract 0 (i + 4))).getD ""
      return some (head, b.extract (i + 4) b.size)
  return none

open Std Std.Async in
/-- Read `sock` (after `buf`) until the upgrade's answer and text frames that are `enough`, or
20 reads or a second of silence: all bytes read, the answer's head and the texts of the frames. -/
def recvTexts (sock : TCP.Socket.Client) (enough : List String → Bool)
    (buf : ByteArray := ByteArray.empty) : Async (ByteArray × String × List String) := do
  let parsed (buf : ByteArray) : String × List String :=
    match splitHead buf with
    | none => ("", [])
    | some (head, rest) =>
      (head, (framesOf rest).filterMap fun f =>
        if f.opcode == .text then String.fromUTF8? f.payload else none)
  let mut buf := buf
  for _ in [0:20] do
    let (head, texts) := parsed buf
    if !head.isEmpty && enough texts then break
    let chunk? ← Async.race (sock.recv? 4096) (do Async.sleep 1000; return none)
    match chunk? with
    | some b => buf := buf ++ b
    | none => break
  let (head, texts) := parsed buf
  return (buf, head, texts)

open Std Std.Async in
def echoLive : Async (List (String × Bool)) := do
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
    let (_, head, texts) ← recvTexts sock (·.length ≥ 2)
    try sock.shutdown catch _ => pure ()
    pure (head.startsWith "HTTP/1.1 101"
      && (head.splitOn "s3pPLMBiTxaQ9kYGzzhZRbK+xOo=").length == 2
      && texts == ["hello:alice", "alice:ping-ws"])
  finally
    server.stop
    mem.close
  return [("websocket live: 101 upgrade, initial frames, and bidirectional text frame over Cores/Loop", ok)]

open Std Std.Async in
/-- `feedRouter` served on the store in memory, with two sockets: the row one posts is answered to
it, sent to the other by `watch`, and sent to a third that connects after by `onConnect`. -/
def feedLive : Async (List (String × Bool)) := do
  let mem ← Db.Memory.Database.new
  let .ok () ← mem.declareSchema FeedDb.schema
    | mem.close; return [("websocket live on a table: the schema is declared", false)]
  let server ← Http.serve (Http.Site.serve feedRouter (mem.store FeedDb String) feedHandler.run)
    { port := 0, cores := 1, tick_ms := 20 }
  let reqWire := WebSocket.upgradeWire "127.0.0.1" ["feed"] "dGhlIHNhbXBsZSBub25jZQ=="
    [("Origin", "http://ws.test")]
  let opened ← IO.mkRef ([] : List TCP.Socket.Client)
  let connect : Async TCP.Socket.Client := do
    let sock ← TCP.Socket.Client.mk
    sock.connect (.v4 ⟨.ofParts 127 0 0 1, server.port⟩)
    opened.modify (sock :: ·)
    return sock
  let (answered, pushed, late) ← try
    let b ← connect
    b.send reqWire
    let (bufB, headB, _) ← recvTexts b (fun _ => true)
    let a ← connect
    a.send (reqWire ++ masked .text "from-a".toUTF8)
    let (_, headA, textsA) ← recvTexts a (·.length ≥ 1)
    let (_, _, textsB) ← recvTexts b (·.length ≥ 1) bufB
    let c ← connect
    c.send reqWire
    let (_, headC, textsC) ← recvTexts c (·.length ≥ 1)
    pure (headA.startsWith "HTTP/1.1 101" && textsA == ["1:from-a"],
      headB.startsWith "HTTP/1.1 101" && textsB == ["1:from-a"],
      headC.startsWith "HTTP/1.1 101" && textsC == ["1:from-a"])
  finally
    for sock in ← opened.get do
      try sock.shutdown catch _ => pure ()
    server.stop
    mem.close
  return [
    ("websocket live on a table: a text frame commits through the command and is answered", answered),
    ("websocket live on a table: watch sends the row to a socket that did not post it", pushed),
    ("websocket live on a table: a socket that connects after is sent the row by onConnect", late)]

def live : Std.Async.Async (List (String × Bool)) :=
  return (← echoLive) ++ (← feedLive)

def tests : List (String × Bool) :=
  frameTests ++ sessionTests ++ crlfTests ++ endpointWsTests ++ wsFaultTests ++ feedWsTests

end LanesTests.WebSocket
