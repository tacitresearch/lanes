/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lanes
import Lanes.Services.Postgres
import Lanes.Web.Http.WebSocketSession
import Lanes.Testing
import LanesTests.PostgresLive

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
    { Http.Loopback.ofUnit wsFaultRouter (Mem.held (Rpc.Fake.stateless fun _ => .answer "pong")) with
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
  FeedDb.feedRef.scanKeyset .true_ (KeysetOrder.of1 lanes_ws_feed.col.id .asc) (.after cursor) 50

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
        (watch := .perSocket fun _ cursor => do
          return feedMessages cursor (← feedAfter cursor))
    ] }
  Http.Router.of [sub.mount]

/-! ### Coalesced topic watch (`WsTopic`, `WsWatch.topic`, `Loopback.pollTopic`, and live O(1) fan-out) -/

/-- Pure unit tests for `WsTopic.Topic` and `WsTopic.Hub`: monotonicity, MVCC snapshot skew,
ring/bytes eviction, lagged `1012`, `topics_max` `1013`, and last-subscriber cleanup. -/
def wsTopicUnitTests : List (String × Bool) :=
  open Http.WsTopic in
  let b (c : Int64) (s : String) : Http.WsTopicBatch := { cursor := c, frames := [.text s] }
  let keyA : TopicKey := ("feed", "roomA")
  let keyB : TopicKey := ("feed", "roomB")
  let cfg : Config := { topics_max := 2, ring_max := 3, batch_max := 8, ringBytes_max := 100 }
  -- 1. Monotonicity: stale/duplicate/out-of-order batches are ignored
  let t0 := Topic.init 1 5
  let (t1, a1) := t0.applyPoll cfg [b 4 "old", b 5 "dup", b 7 "seven", b 6 "backwards", b 9 "nine"]
  let monoOk := t1.headCursor == 9
    && a1 == [.push 1 7 [.text "seven"], .push 1 9 [.text "nine"]]
    && t1.subCursor? 1 == some 9
  -- 2. MVCC snapshot skew: subscriber 2 joins at cursor 6 (between 5 and 9), gets only 7 & 9;
  --    subscriber 3 joins at cursor 10 (ahead of head 9), gets nothing on join, skips 10 on poll, gets 11.
  let (t2, j2) := t1.join 2 6
  let (t3, j3) := t2.join 3 10
  let (_, p4) := t3.applyPoll cfg [b 10 "ten", b 11 "eleven"]
  let skewOk := j2 == [.push 2 7 [.text "seven"], .push 2 9 [.text "nine"]]
    && j3.isEmpty
    && (p4.contains (.push 1 10 [.text "ten"]))
    && (p4.contains (.push 1 11 [.text "eleven"]))
    && !(p4.contains (.push 3 10 [.text "ten"]))
    && (p4.contains (.push 3 11 [.text "eleven"]))
  -- 3. Ring count eviction & lagged 1012:
  let cfgSmall : Config := { topics_max := 2, ring_max := 2, batch_max := 16, ringBytes_max := 1000 }
  let tl0 := Topic.init 10 0
  let (tl1, _) := tl0.join 11 0
  -- Advance 10 to 3, leave 11 at 0, then push 4 batches so floor advances past 0
  let tl2 := tl1.advanceSub 10 3
  let (tl3, al3) := tl2.applyPoll cfgSmall [b 1 "a", b 2 "b", b 3 "c", b 4 "d"]
  let (_, jLag) := tl3.join 12 1
  let lagCountOk := tl3.ring.length ≤ 2 && tl3.floorCursor == 2
    && al3.contains (.lagged 11)
    && al3.contains (.push 10 4 [.text "d"])
    && !(al3.contains (.push 10 3 [.text "c"]))
    && jLag == [.lagged 12]
  -- 4. Ring bytes eviction:
  let cfgBytes : Config := { topics_max := 2, ring_max := 10, batch_max := 16, ringBytes_max := 6 }
  let tb0 := Topic.init 20 0
  let (tb1, ab1) := tb0.applyPoll cfgBytes [b 1 "1234", b 2 "5678"]
  let bytesOk := ringBytes tb1.ring ≤ 6 && tb1.ring.length == 1 && tb1.floorCursor == 1
    && ab1 == [.lagged 20]
  -- 5. Ring frame count eviction (empty frames at & one past `ringFrames_max`):
  let cfgFrames : Config := { topics_max := 2, ring_max := 10, batch_max := 16, ringBytes_max := 1000, ringFrames_max := 3 }
  let emptyBatch (c : Int64) (n : Nat) : Http.WsTopicBatch :=
    { cursor := c, frames := List.replicate n (.text "") }
  let tf0 := Topic.init 30 0
  let (tf1, af1) := tf0.applyPoll cfgFrames [emptyBatch 1 2, emptyBatch 2 1]
  let (tf2, af2) := tf1.applyPoll cfgFrames [emptyBatch 3 1]
  let (tf3, af3) := tf0.applyPoll cfgFrames [emptyBatch 1 2, emptyBatch 2 2]
  let framesOk := ringFrames tf1.ring == 3 && tf1.floorCursor == 0 && af1.length == 2
    && ringFrames tf2.ring == 2 && tf2.floorCursor == 1 && af2 == [.push 30 3 [.text ""]]
    && ringFrames tf3.ring == 2 && tf3.floorCursor == 1 && af3 == [.lagged 30]
  -- 6. Hub topics_max (1013) & last-subscriber cleanup:
  let h0 := Hub.empty
  let (h1, hj1) := h0.join { cfg with topics_max := 1 } keyA 1 0
  let (h2, hj2) := h1.join { cfg with topics_max := 1 } keyB 2 0
  let (h3, erased) := h2.leave keyA 1
  let (h4, hj4) := h3.join { cfg with topics_max := 1 } keyB 2 0
  let hubOk := hj1.isEmpty && hj2 == [.full 2] && erased && (h3.topic? keyA).isNone
    && hj4.isEmpty && (h4.topic? keyB).isSome
  -- 7. Scale sanity (2,500 subscribers): O(1) join, advanceSub, lookup, fanOut, and leave.
  let nSubs : Nat := 2500
  let ts0 := (List.range (nSubs - 1)).foldl (fun t i => (t.join (i + 1) 0).1) (Topic.init 0 0)
  let ts1 := (List.range nSubs).foldl (fun t i =>
    if i % 2 == 0 then t.advanceSub i 2 else t) ts0
  -- Non-regressing advanceSub on subscriber 0 (2 -> 1 stays 2)
  let ts1 := ts1.advanceSub 0 1
  let (ts2, actsScale) := ts1.applyPoll { cfg with ring_max := 16, ringBytes_max := 10000 }
    [b 1 "m1", b 2 "m2", b 3 "m3"]
  let ts3 := (List.range (nSubs / 2)).foldl (fun t i => t.leave i) ts2
  let ts4 := (List.range (nSubs / 2)).foldl (fun t i => t.leave (i + nSubs / 2)) ts3
  let scaleOk := ts0.subCount == nSubs
    && ts1.subCursor? 0 == some 2
    && ts1.subCursor? 1 == some 0
    && ts1.subCursor? 2498 == some 2
    && ts1.subCursor? 2499 == some 0
    && ts1.subCursor? nSubs == none
    && actsScale.length == (nSubs / 2) * 1 + (nSubs / 2) * 3
    && ts2.subCount == nSubs
    && ts2.subCursor? 0 == some 3
    && ts2.subCursor? 2499 == some 3
    && ts3.subCount == nSubs / 2
    && ts3.subCursor? 0 == none
    && ts3.subCursor? (nSubs / 2 - 1) == none
    && ts3.subCursor? (nSubs / 2) == some 3
    && ts4.isEmpty && ts4.subCount == 0
  [ ("ws topic: monotonicity filters stale and out-of-order batches", monoOk),
    ("ws topic: MVCC snapshot skew replays only > initCursor and skips already-seen cursors", skewOk),
    ("ws topic: ring_max eviction advances floorCursor and emits lagged (1012)", lagCountOk),
    ("ws topic: ringBytes_max eviction bounds payload bytes and emits lagged", bytesOk),
    ("ws topic: ringFrames_max bounds empty-frame count at and one past bound", framesOk),
    ("ws topic: Hub enforces topics_max (1013) and erases topic when last subscriber leaves", hubOk),
    ("ws topic: 2,500-subscriber HashMap join/advanceSub/fanOut/leave scale check", scaleOk) ]

/-- Multi-room topic-watched feed router: `GET /topic/:room` subscribes to `room` using
`WsWatch.topic`, coalescing `poll` per `(endpoint, room)` and deduplicating `onMessage` via `cursorOf`. -/
def topicFeedRouter : Http.Router FeedDb String FeedCmd :=
  let sub : Http.SubRouter FeedDb String FeedCmd := {
    name := "topicSub"
    auth := { origin := some "http://ws.test" }
    endpoints := [
      .ws "topicFeed" (.get (Http.Path.pre "topic" Http.Path.slug)) .anon
        (onConnect := fun r => do
          let room := r.captures.text
          match ← Http.HandlerM.query (feedAfter 0) with
          | .ok rows =>
            let roomRows := rows.filter fun row => row.body.startsWith (room ++ ":")
            let cursor := (rows.getLast?.map (·.id)).getD 0
            let msgs := roomRows.map fun row => WebSocket.Message.text s!"{row.id}:{row.body}"
            return .accept cursor msgs
          | .error _ => return .reject (.text "The feed cannot be read.\n" 500))
        (onMessage := fun r cursor msg => do
          let room := r.captures.text
          match msg with
          | .text body =>
            match ← Http.RouteM.runCmd (FeedCmd.post s!"{room}:{body}") with
            | .ok row =>
              match ← Http.RouteM.runQuery (feedAfter cursor) with
              | .ok rows =>
                let roomRows := rows.filter fun x => x.body.startsWith (room ++ ":")
                let cursor' := (rows.getLast?.map (·.id)).getD row.id
                let msgs := roomRows.map fun x => WebSocket.Message.text s!"{x.id}:{x.body}"
                return .reply cursor' msgs
              | .aborted _ | .failed _ | .unknown _ => return .reply cursor []
            | .aborted _ | .failed _ => return .reply cursor [.text "not posted"]
            | .unknown _ => return .reply cursor []
          | .binary _ => return .close 1003 "text frames only")
        (watch := .topic
          (subscribe := fun r cursor => { topic := r.captures.text, initCursor := cursor })
          (poll := fun _ room cursor => do
            let rows ← feedAfter cursor
            return rows.map fun row =>
              let frames :=
                if row.body.startsWith (room ++ ":") then [.text s!"{row.id}:{row.body}"]
                else []
              { cursor := row.id, frames })
          (advance := fun _ c => c)
          (cursorOf := fun c => some c))
    ] }
  Http.Router.of [sub.mount]

/-- Pure `Loopback.pollTopic` tests: 10 sockets → 1 DB query; 2 topics → isolated; `onMessage` dedup;
removing/reordering connections between `pollTopic` calls preserves stable `WsConn.id` identity. -/
def loopbackTopicTests : List (String × Bool) :=
  let wsReq (room : String) : Http.Request :=
    { method := .get, path := ["topic", room]
      headers := [("upgrade", "websocket"), ("connection", "Upgrade"),
        ("sec-websocket-key", "dGhlIHNhbXBsZSBub25jZQ=="), ("sec-websocket-version", "13"),
        ("origin", "http://ws.test")] }
  let lb0 := Http.Loopback.ofSchema topicFeedRouter feedHandler.run FeedDb.empty
  -- Connect 10 sockets to room "alpha" and join them to the topic hub (as `onAttached` does)
  let (lb, alphaConns) := (List.range 10).foldl (fun (lb, acc) _ =>
    match lb.connectWs (wsReq "alpha") with
    | (lb', .ok (c, _)) => (lb', acc ++ [c])
    | (lb', .error _) => (lb', acc)) (lb0, [])
  let (hub0, alphaConns, _, _) :=
    lb.pollTopic {} Http.WsTopic.Hub.empty alphaConns
  -- Socket 0 posts "hello" via onMessage (which sends "1:alpha:hello" directly to socket 0 and advances its cursor)
  let (lb, alphaConns, reply0) := match alphaConns with
    | c0 :: rest =>
      let (lb', c0', r0) := c0.send lb (.text "hello")
      (lb', c0' :: rest, r0)
    | [] => (lb, [], [])
  -- Poll all 10 sockets via Loopback.pollTopic: MUST execute only 1 DB query!
  let (hub1, alphaConns1, frames1, qCount1) :=
    lb.pollTopic {} hub0 alphaConns
  let texts (ms : List WebSocket.Message) : List String :=
    ms.filterMap fun | .text s => some s | .binary _ => none
  let fanOutOk := alphaConns1.length == 10
    && qCount1 == 1
    && texts reply0 == ["1:alpha:hello"]
    -- Socket 0 already received row 1 via onMessage so pollTopic must NOT duplicate it!
    && (frames1.head?.map texts) == some []
    -- Sockets 1..9 all receive row 1 from the single shared poll!
    && (frames1.tail.all fun fs => texts fs == ["1:alpha:hello"])
  -- Connect 2 sockets on room "beta", join them, then post a message in "beta"
  let (lb, betaConns) := (List.range 2).foldl (fun (lb, acc) _ =>
    match lb.connectWs (wsReq "beta") with
    | (lb', .ok (c, _)) => (lb', acc ++ [c])
    | (lb', .error _) => (lb', acc)) (lb, [])
  let (hub1b, allConns1, _, _) :=
    lb.pollTopic {} hub1 (alphaConns1 ++ betaConns)
  let alphaConns1 := allConns1.take 10
  let betaConns := allConns1.drop 10
  let (lb, betaConns, _) := match betaConns with
    | b0 :: rest =>
      let (lb', b0', r0) := b0.send lb (.text "world")
      (lb', b0' :: rest, r0)
    | [] => (lb, [], [])
  let (_, _, frames2, qCount2) :=
    lb.pollTopic {} hub1b (alphaConns1 ++ betaConns)
  let isoOk := qCount2 == 2
    -- Alpha sockets receive NO frames from beta's message
    && ((frames2.take 10).all fun fs => fs.isEmpty)
    -- Beta socket 0 already got row 2 from onMessage; beta socket 1 gets it from poll
    && ((frames2.drop 10).map texts == [[], ["2:beta:world"]])
  -- Regression: removing connection 0 between `pollTopic` calls must NOT cause connection 1
  -- (now at index 0) to inherit connection 0's advanced cursor or miss frames.
  let lbR0 := Http.Loopback.ofSchema topicFeedRouter feedHandler.run FeedDb.empty
  let (lbR1, rConns) := (List.range 3).foldl (fun (lb, acc) _ =>
    match lb.connectWs (wsReq "gamma") with
    | (lb', .ok (c, _)) => (lb', acc ++ [c])
    | (lb', .error _) => (lb', acc)) (lbR0, [])
  let (hubR0, rConns, _, _) := lbR1.pollTopic {} Http.WsTopic.Hub.empty rConns
  let (lbR2, rRest) := match rConns with
    | c0 :: rest =>
      -- c0 posts row 1 (advancing c0's cursor to 1), then c0 disconnects (removed from list!)
      let (lb', _, _) := c0.send lbR1 (.text "after-drop")
      (lb', rest.reverse)
    | [] => (lbR1, [])
  let (hubR1, _, rFrames, rQ) := lbR2.pollTopic {} hubR0 rRest
  -- Dropping all remaining connections reconciles them out and erases the topic from `hub`
  let (hubR2, _, _, rQEmpty) := lbR2.pollTopic {} hubR1 []
  let removeOk := rQ == 1
    && rFrames.map texts == [["1:gamma:after-drop"], ["1:gamma:after-drop"]]
    && (hubR1.topic? ("topicFeed", "gamma")).map (·.subs.size) == some 2
    && rQEmpty == 0
    && (hubR2.topic? ("topicFeed", "gamma")).isNone
  [ ("ws loopback pollTopic: 10 sockets on 1 topic run 1 DB query and dedup sender's onMessage", fanOutOk),
    ("ws loopback pollTopic: 2 topics run 2 isolated DB queries with no cross-topic leakage", isoOk),
    ("ws loopback pollTopic: removing/reordering connections preserves stable WsConn.id and cleans up hub", removeOk) ]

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
/-- Verify per-endpoint `WebSocket.Session.Config` is preserved onto `WsLine.cfg` after upgrade
(regression test for `Loop.answer` dropping `wsCfg` on `WsLine` construction). -/
def configLive : Async (List (String × Bool)) := do
  let cfgRouter : Http.Router Unit String Db.NoCmd :=
    let sub : Http.SubRouter Unit String Db.NoCmd := {
      name := "cfg"
      auth := { origin := some "http://ws.test" }
      endpoints := [
        .ws "frag" (.get (.seg "frag")) .anon
          (onConnect := fun _ => return .accept () [])
          (onMessage := fun _ _ msg => return .reply () [msg])
          (config := { frame_max := 125 })
      ] }
    Http.Router.of [sub.mount]
  let mem ← Db.Memory.Database.new
  let store := mem.store Unit String
  let server ← Http.serve (Http.Site.serve cfgRouter store (fun c => nomatch c))
    { port := 0, cores := 1, tick_ms := 20 }
  let ok ← try
    let sock ← TCP.Socket.Client.mk
    sock.connect (.v4 ⟨.ofParts 127 0 0 1, server.port⟩)
    let reqWire := WebSocket.upgradeWire "127.0.0.1" ["frag"] "dGhlIHNhbXBsZSBub25jZQ=="
      [("Origin", "http://ws.test")]
    let body := String.ofList (List.replicate 300 'a')
    sock.send (reqWire ++ masked .text body.toUTF8)
    let mut buf := ByteArray.empty
    for _ in [0:20] do
      let done := match splitHead buf with
        | some (_, rest) => (framesOf rest).any (·.fin)
        | none => false
      if done then break
      let chunk? ← Async.race (sock.recv? 4096) (do Async.sleep 1000; return none)
      match chunk? with
      | some b => buf := buf ++ b
      | none => break
    try sock.shutdown catch _ => pure ()
    pure <| match splitHead buf with
      | some (head, rest) =>
        let fs := framesOf rest
        let joined := fs.foldl (fun (acc : ByteArray) (f : Frame) => acc ++ f.payload) .empty
        head.startsWith "HTTP/1.1 101"
          && fs.length == 3
          && fs.all (·.payload.size ≤ 125)
          && fs.map (·.opcode) == [.text, .continuation, .continuation]
          && fs.map (·.fin) == [false, false, true]
          && joined == body.toUTF8
      | none => false
  finally
    server.stop
    mem.close
  return [("websocket live: Endpoint.ws Session.Config is honored by Cores/Loop (frame_max := 125)", ok)]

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

open Std Std.Async in
/-- Live O(1) fan-out test: 20 concurrent TCP WebSocket clients on one coalesced topic on
`cores := 1` all receive a committed row with O(1) watch queries (not 20), and after all 20
clients disconnect subsequent commits execute 0 watch queries. -/
def topicFanOutLive : Async (List (String × Bool)) := do
  let mem ← Db.Memory.Database.new
  let .ok () ← mem.declareSchema FeedDb.schema
    | mem.close; return [("websocket live topic fan-out: schema declared", false)]
  let store := mem.store FeedDb String [lanes_ws_feed.table.name]
  let watchCount ← IO.mkRef 0
  let baseBackend := store.backend.mapCmd fun c => (Lanes.CmdKind.cmdKind c, feedHandler.run c)
  let countingBackend : Db.Backend FeedDb String FeedCmd := {
    State := baseBackend.State
    openCore := baseBackend.openCore
    driver := fun h =>
      let d := baseBackend.driver h
      { d with
        query := fun id kind m q k => do
          if kind == "topicFeed.watch" then
            watchCount.modify (· + 1)
          d.query id kind m q k } }
  let server ← Http.serve
    (Http.Site.serveBackend topicFeedRouter countingBackend
      (opts := { announcements := some mem.announcements }))
    { port := 0, cores := 1, tick_ms := 20 }
  let reqWire := WebSocket.upgradeWire "127.0.0.1" ["topic", "lobby"] "dGhlIHNhbXBsZSBub25jZQ=="
    [("Origin", "http://ws.test")]
  let nClients := 20
  let clients ← IO.mkRef (#[] : Array (TCP.Socket.Client × ByteArray))
  let (allReceived, o1Queries, zeroAfterClose) ← try
    -- 1. Connect 20 clients and wait for every 101 upgrade
    let mut arr : Array (TCP.Socket.Client × ByteArray) := #[]
    let mut allUpgraded := true
    for _ in [0:nClients] do
      let sock ← TCP.Socket.Client.mk
      sock.connect (.v4 ⟨.ofParts 127 0 0 1, server.port⟩)
      sock.send reqWire
      let (buf, head, _) ← recvTexts sock (fun _ => true)
      if !head.startsWith "HTTP/1.1 101" then allUpgraded := false
      arr := arr.push (sock, buf)
    clients.set arr
    -- Wait one tick so all onAttached callbacks have joined the topic, then reset counter
    Async.sleep 50
    watchCount.set 0
    -- 2. Commit a row via client 0's onMessage
    if let some (sock0, _) := arr[0]? then
      sock0.send (masked .text "broadcast".toUTF8)
    let mut recvOk := allUpgraded
    for (sock, buf) in arr do
      let (_, _, texts) ← recvTexts sock (·.length ≥ 1) buf
      if texts != ["1:lobby:broadcast"] then recvOk := false
    let queriesDuringFanOut ← watchCount.get
    -- O(1) fan-out: at most a handful of polls (1 per announcement/tick), strictly far below nClients (20)
    let o1Ok := queriesDuringFanOut ≥ 1 && queriesDuringFanOut ≤ 4
    -- 3. Disconnect all 20 clients and verify 0 watch queries on subsequent commits
    for (sock, _) in arr do
      try sock.shutdown catch _ => pure ()
    clients.set #[]
    Async.sleep 150
    watchCount.set 0
    let _ ← Lanes.block (store.txn "direct.post" (← Moment.read) (postRow "lobby:after-close"))
    Async.sleep 150
    let queriesAfterClose ← watchCount.get
    pure (recvOk, o1Ok, queriesAfterClose == 0)
  finally
    for (sock, _) in ← clients.get do
      try sock.shutdown catch _ => pure ()
    server.stop
    mem.close
  return [
    ("websocket live topic fan-out: all 20 concurrent clients receive the committed frame", allReceived),
    ("websocket live topic fan-out: 20 clients trigger O(1) watch queries instead of O(clients)", o1Queries),
    ("websocket live topic fan-out: 0 watch queries run after all clients disconnect", zeroAfterClose) ]

open Std Std.Async in
/-- Deterministic live tests for `Serve.lean` topic concurrency & cleanup:
1. Topic poll finishes WHILE async `onMessage` is in flight: `pendingTopicCursorRef` merges the
   newer topic cursor into `stateRef` so a subsequent `onMessage` sees cursor `1` (not stale `0`).
2. `onMessage` finishes BEFORE a held topic poll completes: `advanceSub` prevents duplicate echo.
3. Lagged eviction (`1012`) immediately calls `driver.cancel` for the evicted socket's `ReqId`. -/
def topicRaceLive : Async (List (String × Bool)) := do
  -- Router where `"ping"` runs a read query and reports its current cursor without advancing it,
  -- while `"post"` commits a row and advances its cursor (exercising `cursorOf`).
  let raceRouter : Http.Router FeedDb String FeedCmd :=
    let sub : Http.SubRouter FeedDb String FeedCmd := {
      name := "raceSub"
      auth := { origin := some "http://ws.test" }
      endpoints := [
        .ws "topicRace" (.get (Http.Path.pre "race" Http.Path.slug)) .anon
          (onConnect := fun _ => return .accept (0 : Int64) [])
          (onMessage := fun _ cursor msg => do
            match msg with
            | .text "ping" =>
              let _ ← Http.RouteM.runQuery (feedAfter cursor)
              return .reply cursor [.text s!"seen:{cursor}"]
            | .text body =>
              match ← Http.RouteM.runCmd (FeedCmd.post body) with
              | .ok row => return .reply row.id [.text s!"{row.id}:{row.body}"]
              | .aborted _ | .failed _ | .unknown _ => return .reply cursor []
            | .binary _ => return .close 1003 "text frames only")
          (watch := .topic
            (subscribe := fun r cursor => { topic := r.captures.text, initCursor := cursor })
            (poll := fun _ _ cursor => do
              let rows ← feedAfter cursor
              return rows.map fun row =>
                { cursor := row.id, frames := [.text s!"{row.id}:{row.body}"] })
            (advance := fun _ c => c)
            (cursorOf := fun c => some c))
      ] }
    Http.Router.of [sub.mount]
  -- Case 1: topic poll finishes WHILE `onMessage` ("ping") is in flight
  let order1Ok ← do
    let mem ← Db.Memory.Database.new
    let .ok () ← mem.declareSchema FeedDb.schema | mem.close; pure false
    let store := mem.store FeedDb String [lanes_ws_feed.table.name]
    let heldPing ← IO.mkRef (none : Option (BaseIO Unit))
    let holdNextPing ← IO.mkRef true
    let baseBackend := store.backend.mapCmd fun c => (Lanes.CmdKind.cmdKind c, feedHandler.run c)
    let raceBackend : Db.Backend FeedDb String FeedCmd := {
      State := baseBackend.State
      openCore := baseBackend.openCore
      driver := fun h =>
        let d := baseBackend.driver h
        { d with
          query := fun id kind m q k => do
            if kind == "topicRace.ws" then
              if ← holdNextPing.modifyGet fun b => (b, false) then
                d.query id kind m q fun out => do
                  heldPing.set (some (k out))
              else
                d.query id kind m q k
            else if kind == "topicRace.watch" then
              d.query id kind m q fun out => do
                k out
                -- Release held `onMessage` AFTER topic poll pushed cursor 1
                if let some resume ← heldPing.modifyGet fun r => (r, none) then
                  resume
            else
              d.query id kind m q k } }
    let server ← Http.serve
      (Http.Site.serveBackend raceRouter raceBackend
        (opts := { announcements := some mem.announcements }))
      { port := 0, cores := 1, tick_ms := 20 }
    let reqWire := WebSocket.upgradeWire "127.0.0.1" ["race", "r1"] "dGhlIHNhbXBsZSBub25jZQ=="
      [("Origin", "http://ws.test")]
    try
      let sock ← TCP.Socket.Client.mk
      sock.connect (.v4 ⟨.ofParts 127 0 0 1, server.port⟩)
      sock.send reqWire
      let (buf, head, _) ← recvTexts sock (fun _ => true)
      Async.sleep 40
      -- Start async `onMessage` ("ping"); its query callback is held until topic poll runs
      sock.send (masked .text "ping".toUTF8)
      Async.sleep 40
      -- Commit row 1 directly so `topicRace.watch` runs while "ping" is in flight
      let _ ← Lanes.block (store.txn "direct.post" (← Moment.read) (postRow "from-topic"))
      let (buf, _, texts1) ← recvTexts sock (·.length ≥ 2) buf
      -- Now send a second "ping": its `stateRef` MUST have been merged to cursor 1!
      sock.send (masked .text "ping".toUTF8)
      let (_, _, texts2) ← recvTexts sock (·.length ≥ 3) buf
      try sock.shutdown catch _ => pure ()
      pure (head.startsWith "HTTP/1.1 101"
        && texts1 == ["seen:0", "1:from-topic"]
        && texts2 == ["seen:0", "1:from-topic", "seen:1"])
    finally
      server.stop
      mem.close
  -- Case 2: `onMessage` ("post") completes BEFORE a held topic poll finishes (no duplicate echo)
  let order2Ok ← do
    let mem ← Db.Memory.Database.new
    let .ok () ← mem.declareSchema FeedDb.schema | mem.close; pure false
    let store := mem.store FeedDb String [lanes_ws_feed.table.name]
    let heldWatch ← IO.mkRef (none : Option (BaseIO Unit))
    let holdNextWatch ← IO.mkRef true
    let baseBackend := store.backend.mapCmd fun c => (Lanes.CmdKind.cmdKind c, feedHandler.run c)
    let raceBackend : Db.Backend FeedDb String FeedCmd := {
      State := baseBackend.State
      openCore := baseBackend.openCore
      driver := fun h =>
        let d := baseBackend.driver h
        { d with
          query := fun id kind m q k => do
            if kind == "topicRace.watch" then
              if ← holdNextWatch.modifyGet fun b => (b, false) then
                d.query id kind m q fun out => do
                  heldWatch.set (some (k out))
              else
                d.query id kind m q k
            else
              d.query id kind m q k } }
    let server ← Http.serve
      (Http.Site.serveBackend raceRouter raceBackend
        (opts := { announcements := some mem.announcements }))
      { port := 0, cores := 1, tick_ms := 20 }
    let reqWire := WebSocket.upgradeWire "127.0.0.1" ["race", "r2"] "dGhlIHNhbXBsZSBub25jZQ=="
      [("Origin", "http://ws.test")]
    try
      let sock ← TCP.Socket.Client.mk
      sock.connect (.v4 ⟨.ofParts 127 0 0 1, server.port⟩)
      sock.send reqWire
      let (buf, head, _) ← recvTexts sock (fun _ => true)
      Async.sleep 40
      sock.send (masked .text "mine".toUTF8)
      let (buf, _, texts1) ← recvTexts sock (·.length ≥ 1) buf
      -- Release the held watch poll after `onMessage` already finished and advanced subCursor to 1
      if let some resume ← heldWatch.modifyGet fun r => (r, none) then resume
      Async.sleep 60
      sock.send (masked .text "ping".toUTF8)
      let (_, _, texts2) ← recvTexts sock (·.length ≥ 2) buf
      try sock.shutdown catch _ => pure ()
      pure (head.startsWith "HTTP/1.1 101"
        && texts1 == ["1:mine"]
        && texts2 == ["1:mine", "seen:1"])
    finally
      server.stop
      mem.close
  -- Case 3: lagged eviction (`1012`) calls `driver.cancel` for the evicted socket's `ReqId`
  let lagCancelOk ← do
    let mem ← Db.Memory.Database.new
    let .ok () ← mem.declareSchema FeedDb.schema | mem.close; pure false
    let store := mem.store FeedDb String [lanes_ws_feed.table.name]
    let pingReqId ← IO.mkRef (none : Option Lanes.Runtime.ReqId)
    let cancelled ← IO.mkRef ([] : List Lanes.Runtime.ReqId)
    let baseBackend := store.backend.mapCmd fun c => (Lanes.CmdKind.cmdKind c, feedHandler.run c)
    let cancelBackend : Db.Backend FeedDb String FeedCmd := {
      State := baseBackend.State
      openCore := baseBackend.openCore
      driver := fun h =>
        let d := baseBackend.driver h
        { d with
          query := fun id kind m q k => do
            if kind == "topicRace.ws" then
              pingReqId.set (some id)
              -- Keep the query in flight so eviction must cancel `id`
              pure ()
            else
              d.query id kind m q k
          cancel := fun id => do
            cancelled.modify (id :: ·)
            d.cancel id } }
    let server ← Http.serve
      (Http.Site.serveBackend raceRouter cancelBackend
        (opts := { announcements := some mem.announcements, wsTopics := { ring_max := 1 } }))
      { port := 0, cores := 1, tick_ms := 20 }
    let reqWire := WebSocket.upgradeWire "127.0.0.1" ["race", "r3"] "dGhlIHNhbXBsZSBub25jZQ=="
      [("Origin", "http://ws.test")]
    try
      let sock ← TCP.Socket.Client.mk
      sock.connect (.v4 ⟨.ofParts 127 0 0 1, server.port⟩)
      sock.send reqWire
      let (_, head, _) ← recvTexts sock (fun _ => true)
      Async.sleep 40
      -- Start an in-flight `onMessage` query on this socket
      sock.send (masked .text "ping".toUTF8)
      Async.sleep 40
      -- Commit 2 rows in one burst so `ring_max := 1` advances `floorCursor` to 1 > subCursor 0
      let _ ← Lanes.block (store.txn "direct.post" (← Moment.read) (do
        let _ ← postRow "row1"
        postRow "row2"))
      Async.sleep 120
      let reqId? ← pingReqId.get
      let cIds ← cancelled.get
      try sock.shutdown catch _ => pure ()
      pure (head.startsWith "HTTP/1.1 101"
        && match reqId? with | some rid => cIds.contains rid | none => false)
    finally
      server.stop
      mem.close
  -- Case 4: in-flight `onMessage` commits a row and echoes it while a concurrent topic poll sees
  -- that same row BEFORE `onMessage` finishes: deferred batch must be deduplicated so the client
  -- receives the row EXACTLY ONCE!
  let echoDedupOk ← do
    let mem ← Db.Memory.Database.new
    let .ok () ← mem.declareSchema FeedDb.schema | mem.close; pure false
    let store := mem.store FeedDb String [lanes_ws_feed.table.name]
    let echoRouter : Http.Router FeedDb String FeedCmd :=
      let sub : Http.SubRouter FeedDb String FeedCmd := {
        name := "echoSub"
        auth := { origin := some "http://ws.test" }
        endpoints := [
          .ws "topicEcho" (.get (Http.Path.pre "echo" Http.Path.slug)) .anon
            (onConnect := fun _ => return .accept (0 : Int64) [])
            (onMessage := fun _ cursor msg => do
              match msg with
              | .text "ping" => return .reply cursor [.text s!"seen:{cursor}"]
              | .text body =>
                match ← Http.RouteM.runCmd (FeedCmd.post body) with
                | .ok row =>
                  -- Post-commit read kept in flight while topic poll runs!
                  let _ ← Http.RouteM.runQuery (feedAfter cursor)
                  return .reply row.id [.text s!"{row.id}:{row.body}"]
                | .aborted _ | .failed _ | .unknown _ => return .reply cursor []
              | .binary _ => return .close 1003 "text frames only")
            (watch := .topic
              (subscribe := fun r cursor => { topic := r.captures.text, initCursor := cursor })
              (poll := fun _ _ cursor => do
                let rows ← feedAfter cursor
                return rows.map fun row =>
                  { cursor := row.id, frames := [.text s!"{row.id}:{row.body}"] })
              (advance := fun _ c => c)
              (cursorOf := fun c => some c))
        ] }
      Http.Router.of [sub.mount]
    let heldPostRead ← IO.mkRef (none : Option (BaseIO Unit))
    let holdNextPostRead ← IO.mkRef true
    let baseBackend := store.backend.mapCmd fun c => (Lanes.CmdKind.cmdKind c, feedHandler.run c)
    let dedupBackend : Db.Backend FeedDb String FeedCmd := {
      State := baseBackend.State
      openCore := baseBackend.openCore
      driver := fun h =>
        let d := baseBackend.driver h
        { d with
          query := fun id kind m q k => do
            if kind == "topicEcho.ws" then
              if ← holdNextPostRead.modifyGet fun b => (b, false) then
                d.query id kind m q fun out => do
                  heldPostRead.set (some (k out))
              else
                d.query id kind m q k
            else if kind == "topicEcho.watch" then
              d.query id kind m q fun out => do
                k out
                -- Release held `onMessage` AFTER topic poll saw row 1 and deferred it
                if let some resume ← heldPostRead.modifyGet fun r => (r, none) then
                  resume
            else
              d.query id kind m q k } }
    let server ← Http.serve
      (Http.Site.serveBackend echoRouter dedupBackend
        (opts := { announcements := some mem.announcements }))
      { port := 0, cores := 1, tick_ms := 20 }
    let reqWire := WebSocket.upgradeWire "127.0.0.1" ["echo", "r4"] "dGhlIHNhbXBsZSBub25jZQ=="
      [("Origin", "http://ws.test")]
    try
      let sock ← TCP.Socket.Client.mk
      sock.connect (.v4 ⟨.ofParts 127 0 0 1, server.port⟩)
      sock.send reqWire
      let (buf, head, _) ← recvTexts sock (fun _ => true)
      Async.sleep 40
      sock.send (masked .text "once".toUTF8)
      let (buf, _, texts1) ← recvTexts sock (·.length ≥ 1) buf
      Async.sleep 60
      sock.send (masked .text "ping".toUTF8)
      let (_, _, texts2) ← recvTexts sock (·.length ≥ 2) buf
      try sock.shutdown catch _ => pure ()
      pure (head.startsWith "HTTP/1.1 101"
        && texts1 == ["1:once"]
        && texts2 == ["1:once", "seen:1"])
    finally
      server.stop
      mem.close
  -- Case 5: rapid disconnect + rejoin on the same topic while S1's poll (R1) is in flight:
  -- R1's stale callback must NOT corrupt S2's recycled topic (neither delivering stale batches nor
  -- clearing S2's inFlight flag to break single-flight).
  let recycleRaceOk ← do
    let mem ← Db.Memory.Database.new
    let .ok () ← mem.declareSchema FeedDb.schema | mem.close; pure false
    let store := mem.store FeedDb String [lanes_ws_feed.table.name]
    let watchStarts ← IO.mkRef (0 : Nat)
    let heldWatch1 ← IO.mkRef (none : Option (BaseIO Unit))
    let heldWatch2 ← IO.mkRef (none : Option (BaseIO Unit))
    let baseBackend := store.backend.mapCmd fun c => (Lanes.CmdKind.cmdKind c, feedHandler.run c)
    let recycleBackend : Db.Backend FeedDb String FeedCmd := {
      State := baseBackend.State
      openCore := baseBackend.openCore
      driver := fun h =>
        let d := baseBackend.driver h
        { d with
          query := fun id kind m q k => do
            if kind == "topicRace.watch" then
              let n ← watchStarts.modifyGet fun c => (c + 1, c + 1)
              if n == 1 then
                -- Hold S1's watch poll (R1) with a row so it would corrupt S2 if applied
                d.query id kind m q fun out => heldWatch1.set (some (k out))
              else if n == 2 then
                -- Hold S2's watch poll (R2) so it stays in flight while R1's stale callback fires
                d.query id kind m q fun out => heldWatch2.set (some (k out))
              else
                d.query id kind m q k
            else
              d.query id kind m q k } }
    let server ← Http.serve
      (Http.Site.serveBackend raceRouter recycleBackend
        (opts := { announcements := some mem.announcements }))
      { port := 0, cores := 1, tick_ms := 20 }
    let reqWire := WebSocket.upgradeWire "127.0.0.1" ["race", "r5"] "dGhlIHNhbXBsZSBub25jZQ=="
      [("Origin", "http://ws.test")]
    try
      -- Insert row 1 so S1's poll R1 captures a non-empty batch ["1:stale"]
      let _ ← Lanes.block (store.txn "direct.post" (← Moment.read) (postRow "stale"))
      -- Connect S1; announcements tick starts R1 and holds it
      let sock1 ← TCP.Socket.Client.mk
      sock1.connect (.v4 ⟨.ofParts 127 0 0 1, server.port⟩)
      sock1.send reqWire
      let (_, head1, _) ← recvTexts sock1 (fun _ => true)
      -- Trigger announcement so R1 starts
      let _ ← Lanes.block (store.txn "direct.post" (← Moment.read) (postRow "row2"))
      Async.sleep 60
      let started1 ← watchStarts.get
      -- Disconnect S1 while R1 is still held in flight (leaveTopic cancels R1 and erases "r5")
      try sock1.shutdown catch _ => pure ()
      Async.sleep 50
      -- Immediately connect S2 to the SAME topic "r5"
      let sock2 ← TCP.Socket.Client.mk
      sock2.connect (.v4 ⟨.ofParts 127 0 0 1, server.port⟩)
      sock2.send reqWire
      let (buf2, head2, _) ← recvTexts sock2 (fun _ => true)
      -- Trigger announcement so S2's poll R2 starts and is held in flight
      let _ ← Lanes.block (store.txn "direct.post" (← Moment.read) (postRow "row3"))
      Async.sleep 60
      let started2 ← watchStarts.get
      -- Now fire R1's stale callback while R2 is STILL in flight!
      if let some resume1 ← heldWatch1.modifyGet fun r => (r, none) then resume1
      -- Trigger another announcement while R2 is still in flight: if R1 cleared entry2.inFlight,
      -- this would launch a 3rd concurrent poll (breaking single-flight)!
      let _ ← Lanes.block (store.txn "direct.post" (← Moment.read) (postRow "row4"))
      Async.sleep 60
      let startedDuringR2 ← watchStarts.get
      -- S2 should NOT have received R1's stale batch while R2 is still in flight; ping checks cursor is still 0
      sock2.send (masked .text "ping".toUTF8)
      let (buf2, _, textsWhileR2) ← recvTexts sock2 (·.length ≥ 1) buf2
      -- Now release R2; S2 should receive R2's batches cleanly and then the pending repoll for row4
      if let some resume2 ← heldWatch2.modifyGet fun r => (r, none) then resume2
      let (_, _, textsFinal) ← recvTexts sock2 (·.length ≥ 5) buf2
      try sock2.shutdown catch _ => pure ()
      pure (head1.startsWith "HTTP/1.1 101"
        && head2.startsWith "HTTP/1.1 101"
        && started1 == 1
        && started2 == 2
        && startedDuringR2 == 2
        && textsWhileR2 == ["seen:0"]
        && textsFinal == ["seen:0", "1:stale", "2:row2", "3:row3", "4:row4"])
    finally
      server.stop
      mem.close
  return [
    ("websocket live topic race: topic advance during in-flight onMessage is merged into stateRef", order1Ok),
    ("websocket live topic race: onMessage completing before topic poll deduplicates echo", order2Ok),
    ("websocket live topic race: lagged eviction (1012) cancels in-flight driver query for socket", lagCancelOk),
    ("websocket live topic race: concurrent topic poll during in-flight onMessage echo delivers row once", echoDedupOk),
    ("websocket live topic race: stale pollTopic callback after disconnect+rejoin does not corrupt recycled topic", recycleRaceOk) ]

open Std Std.Async in
/-- Live regression test for WebSocket 101 upgrade ordering (#1308):
1. When a client pipelines a WebSocket text frame in the same TCP write as the HTTP Upgrade headers
   and immediately sends a second frame, `onAttached` (`initialSend` `"welcome"`) runs before
   `onMessage`, and the pipelined `rest` frame (`"first"`) is delivered before kernel-buffered bytes
   (`"second"`).
2. When a client pipelines the first half of a masked text frame with the HTTP Upgrade headers and
   sends the remaining bytes separately, `rest` is fed before `wsPump` reads the remainder so the
   frame is reassembled without stream corruption. -/
def pipelinedUpgradeLive : Async (List (String × Bool)) := do
  let pipeRouter : Http.Router Unit String Db.NoCmd :=
    let sub : Http.SubRouter Unit String Db.NoCmd := {
      name := "pipe"
      auth := { origin := some "http://ws.test" }
      endpoints := [
        .ws "ord" (.get (.seg "ord")) .anon
          (onConnect := fun _ => return .accept (0 : Nat) [.text "welcome"])
          (onMessage := fun _ n msg =>
            match msg with
            | .text s => return .reply (n + 1) [.text s!"{n}:{s}"]
            | .binary _ => return .close 1003 "text only")
      ] }
    Http.Router.of [sub.mount]
  let mem ← Db.Memory.Database.new
  let store := mem.store Unit String
  let server ← Http.serve (Http.Site.serve pipeRouter store (fun c => nomatch c))
    { port := 0, cores := 1, tick_ms := 20 }
  let reqWire := WebSocket.upgradeWire "127.0.0.1" ["ord"] "dGhlIHNhbXBsZSBub25jZQ=="
    [("Origin", "http://ws.test")]
  let (twoFramesOk, splitFrameOk) ← try
    -- Case 1: full frame pipelined with Upgrade headers + immediate second frame
    let sock1 ← TCP.Socket.Client.mk
    sock1.connect (.v4 ⟨.ofParts 127 0 0 1, server.port⟩)
    sock1.send (reqWire ++ masked .text "first".toUTF8)
    sock1.send (masked .text "second".toUTF8)
    let (_, head1, texts1) ← recvTexts sock1 (·.length ≥ 3)
    try sock1.shutdown catch _ => pure ()
    -- Case 2: partial frame pipelined with Upgrade headers + rest of frame in second write
    let sock2 ← TCP.Socket.Client.mk
    sock2.connect (.v4 ⟨.ofParts 127 0 0 1, server.port⟩)
    let wholeFrame := masked .text "split-frame-payload".toUTF8
    let mid := wholeFrame.size / 2
    sock2.send (reqWire ++ wholeFrame.extract 0 mid)
    sock2.send (wholeFrame.extract mid wholeFrame.size)
    let (_, head2, texts2) ← recvTexts sock2 (·.length ≥ 2)
    try sock2.shutdown catch _ => pure ()
    pure (head1.startsWith "HTTP/1.1 101" && texts1 == ["welcome", "0:first", "1:second"],
      head2.startsWith "HTTP/1.1 101" && texts2 == ["welcome", "0:split-frame-payload"])
  finally
    server.stop
    mem.close
  return [
    ("websocket live: pipelined frame with 101 Upgrade preserves onAttached -> rest -> wsPump order",
      twoFramesOk),
    ("websocket live: partial frame split across 101 Upgrade buffer and socket reassembles cleanly",
      splitFrameOk) ]

/-! ### Announcement-driven `WsWatch.changes`, `TableRef.keysFromChanges`, `ChangeQueue` / `ChangeHub`, and live PostgreSQL multi-lane `freshId` stress test -/

/-- Pure unit tests for `TableRef.keysFromChanges`, `WsTopic.ChangeQueue`, and `WsTopic.ChangeHub`. -/
def wsChangesUnitTests : List (String × Bool) :=
  open Http.WsTopic in
  let tbl := lanes_ws_feed.table
  let otherTable : Sql.Table := { tbl with name := "other_table" }
  let cRow1 := Db.Change.ofRow tbl [.int 42, .text "hello"]
  let cKey2 := Db.Change.ofKey tbl [.int 7]
  let cOther := Db.Change.ofRow otherTable [.int 99, .text "ignored"]
  let cOtherCoarse : Db.Change := { table := otherTable.name, cells := [] }
  let cCoarse : Db.Change := { table := tbl.name, cells := [] }
  let keysOk :=
    FeedDb.feedRef.keysFromChanges [] == some []
    && FeedDb.feedRef.keysFromChanges [cOther, cRow1, cOtherCoarse, cKey2] == some [42, 7]
    && FeedDb.feedRef.keysFromChanges [cRow1, cCoarse, cKey2] == none
  -- ChangeQueue bounds and sticky fail-closed `.lost`
  let v0 : Db.Version := Db.Version.ofCount 1
  let q0 := ChangeQueue.empty
  let q1 := q0.push 3 (.commit v0 [cRow1, cKey2])
  let q2 := q1.push 3 (.commit v0 [cOther])
  let qOver := q2.push 3 (.commit v0 [cRow1])
  let qLost := q1.push 3 (.lost v0)
  let qSticky := qLost.push 3 (.commit v0 [cRow1])
  let (qDrained, qReset) := q2.drain
  let queueOk :=
    q1 == .ready [cRow1, cKey2]
    && q2 == .ready [cRow1, cKey2, cOther]
    && qOver == .lost
    && qLost == .lost
    && qSticky == .lost
    && qDrained == .ready [cRow1, cKey2, cOther]
    && qReset == .ready []
    && qReset.isEmpty
  -- ChangeHub: topics_max, pushAll ignores unopened topics, leave_last_erases, evictAll
  let cfg : Config := { topics_max := 2, changes_max := 4 }
  let kA : TopicKey := ("chg", "roomA")
  let kB : TopicKey := ("chg", "roomB")
  let kC : TopicKey := ("chg", "roomC")
  -- Startup Heard.lost before any topic joins does NOT poison subsequent joins
  let h0 := ChangeHub.empty.pushAll cfg (.lost v0)
  let (h1, okA1) := h0.join cfg kA 1
  let (h2, okA2) := h1.join cfg kA 2
  let (h3, okB1) := h2.join cfg kB 3
  let (h4, okC1) := h3.join cfg kC 4
  let h5 := h4.pushAll cfg (.commit v0 [cRow1])
  let (h6, drA) := h5.drain kA
  let (h7, erasedA1) := h6.leave kA 1
  let (h8, erasedA2) := h7.leave kA 2
  let (h9, evictedB) := h8.evictAll kB
  let hubOk :=
    okA1 && okA2 && okB1 && !okC1
    && drA == .ready [cRow1]
    && !erasedA1 && erasedA2
    && (h8.topic? kA).isNone
    && evictedB == [3]
    && (h9.topic? kB).isNone
  [ ("wsChanges: TableRef.keysFromChanges extracts exact keys and fails closed on coarsened changes", keysOk),
    ("wsChanges: ChangeQueue enforces cap, fails closed on Heard.lost/overflow, and drains cleanly", queueOk),
    ("wsChanges: ChangeHub enforces topics_max, ignores pre-join Heard.lost, and cleans up on leave/evict", hubOk) ]

/-- Router using `WsWatch.changesTotal` + `TableRef.keysFromChanges` + `TableRef.getManyChunked`
for `Loopback.pollChanges` tests. -/
def changesFeedRouter (onLostFrames : List WebSocket.Message := []) :
    Http.Router FeedDb String FeedCmd :=
  let sub : Http.SubRouter FeedDb String FeedCmd := {
    name := "changesSub"
    auth := { origin := some "http://ws.test" }
    endpoints := [
      .ws "changesFeed" (.get (Http.Path.pre "changes" Http.Path.slug)) .anon
        (onConnect := fun _ => return .accept () [])
        (onMessage := fun _ _ msg => do
          match msg with
          | .text body =>
            discard <| Http.RouteM.runCmd (FeedCmd.post body)
            return .reply () []
          | .binary _ => return .close 1003 "text frames only")
        (watch := .changesTotal
          (topic := fun r _ => r.captures.text)
          (onChanges := fun _ room cs => do
            match FeedDb.feedRef.keysFromChanges cs with
            | none => return none
            | some keys =>
              if keys.isEmpty then return some []
              let rows ← FeedDb.feedRef.getManyChunked keys
              let frames := rows.filterMap fun row =>
                if row.body.startsWith (room ++ ":") then
                  some (.text s!"{row.id}:{row.body}")
                else none
              return some frames)
          (onLost := fun _ _ => onLostFrames))
    ] }
  Http.Router.of [sub.mount]

/-- Pure `Loopback.pollChanges` tests: O(1) shared query across 5 sockets, fail-closed `1012` on
`Heard.lost` or coarsened change, custom `onLost` resync frames, and `1013` on `topics_max`. -/
def loopbackChangesTests : List (String × Bool) :=
  let wsReq (room : String) : Http.Request :=
    { method := .get, path := ["changes", room]
      headers := [("upgrade", "websocket"), ("connection", "Upgrade"),
        ("sec-websocket-key", "dGhlIHNhbXBsZSBub25jZQ=="), ("sec-websocket-version", "13"),
        ("origin", "http://ws.test")] }
  let texts (ms : List WebSocket.Message) : List String :=
    ms.filterMap fun | .text s => some s | .binary _ => none
  let v1 : Db.Version := Db.Version.ofCount 1
  -- 1. 5 sockets on "alpha": 1 commit → 1 shared DB query, all 5 receive the frame
  let lb0 := Http.Loopback.ofSchema (changesFeedRouter []) feedHandler.run FeedDb.empty
  let (lb1, conns) := (List.range 5).foldl (fun (lb, acc) _ =>
    match lb.connectWs (wsReq "alpha") with
    | (lb', .ok (c, _)) => (lb', acc ++ [c])
    | (lb', .error _) => (lb', acc)) (lb0, [])
  let (lb2, conns) := match conns with
    | c0 :: rest =>
      let (lb', c0', _) := c0.send lb1 (.text "alpha:hi")
      (lb', c0' :: rest)
    | [] => (lb1, [])
  let cChange := Db.Change.ofRow lanes_ws_feed.table [.int 1, .text "alpha:hi"]
  let (hub1, conns1, frames1, q1) :=
    lb2.pollChanges {} Http.WsTopic.ChangeHub.empty conns (.commit v1 [cChange])
  let fanOutOk := conns1.length == 5
    && q1 == 1
    && frames1.all (fun fs => texts fs == ["1:alpha:hi"])
  -- 2. Coarsened change (cells := []) with empty onLost → closes all 5 sockets with 1012 "lagged"
  let cCoarse : Db.Change := { table := lanes_ws_feed.table.name, cells := [] }
  let (hub2, conns2, _, _) :=
    lb2.pollChanges {} hub1 conns1 (.commit v1 [cCoarse])
  let coarseClosedOk := conns2.all (fun c => c.closed && c.closeCode == some 1012 && c.closeReason == "lagged")
    && (hub2.topic? ("changesFeed", "alpha")).isNone
  -- 3. Custom onLost frames on Heard.lost → delivers RESYNC and keeps socket open
  let lbL0 := Http.Loopback.ofSchema (changesFeedRouter [.text "RESYNC"]) feedHandler.run FeedDb.empty
  let (lbL1, cL?) := lbL0.connectWs (wsReq "beta")
  let onLostOk := match cL? with
    | .ok (cL, _) =>
      let (_, connsL, framesL, qL) :=
        lbL1.pollChanges {} Http.WsTopic.ChangeHub.empty [cL] (.lost v1)
      qL == 0
      && (connsL.all fun c => !c.closed)
      && (framesL.map texts == [["RESYNC"]])
    | .error _ => false
  -- 4. topics_max := 1 closes second topic's socket with 1013 "topics full"
  let lbF0 := Http.Loopback.ofSchema (changesFeedRouter []) feedHandler.run FeedDb.empty
  let (lbF1, cA?) := lbF0.connectWs (wsReq "t1")
  let (lbF2, cB?) := lbF1.connectWs (wsReq "t2")
  let fullOk := match cA?, cB? with
    | .ok (cA, _), .ok (cB, _) =>
      let cfg : Http.WsTopic.Config := { topics_max := 1 }
      let (_, connsF, _, _) :=
        lbF2.pollChanges cfg Http.WsTopic.ChangeHub.empty [cA, cB] (.commit v1 [])
      match connsF with
      | [a', b'] => !a'.closed && b'.closed && b'.closeCode == some 1013 && b'.closeReason == "topics full"
      | _ => false
    | _, _ => false
  [ ("ws loopback pollChanges: 5 sockets run 1 shared DB query and all receive committed frame", fanOutOk),
    ("ws loopback pollChanges: coarsened change with empty onLost closes sockets 1012 lagged", coarseClosedOk),
    ("ws loopback pollChanges: Heard.lost with non-empty onLost delivers resync frames and keeps open", onLostOk),
    ("ws loopback pollChanges: topics_max overflow closes joining socket 1013 topics full", fullOk) ]

/-! ### Live PostgreSQL concurrent multi-lane `freshId` stress test for `WsWatch.changesTotal` -/

lanes_data structure FreshRow where
  id : Int64
  body : String
  deriving DecidableEq, Repr
  table lanes_ws_fresh key id

lanes_data schema FreshDb where
  fresh : lanes_ws_fresh

def insertFreshRow (body : String) : TxnM FreshDb String Int64 := do
  let id ← DbM.freshId
  if ← FreshDb.freshRef.insert { id, body } then return id
  else DbM.abort "freshId collision"

def freshSeq : Postgres.Sql.Sequence := { name := "lanes_ws_fresh_ids", block := 1024 }

def freshMigration : String × String :=
  ("0001_lanes_ws_fresh.sql",
    "CREATE SEQUENCE lanes_ws_fresh_ids INCREMENT BY 1024 START WITH 1;\n"
    ++ "CREATE TABLE lanes_ws_fresh (id bigint NOT NULL PRIMARY KEY, body text COLLATE \"C\" NOT NULL);\n")

def freshChangesRouter : Http.Router FreshDb String Db.NoCmd :=
  let sub : Http.SubRouter FreshDb String Db.NoCmd := {
    name := "freshSub"
    auth := { origin := some "http://ws.test" }
    endpoints := [
      .ws "freshChanges" (.get (.seg "fresh")) .anon
        (onConnect := fun _ => return .accept () [])
        (onMessage := fun _ _ _ => return .reply () [])
        (watch := .changesTotal
          (topic := fun _ _ => "all")
          (onChanges := fun _ _ cs => do
            match FreshDb.freshRef.keysFromChanges cs with
            | none => return none
            | some keys =>
              if keys.isEmpty then return some []
              let rows ← FreshDb.freshRef.getManyChunked keys
              return some (rows.map fun r => .text s!"{r.id}:{r.body}")))
    ] }
  Http.Router.of [sub.mount]

open Std Std.Async Lanes.Postgres LanesTests.PostgresLive in
/-- Live PostgreSQL concurrent multi-lane / multi-replica `freshId` stress test:
opens TWO `Postgres.Database` instances (simulating 2 replicas, each with `Pool.Config.max := 4`
and its own 1,024-ID `lanes_ws_fresh_ids` lanes), `live table` keyed by `DbM.freshId`,
`WsWatch.changesTotal` endpoint on replica 1, 64 concurrent writes split across both replicas →
guarantees deterministic multi-lane `freshId` striping (`id span >= 1024`) on every machine and
asserts the WebSocket client receives 100% of all 64 committed IDs (ZERO dropped events!). -/
def changesConcurrentFreshIdPgLive : Async (List (String × Bool)) := do
  let some base ← PostgresLive.server
    | return ← Lanes.Testing.skip "websocket wsChanges postgres freshId" .postgres
  let errors ← Database.once base (Postgres.reset FreshDb.schema [freshMigration.1] [freshSeq])
  unless errors.isEmpty do
    return [(s!"websocket wsChanges pg freshId: reset failed: {errors}", false)]
  let liveTables := [lanes_ws_fresh.table.name]
  let pool1 ← Pool.new base { max := 4, waiting_max := 64 }
  let db1 ← Database.open { pool := pool1, migrations := [freshMigration], attempts_max := 8, source := some ⟨freshSeq⟩ }
  let prepErrs ← db1.prepareSchema FreshDb.schema liveTables
  unless prepErrs.isEmpty do
    db1.close
    return [(s!"websocket wsChanges pg freshId: prepareSchema failed: {prepErrs}", false)]
  let pool2 ← Pool.new base { max := 4, waiting_max := 64 }
  let db2 ← Database.open { pool := pool2, migrations := [freshMigration], attempts_max := 8, source := some ⟨freshSeq⟩ }
  let store1 := db1.store FreshDb String liveTables
  let store2 := db2.store FreshDb String liveTables
  let server ← Http.serve
    (Http.Site.serve freshChangesRouter store1 (fun c => nomatch c)
      (opts := { announcements := some db1.announcements }))
    { port := 0, cores := 1, tick_ms := 10 }
  let (allCommitted, allReceived, multiLane) ← try
    -- Wait briefly for startup announcement listener to settle, then connect WebSocket client
    Async.sleep 150
    let sock ← TCP.Socket.Client.mk
    sock.connect (.v4 ⟨.ofParts 127 0 0 1, server.port⟩)
    let reqWire := WebSocket.upgradeWire "127.0.0.1" ["fresh"] "dGhlIHNhbXBsZSBub25jZQ=="
      [("Origin", "http://ws.test")]
    sock.send reqWire
    let (buf0, head, _) ← recvTexts sock (fun _ => true)
    let upgraded := head.startsWith "HTTP/1.1 101"
    -- Wait for `onAttached` to register the socket in `wsChanges`
    Async.sleep 100
    -- Launch 64 concurrent writes split across both replicas using `DbM.freshId`
    let nWrites := 64
    let mut tasks : Array (Task (Except IO.Error (Db.Outcome String Int64))) := #[]
    for i in [0:nWrites] do
      let targetStore := if i % 2 == 0 then store1 else store2
      let t ← IO.asTask (prio := .dedicated) do
        Lanes.block (targetStore.txn "fresh.insert" (← Moment.read) (insertFreshRow s!"msg-{i}"))
      tasks := tasks.push t
    let mut committedIds : Std.HashSet Int64 := {}
    let mut minId : Int64 := Int64.maxValue
    let mut maxId : Int64 := Int64.minValue
    for t in tasks do
      match t.get with
      | .ok (.ok id) =>
        committedIds := committedIds.insert id
        if id < minId then minId := id
        if id > maxId then maxId := id
      | _ => pure ()
    -- Read WebSocket frames until we have seen all 64 committed IDs (or timeout)
    let mut buf := buf0
    let mut seenIds : Std.HashSet Int64 := {}
    for _ in [0:200] do
      match splitHead buf with
      | some (_, rest) =>
        for f in framesOf rest do
          if f.opcode == .text then
            if let some txt := String.fromUTF8? f.payload then
              if let some idStr := (txt.splitOn ":").head? then
                if let some idNat := idStr.toNat? then
                  seenIds := seenIds.insert (Int64.ofNat idNat)
      | none => pure ()
      if seenIds.size ≥ committedIds.size && committedIds.size == nWrites then break
      let chunk? ← Async.race (sock.recv? 4096) (do Async.sleep 500; return none)
      match chunk? with
      | some b => buf := buf ++ b
      | none => break
    try sock.shutdown catch _ => pure ()
    let everyCommittedSeen := committedIds.toList.all fun id => seenIds.contains id
    -- Two replicas draw disjoint 1,024-ID blocks, guaranteeing id span >= 1,024 deterministically
    let span := maxId.toInt - minId.toInt
    pure (upgraded && committedIds.size == nWrites,
      upgraded && committedIds.size == nWrites && everyCommittedSeen,
      decide (1024 ≤ span))
  finally
    server.stop
    db2.close
    db1.close
  return [
    ("websocket wsChanges pg freshId: all 64 concurrent writes across 2-replica 8-lane pool commit", allCommitted),
    ("websocket wsChanges pg freshId: multi-lane freshId striping exercised (id span >= 1024)", multiLane),
    ("websocket wsChanges pg freshId: WebSocket client receives 100% of all 64 committed IDs (0 dropped)", allReceived) ]

open Std Std.Async in
/-- Deterministic live tests for `Serve.lean` `WsWatch.changes` edge cases:
1. `onConnect` → `wsAttached` replay: a commit announced after `onConnect` starts its DB snapshot
   but before `wsAttached` joins the change topic is replayed (never missed).
2. `opts.announcements = none`: `.changes` subscriptions fail closed immediately with `1012`
   instead of silently hanging with no updates.
3. Shared `topics_max`: cursor `.topic` and `.changes` hubs enforce one combined per-core
   admission budget (admitting up to `topics_max` mixed topics and closing overflow with `1013`). -/
def changesEdgeCasesLive : Async (List (String × Bool)) := do
  -- Helper to read frames until a close frame arrives (or short timeout)
  let recvCloseCode (sock : TCP.Socket.Client) (buf0 : ByteArray) : Async (Option Nat) := do
    let findClose (b : ByteArray) : Option Nat :=
      match splitHead b with
      | none => none
      | some (_, rest) =>
        (framesOf rest).findSome? fun f =>
          if f.opcode == .close && f.payload.size ≥ 2 then some (closeCode f) else none
    let mut buf := buf0
    for _ in [0:15] do
      if let some c := findClose buf then return some c
      let chunk? ← Async.race (sock.recv? 4096) (do Async.sleep 150; return none)
      match chunk? with
      | some b => buf := buf ++ b
      | none => break
    return findClose buf

  -- 1. `onConnect` → `wsAttached` replay test
  let replayRouter : Http.Router FeedDb String FeedCmd :=
    let sub : Http.SubRouter FeedDb String FeedCmd := {
      name := "replaySub"
      auth := { origin := some "http://ws.test" }
      endpoints := [
        .ws "changesReplay" (.get (.seg "replay")) .anon
          (onConnect := fun _ => do
            match ← Http.HandlerM.query (feedAfter 0) with
            | .ok rows =>
              let initMsgs := rows.map fun r => .text s!"init:{r.id}:{r.body}"
              return .accept () initMsgs
            | .error _ => return .reject (.text "err" 500))
          (onMessage := fun _ _ _ => return .reply () [])
          (watch := .changesTotal
            (topic := fun _ _ => "room")
            (onChanges := fun _ _ cs => do
              match FeedDb.feedRef.keysFromChanges cs with
              | none => return none
              | some keys =>
                if keys.isEmpty then return some []
                let rows ← FeedDb.feedRef.getManyChunked keys
                return some (rows.map fun r => .text s!"live:{r.id}:{r.body}")))
      ] }
    Http.Router.of [sub.mount]
  let mem1 ← Db.Memory.Database.new
  let .ok () ← mem1.declareSchema FeedDb.schema
    | mem1.close; return [("wsChanges live edge cases: schema1", false)]
  let store1 := mem1.store FeedDb String [lanes_ws_feed.table.name]
  let baseBackend1 := store1.backend.mapCmd fun c => (Lanes.CmdKind.cmdKind c, feedHandler.run c)
  let heldConnect ← IO.mkRef (none : Option (BaseIO Unit))
  let releaseConnect ← IO.mkRef false
  let holdingBackend : Db.Backend FeedDb String FeedCmd := {
    State := baseBackend1.State
    openCore := baseBackend1.openCore
    driver := fun h =>
      let d := baseBackend1.driver h
      { d with
        tick := do
          d.tick
          if ← releaseConnect.get then
            if let some resume ← heldConnect.modifyGet fun r => (r, none) then
              resume
        query := fun id kind m q k => do
          if kind == "changesReplay" then
            -- Run onConnect's DB snapshot NOW (sees empty table), then hold its callback
            -- until after a commit is announced while onConnect is still in flight!
            d.query id kind m q fun outcome => do
              heldConnect.set (some (k outcome))
          else
            d.query id kind m q k } }
  let srv1 ← Http.serve
    (Http.Site.serveBackend replayRouter holdingBackend
      (opts := { announcements := some mem1.announcements }))
    { port := 0, cores := 1, tick_ms := 10 }
  let replayOk ← try
    let sock ← TCP.Socket.Client.mk
    sock.connect (.v4 ⟨.ofParts 127 0 0 1, srv1.port⟩)
    let reqWire := WebSocket.upgradeWire "127.0.0.1" ["replay"] "dGhlIHNhbXBsZSBub25jZQ=="
      [("Origin", "http://ws.test")]
    sock.send reqWire
    -- Wait for onConnect's query to be held
    for _ in [0:50] do
      if (← heldConnect.get).isSome then break
      Async.sleep 10
    -- Commit a row WHILE onConnect is in flight (BEFORE 101 / wsAttached!)
    let _ ← Lanes.block (store1.txn "intervening" (← Moment.read) (postRow "during-onConnect"))
    -- Give announcement listener a moment to record the commit
    Async.sleep 30
    -- Release onConnect on the core loop's next tick so upgrade completes and wsAttached runs
    releaseConnect.set true
    let (_, head, texts) ← recvTexts sock (·.length ≥ 1)
    try sock.shutdown catch _ => pure ()
    pure (head.startsWith "HTTP/1.1 101" && texts == ["live:1:during-onConnect"])
  finally
    srv1.stop
    mem1.close

  -- 2. `opts.announcements = none` fails closed immediately with 1012
  let mem2 ← Db.Memory.Database.new
  let .ok () ← mem2.declareSchema FeedDb.schema
    | mem2.close; return [("wsChanges live edge cases: schema2", false)]
  let store2 := mem2.store FeedDb String [lanes_ws_feed.table.name]
  let srv2 ← Http.serve
    (Http.Site.serve (changesFeedRouter []) store2 feedHandler.run (opts := {}))
    { port := 0, cores := 1, tick_ms := 10 }
  let noAnnOk ← try
    let sock ← TCP.Socket.Client.mk
    sock.connect (.v4 ⟨.ofParts 127 0 0 1, srv2.port⟩)
    let reqWire := WebSocket.upgradeWire "127.0.0.1" ["changes", "alpha"] "dGhlIHNhbXBsZSBub25jZQ=="
      [("Origin", "http://ws.test")]
    sock.send reqWire
    let (buf, head, _) ← recvTexts sock (fun _ => true)
    let code? ← recvCloseCode sock buf
    try sock.shutdown catch _ => pure ()
    pure (head.startsWith "HTTP/1.1 101" && code? == some 1012)
  finally
    srv2.stop
    mem2.close

  -- 3. Shared `topics_max := 2` across mixed `.topic` and `.changes` endpoints
  let mixedRouter : Http.Router FeedDb String FeedCmd :=
    let sub : Http.SubRouter FeedDb String FeedCmd := {
      name := "mixedSub"
      auth := { origin := some "http://ws.test" }
      endpoints := [
        .ws "mixTopic" (.get (Http.Path.pre "mix-topic" Http.Path.slug)) .anon
          (onConnect := fun _ => return .accept () [])
          (onMessage := fun _ _ _ => return .reply () [])
          (watch := .topicTotal
            (subscribe := fun r _ => { topic := r.captures.text, initCursor := 0 })
            (poll := fun _ _ _ => return [])),
        .ws "mixChanges" (.get (Http.Path.pre "mix-changes" Http.Path.slug)) .anon
          (onConnect := fun _ => return .accept () [])
          (onMessage := fun _ _ _ => return .reply () [])
          (watch := .changesTotal
            (topic := fun r _ => r.captures.text)
            (onChanges := fun _ _ _ => return some []))
      ] }
    Http.Router.of [sub.mount]
  let mem3 ← Db.Memory.Database.new
  let .ok () ← mem3.declareSchema FeedDb.schema
    | mem3.close; return [("wsChanges live edge cases: schema3", false)]
  let store3 := mem3.store FeedDb String [lanes_ws_feed.table.name]
  let srv3 ← Http.serve
    (Http.Site.serve mixedRouter store3 feedHandler.run
      (opts := { announcements := some mem3.announcements, wsTopics := { topics_max := 2 } }))
    { port := 0, cores := 1, tick_ms := 10 }
  let sharedCapOk ← try
    let openSock (path : List String) : Async (TCP.Socket.Client × ByteArray × String) := do
      let s ← TCP.Socket.Client.mk
      s.connect (.v4 ⟨.ofParts 127 0 0 1, srv3.port⟩)
      s.send (WebSocket.upgradeWire "127.0.0.1" path "dGhlIHNhbXBsZSBub25jZQ=="
        [("Origin", "http://ws.test")])
      let (b, h, _) ← recvTexts s (fun _ => true)
      return (s, b, h)
    -- 1st topic (cursor): admitted (1/2)
    let (s1, b1, h1) ← openSock ["mix-topic", "t1"]
    -- 2nd topic (changes): admitted (2/2)
    let (s2, b2, h2) ← openSock ["mix-changes", "c1"]
    Async.sleep 50
    -- 3rd topic (changes): rejected 1013 (exceeds shared topics_max = 2)
    let (s3, b3, h3) ← openSock ["mix-changes", "c2"]
    let c3 ← recvCloseCode s3 b3
    -- 4th topic (cursor): rejected 1013 (exceeds shared topics_max = 2)
    let (s4, b4, h4) ← openSock ["mix-topic", "t2"]
    let c4 ← recvCloseCode s4 b4
    -- 5th socket joining existing changes topic "c1": admitted!
    let (s5, b5, h5) ← openSock ["mix-changes", "c1"]
    Async.sleep 50
    let c1 ← Async.race (recvCloseCode s1 b1) (do Async.sleep 100; return none)
    let c2 ← Async.race (recvCloseCode s2 b2) (do Async.sleep 100; return none)
    let c5 ← Async.race (recvCloseCode s5 b5) (do Async.sleep 100; return none)
    for s in [s1, s2, s3, s4, s5] do
      try s.shutdown catch _ => pure ()
    pure (h1.startsWith "HTTP/1.1 101" && h2.startsWith "HTTP/1.1 101"
      && h3.startsWith "HTTP/1.1 101" && h4.startsWith "HTTP/1.1 101" && h5.startsWith "HTTP/1.1 101"
      && c1.isNone && c2.isNone && c5.isNone
      && c3 == some 1013 && c4 == some 1013)
  finally
    srv3.stop
    mem3.close

  -- 4. Existing-topic join: subscriber B catches up privately without duplicating subscriber A
  let mem4 ← Db.Memory.Database.new
  let .ok () ← mem4.declareSchema FeedDb.schema
    | mem4.close; return [("wsChanges live edge cases: schema4", false)]
  let store4 := mem4.store FeedDb String [lanes_ws_feed.table.name]
  let baseBackend4 := store4.backend.mapCmd fun c => (Lanes.CmdKind.cmdKind c, feedHandler.run c)
  let holdNextConnect4 ← IO.mkRef false
  let heldConnect4 ← IO.mkRef (none : Option (BaseIO Unit))
  let releaseConnect4 ← IO.mkRef false
  let holdingBackend4 : Db.Backend FeedDb String FeedCmd := {
    State := baseBackend4.State
    openCore := baseBackend4.openCore
    driver := fun h =>
      let d := baseBackend4.driver h
      { d with
        tick := do
          d.tick
          if ← releaseConnect4.get then
            if let some resume ← heldConnect4.modifyGet fun r => (r, none) then
              resume
        query := fun id kind m q k => do
          if kind == "changesReplay" then
            if ← holdNextConnect4.modifyGet fun b => (b, false) then
              d.query id kind m q fun outcome => do
                heldConnect4.set (some (k outcome))
            else
              d.query id kind m q k
          else
            d.query id kind m q k } }
  let srv4 ← Http.serve
    (Http.Site.serveBackend replayRouter holdingBackend4
      (opts := { announcements := some mem4.announcements }))
    { port := 0, cores := 1, tick_ms := 10 }
  let noDupExistingOk ← try
    let reqWire := WebSocket.upgradeWire "127.0.0.1" ["replay"] "dGhlIHNhbXBsZSBub25jZQ=="
      [("Origin", "http://ws.test")]
    -- Connect subscriber A first (creates the topic)
    let sockA ← TCP.Socket.Client.mk
    sockA.connect (.v4 ⟨.ofParts 127 0 0 1, srv4.port⟩)
    sockA.send reqWire
    let (bufA0, headA, _) ← recvTexts sockA (fun _ => true)
    Async.sleep 40
    -- Now arm hold for subscriber B's onConnect
    holdNextConnect4.set true
    let sockB ← TCP.Socket.Client.mk
    sockB.connect (.v4 ⟨.ofParts 127 0 0 1, srv4.port⟩)
    sockB.send reqWire
    for _ in [0:50] do
      if (← heldConnect4.get).isSome then break
      Async.sleep 10
    -- Commit row 1 while B's onConnect is held: A receives it via shared pollChangeTopic
    let _ ← Lanes.block (store4.txn "row1" (← Moment.read) (postRow "while-B-connecting"))
    let (bufA1, _, textsA1) ← recvTexts sockA (·.length ≥ 1) bufA0
    -- Release B: B joins existing topic and catches up row 1 privately (MUST NOT duplicate A!)
    releaseConnect4.set true
    let (bufB1, headB, textsB1) ← recvTexts sockB (·.length ≥ 1)
    -- Commit row 2: both A and B receive row 2
    let _ ← Lanes.block (store4.txn "row2" (← Moment.read) (postRow "after-B-joined"))
    let (_, _, textsA2) ← recvTexts sockA (·.length ≥ 2) bufA1
    let (_, _, textsB2) ← recvTexts sockB (·.length ≥ 2) bufB1
    try sockA.shutdown catch _ => pure ()
    try sockB.shutdown catch _ => pure ()
    pure (headA.startsWith "HTTP/1.1 101" && headB.startsWith "HTTP/1.1 101"
      && textsA1 == ["live:1:while-B-connecting"]
      && textsB1 == ["live:1:while-B-connecting"]
      && textsA2 == ["live:1:while-B-connecting", "live:2:after-B-joined"]
      && textsB2 == ["live:1:while-B-connecting", "live:2:after-B-joined"])
  finally
    srv4.stop
    mem4.close

  return [
    ("websocket wsChanges live: commit announced between onConnect and wsAttached is replayed (0 missed)", replayOk),
    ("websocket wsChanges live: opts.announcements = none fails closed immediately with 1012", noAnnOk),
    ("websocket wsChanges live: shared topics_max enforces combined budget across .topic and .changes hubs", sharedCapOk),
    ("websocket wsChanges live: joining existing topic catches up privately without duplicating existing subscriber", noDupExistingOk) ]

def live : Std.Async.Async (List (String × Bool)) :=
  return (← echoLive) ++ (← configLive) ++ (← feedLive) ++ (← topicFanOutLive)
    ++ (← topicRaceLive) ++ (← pipelinedUpgradeLive) ++ (← changesEdgeCasesLive)
    ++ (← changesConcurrentFreshIdPgLive)

def tests : List (String × Bool) :=
  frameTests ++ sessionTests ++ crlfTests ++ endpointWsTests ++ wsFaultTests ++ feedWsTests ++
    wsTopicUnitTests ++ loopbackTopicTests ++ wsChangesUnitTests ++ loopbackChangesTests

end LanesTests.WebSocket
