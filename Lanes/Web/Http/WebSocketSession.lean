/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Web.Http.Gate
public import Lanes.Web.Http.Stream
public import Lanes.Web.Http.WebSocket

/-!
A socket's side of a server, as a pure machine a server's loop runs: it is told what happened
(`Session.Input`) and does what it answers (`Session.Action`).

A request that opens a socket has its head checked (`check`) when the session starts and answered
`101` (`accept`) with any extra headers. From then on:

- each message received is delivered to the handler (`Session.Action.deliver`); the handler answers
  with a typed `Session.Verdict` (`.ok` to accept and deliver the next queued message, `.retry` to
  re-deliver after `Config.poll_ms`, or `.close code reason` to close the socket);
- the server sends frames via typed pushes (`Session.Input.push`);
- when the socket ends, however it ends, the handler is told once (`Session.Incoming.closed`), and
  answers it with a `Session.Verdict`.

The session answers pings, pings a peer that has been quiet, closes one that stays quiet, waits a
while for the peer's close after its own, and closes a peer that does not take what is sent: the
bytes waiting to be written are bounded (`Session.Config.outbox_max`). What it writes are frames
a client reads (`WebSocket.Session.step_writes`, in
`Lanes/Web/Http/WebSocketSessionSound.lean`), and it has at most one delivery in flight at a time.
-/

@[expose] public section

namespace Lanes.WebSocket

open Http

/-- What the session delivers to the handler. -/
inductive Ask where
  | message (m : Message)
  | closed (code : Nat)
  deriving Repr

/-- The answer to the head that opens a socket, with the subprotocol chosen, if any. -/
def accept (protocol : Option String := none) : Response :=
  { status := 101, headers := (protocol.map fun p => [("sec-websocket-protocol", p)]).getD [] }

/-! ### A socket's side of the server -/

namespace Session

/-- What the server sends the socket. -/
inductive Push where
  | text (s : String)
  | binary (b : ByteArray)
  | close (code : Nat) (reason : String)
  deriving DecidableEq, Repr

/-- What the session delivers to the handler. -/
inductive Incoming where
  | text (s : String)
  | binary (b : ByteArray)
  | closed (code : Nat)
  deriving DecidableEq, Repr

/-- How the handler answers a delivered message or close notification. -/
inductive Verdict where
  /-- Delivery accepted; the next queued message may be delivered. -/
  | ok
  /-- Handler is temporarily busy; re-deliver after `Config.poll_ms` unless stopping. -/
  | retry
  /-- Close the socket with `code` (falling back to `1011` if invalid) and `reason`. -/
  | close (code : Nat := policyViolation) (reason : String := "")
  deriving DecidableEq, Repr

inductive Input where
  /-- The connection is the session's, with the bytes read after the head. -/
  | attached (rest : ByteArray)
  | received (bytes : ByteArray)
  /-- The peer sends no more. -/
  | ended
  /-- The socket failed, or the connection closed before it was handed over. -/
  | broken
  /-- Everything written has been sent. -/
  | sent
  | tick
  /-- The server is stopping. -/
  | stop
  /-- The handler's verdict on what `deliver` handed it as `index`. -/
  | answered (index : Nat) (verdict : Verdict)
  | push (payload : Push)
  deriving Repr

inductive Action where
  | write (bytes : ByteArray)
  /-- Deliver a message to the system; answered via `answered index`. -/
  | deliver (index : Nat) (msg : Incoming)
  /-- Close the socket, once what was written is sent. -/
  | close
  deriving Repr

/-- Every limit is explicit. -/
structure Config where
  /-- What is received: a frame's payload, and a message's. -/
  limits : Limits := {}
  /-- Bytes of a frame sent: a longer message is sent in fragments. At least 125, the most a
  control frame holds, and at most 2⁶². -/
  frame_max : Nat := 65536
  /-- Bytes of frames waiting to be written. While there are more, nothing is read; a message
  that would make more closes the socket, `1008`. -/
  outbox_max : Nat := 4194304
  /-- Bytes read at once. -/
  read_max : Nat := 65536
  /-- How long the peer may send nothing before it is pinged. -/
  ping_ms : Nat := 20000
  /-- How long the peer may send nothing, pongs included, before the socket is closed, `1011`. -/
  idle_ms : Nat := 60000
  /-- How long the peer's close is waited for, after this side's. -/
  close_ms : Nat := 5000
  /-- How long to wait before handing the system again what it was too busy to take. -/
  poll_ms : Nat := 1000

/-- The bytes of a frame sent. -/
def Config.cap (cfg : Config) : Nat := min (max 125 cfg.frame_max) (2 ^ 62)

end Session

structure Session where
  head : Request
  /-- The answer to the head, written first. -/
  hello : ByteArray
  conn : Conn
  attached : Bool := false
  /-- Frames to write, not yet handed to the socket. -/
  outbox : ByteArray := .empty
  /-- A write has been handed to the socket and has not been sent. -/
  writing : Bool := false
  /-- Messages received and not yet handed to the system, oldest first. -/
  inbox : List Message := []
  /-- The request with the system, by its number; or to be handed again at `again`. -/
  asked : Option (Nat × Ask) := none
  again : Option Nat := none
  /-- The number of the next request. -/
  index : Nat := 0
  /-- When bytes were last received. -/
  heard_ms : Nat
  pinged : Bool := false
  /-- When this side's close was sent. -/
  closing_ms : Option Nat := none
  /-- The socket is over, with this code: what is to be written is, and then it closes. -/
  ended : Option Nat := none
  /-- The socket is closed. -/
  shut : Bool := false
  /-- The system has been told the socket ended, or will not be. -/
  told : Bool := false
  stopping : Bool := false

namespace Session

variable (cfg : Config)

/-- Linear chunk builder appending encoded frames into `acc` from offset `pos` (eliminates O(N²/cap)
suffix copies). -/
def fragmentsGo (step : Nat) (hstep : 0 < step) (payload : ByteArray) (pos : Nat) (op : Opcode)
    (acc : ByteArray) : ByteArray :=
  if _h : payload.size - pos ≤ step then
    acc ++ encode { opcode := op, payload := payload.extract pos payload.size }
  else
    let next := pos + step
    let chunk := encode { fin := false, opcode := op, payload := payload.extract pos next }
    fragmentsGo step hstep payload next .continuation (acc ++ chunk)
termination_by payload.size - pos
decreasing_by omega

/-- `payload` as frames of at most `cap` bytes: one, or fragments of a message, built in O(N) time. -/
def fragments (cap : Nat) (op : Opcode) (payload : ByteArray) : ByteArray :=
  let step := max 1 cap
  if payload.size ≤ step then encode { opcode := op, payload }
  else fragmentsGo step (by omega) payload 0 op .empty

/-- The headers of the answer to the head that go out with the `101`: not those the handshake
writes, nor any the reader would not keep. -/
def extra (r : Response) : List (String × String) :=
  r.headers.filter fun (n, v) =>
    Response.kept (n, v) && !["upgrade", "connection", "sec-websocket-accept",
      "sec-websocket-protocol"].contains n.toLower

/-- The session once the system has answered the head `r`, a `101`. A head whose handshake does
not check, which the bridge refuses before the system sees it, is answered `400` and closed. -/
def start (now_ms : Nat) (head : Request) (r : Response) : Session :=
  let protocol := (r.header? "sec-websocket-protocol").filter fun p =>
    Response.kept ("sec-websocket-protocol", p)
  match check head with
  | .ok key =>
    let hello := { switching key protocol with
                   headers := (switching key protocol).headers ++ extra r }
    { head, hello := hello.headWire [], conn := { limits := cfg.limits }, heard_ms := now_ms }
  | .error e =>
    { head, hello := e.response.wire, conn := { limits := cfg.limits }, heard_ms := now_ms
      ended := some protocolError }

/-- Whether the socket may still send: not ended, and no close sent. -/
def live (s : Session) : Bool := s.ended.isNone && s.closing_ms.isNone

/-- This side closes: its close frame is to be written, and the peer's waited for. -/
def closeWith (now_ms : Nat) (code : Nat) (reason : String) (s : Session) : Session :=
  if s.live then
    let (conn, bytes) := s.conn.close code reason
    { s with conn, outbox := s.outbox ++ bytes, closing_ms := some now_ms }
  else s

/-- This side fails the socket: its close frame is written, and the socket closes then. -/
def failWith (code : Nat) (s : Session) : Session :=
  if s.ended.isSome then s
  else
    let bytes := if s.live then (s.conn.close code).2 else .empty
    { s with outbox := s.outbox ++ bytes, ended := some code }

def framed : Message → ByteArray
  | .text t => fragments cfg.cap .text t.toUTF8
  | .binary b => fragments cfg.cap .binary b

/-- A message the system sends, unless the peer is too slow to take what is waiting.
Evaluates `framed cfg m` once. -/
def sendMessage (m : Message) (s : Session) : Session :=
  if !s.live then s
  else
    let bytes := framed cfg m
    if s.outbox.size + bytes.size ≤ cfg.outbox_max then
      { s with outbox := s.outbox ++ bytes }
    else failWith policyViolation { s with outbox := .empty }

/-- What `Conn.receive` asks, kept. Messages accumulate in reverse and append once (`O(n)`), and
outgoing control frames are bounded by `cfg.outbox_max`. -/
def absorbGo (s : Session) (revMsgs : List Message) : List Event → Session
  | [] =>
    if revMsgs.isEmpty then s else { s with inbox := s.inbox ++ revMsgs.reverse }
  | .message m :: rest => absorbGo s (m :: revMsgs) rest
  | .send bytes :: rest =>
    if s.outbox.size + bytes.size ≤ cfg.outbox_max then
      absorbGo { s with outbox := s.outbox ++ bytes } revMsgs rest
    else
      failWith policyViolation { s with outbox := .empty }
  | .closed code :: rest => absorbGo { s with ended := s.ended <|> some code } revMsgs rest

private def absorb (s : Session) (events : List Event) : Session :=
  absorbGo cfg s [] events

@[no_expose] def receive (now_ms : Nat) (bytes : ByteArray) (s : Session) : Session :=
  if s.ended.isSome then s
  else
    let (conn, events) := s.conn.receive bytes
    absorb cfg { s with conn, heard_ms := now_ms, pinged := false } events

/-- The handler's verdict on delivery `index`: accepted, busy (retry later), or close. -/
def answered (now_ms index : Nat) (v : Verdict) (s : Session) : Session :=
  match s.asked with
  | some (k, ask) =>
    if k != index || s.again.isSome then s
    else match v with
    | .retry =>
      if !s.stopping then { s with again := some (now_ms + cfg.poll_ms) }
      else
        let s := { s with asked := none }
        match ask with
        | .closed _ => { s with told := true }
        | .message _ => closeWith now_ms internalError "" { s with inbox := [] }
    | .ok =>
      let s := { s with asked := none }
      match ask with
      | .closed _ => { s with told := true }
      | .message _ => s
    | .close code reason =>
      let s := { s with asked := none }
      match ask with
      | .closed _ => { s with told := true }
      | .message _ =>
        closeWith now_ms (if validCode code then code else internalError) reason { s with inbox := [] }
  | none => s

/-- What the system sends: a message, or a close whose code a server may send. -/
def push (now_ms : Nat) (p : Session.Push) (s : Session) : Session :=
  match p with
  | .text t => sendMessage cfg (.text t) s
  | .binary b => sendMessage cfg (.binary b) s
  | .close code reason =>
    if validCode code then closeWith now_ms code reason s
    else closeWith now_ms internalError "" s

/-- What time does: the peer's close not come, the peer too quiet, or due a ping. -/
def tick (now_ms : Nat) (s : Session) : Session :=
  if !s.attached || s.ended.isSome then s
  else if s.closing_ms.any (· + cfg.close_ms ≤ now_ms) then { s with ended := some 1006 }
  else if s.heard_ms + cfg.idle_ms ≤ now_ms then failWith internalError s
  else if s.live && !s.pinged && s.heard_ms + cfg.ping_ms ≤ now_ms
      && s.outbox.size + 2 ≤ cfg.outbox_max then
    { s with outbox := s.outbox ++ Conn.frameBytes .ping .empty, pinged := true }
  else s

def _root_.Lanes.WebSocket.Message.push : Message → Session.Push
  | .text s => .text s
  | .binary b => .binary b

def askToIncoming : Ask → Session.Incoming
  | .message (.text s) => .text s
  | .message (.binary b) => .binary b
  | .closed code => .closed code

/-- Deliver the system the next thing, if none is with it: a message received, or, once the
socket has ended and every message is delivered, that it has ended. -/
def offer (now_ms : Nat) (s : Session) : Session × List Session.Action :=
  match s.asked with
  | some (k, ask) =>
    if s.again.any (· ≤ now_ms) then ({ s with again := none }, [.deliver k (askToIncoming ask)])
    else (s, [])
  | none =>
    match s.inbox, s.ended with
    | m :: rest, _ =>
      ({ s with inbox := rest, asked := some (s.index, .message m), index := s.index + 1 },
        [.deliver s.index (askToIncoming (.message m))])
    | [], some code =>
      if s.told then (s, [])
      else ({ s with asked := some (s.index, .closed code), index := s.index + 1 },
        [.deliver s.index (askToIncoming (.closed code))])
    | [], none => (s, [])

/-- Write what is waiting, if no write is; once the socket has ended, write it all and close. -/
def flush (s : Session) : Session × List Session.Action :=
  if s.shut then (s, [])
  else if s.ended.isSome then
    ({ s with shut := true, outbox := .empty },
      if s.attached then (if s.outbox.isEmpty then [] else [.write s.outbox]) ++ [.close] else [])
  else if s.attached && !s.writing && !s.outbox.isEmpty then
    ({ s with outbox := .empty, writing := true }, [.write s.outbox])
  else (s, [])

def advance (now_ms : Nat) (s : Session) : Session × List Session.Action :=
  let (s, asks) := offer now_ms s
  let (s, writes) := flush s
  (s, asks ++ writes)

/-- What the session does about one thing that happened at `now_ms`. -/
def step (now_ms : Nat) (s : Session) : Session.Input → Session × List Session.Action
  | .attached rest =>
    if s.attached || s.shut then (s, [])
    else
      let (s', actions) :=
        advance now_ms (receive cfg now_ms rest { s with attached := true, heard_ms := now_ms, writing := true })
      (s', .write s.hello :: actions)
  | .received bytes => advance now_ms (receive cfg now_ms bytes s)
  | .ended | .broken => advance now_ms { s with ended := s.ended <|> some 1006 }
  | .sent => advance now_ms { s with writing := false }
  | .tick => advance now_ms (tick cfg now_ms s)
  | .stop => advance now_ms (closeWith now_ms goingAway "" { s with stopping := true })
  | .answered index r => advance now_ms (answered cfg now_ms index r s)
  | .push p => advance now_ms (push cfg now_ms p s)

private def wantsInput (s : Session) : Bool :=
  s.attached && s.ended.isNone && s.inbox.isEmpty && s.outbox.size ≤ cfg.outbox_max

def earlier : Option Nat → Option Nat → Option Nat
  | some a, some b => some (min a b)
  | a, b => a <|> b

private def wakeAt (s : Session) : Option Nat :=
  let timers :=
    if !s.attached || s.ended.isSome then none
    else
      earlier (s.closing_ms.map (· + cfg.close_ms))
        (earlier (some (s.heard_ms + cfg.idle_ms))
          (if s.live && !s.pinged then some (s.heard_ms + cfg.ping_ms) else none))
  earlier s.again timers

def closed (s : Session) : Bool := s.shut && s.told

end Session

end Lanes.WebSocket
