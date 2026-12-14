/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Std.Async
public import Lanes.Services.Redis.Conn
public import Lanes.Services.Redis.Request
public import Lanes.Services.Redis.Tls
public import Lanes.Lib.Net.IO.Deadline
public import Lanes.Lib.Net.IO.Resolve
public import Lanes.Lib.Net.IO.Transport

/-!
The IO of a connection to Redis or Valkey: a `Net.Transport` (TCP socket, optionally upgraded to
TLS according to `Server.tls`, which defaults to TLS on remote hosts and plaintext on loopback),
a cancellable `Deadline.Slot`, and the connection (`Redis.Conn.step`) told what happened and
obeyed, deciding nothing here.
-/

public section

namespace Lanes.Redis

open Std Std.Async

structure Server where
  /-- A name, resolved at each connect, or an IP address. -/
  host : String
  port : UInt16 := 6379
  /-- TLS policy: defaults to plaintext on loopback and TLS with system CA on remote hosts. -/
  tls : TlsMode := .default

structure Client.Config where
  server : Server
  conn : Conn.Config := {}
  /-- Connecting and authenticating, and each command, each have this long. -/
  timeout_ms : Nat := 5000

structure Session where
  transport : Net.Transport
  cfg : Conn.Config
  conn : IO.Ref Conn
  opened : IO.Ref Bool
  replies : IO.Ref (List (Nat × Conn.Reply))
  /-- Pushes and refused subscriptions, for whoever holds the session; `exec` drops them. -/
  notices : IO.Ref (Array Conn.Action)
  next : IO.Ref Nat
  deadline : Deadline.Slot

namespace Session

/-- Close the underlying socket at most once. -/
private def closeSocket (s : Session) : BaseIO Unit :=
  s.transport.closeSocket

private def transmit (s : Session) (bytes : ByteArray) : Async Unit :=
  s.transport.send bytes

/-- Bytes from the server, decrypted once TLS is up and bounded by `buffer_max_bytes`; `none` at
clean EOF (requiring `close_notify` over TLS). -/
private def receive (s : Session) : Async (Option ByteArray) := do
  let used := (← s.conn.get).buffer.size
  let room := min (max 1 (s.cfg.buffer_max_bytes + 1 - used)) 65536
  s.transport.recv? room

mutual
/-- Do what the connection answered, in order. A send that fails is a broken socket. -/
partial def perform (s : Session) (actions : List Conn.Action) : Async Unit := do
  for a in actions do
    match a with
    | .send bytes =>
      if let some e := Conn.failedEvent (← observing (s.transmit bytes)) then
        s.tell e; return
    | .opened => s.opened.set true
    | .reply id r => s.replies.modify ((id, r) :: ·)
    | .pushed _ | .refusedSubscription _ => s.notices.modify (·.push a)
    | .close _ => s.closeSocket

/-- Tell the connection `e` and do what it answers. -/
partial def tell (s : Session) (e : Conn.Event) : Async Unit := do
  let actions ← s.conn.modifyGet fun c => let (c, actions) := c.step s.cfg e; (actions, c)
  s.perform actions
end

def closed (s : Session) : BaseIO Bool := return (← s.conn.get).phase == .closed

private def take (s : Session) (id : Nat) : BaseIO (Option Conn.Reply) :=
  s.replies.modifyGet fun rs => ((rs.lookup id), rs.filter (·.1 != id))

/-- Read and tell until `done` holds or the connection has closed. -/
partial def readUntil (s : Session) (done : BaseIO Bool) : Async Unit := do
  if ← done then return
  if ← s.closed then return
  s.tell (Conn.receivedEvent (← observing s.receive))
  s.readUntil done

/-- Send `command` and wait for its reply, at most `timeout_ms`; `unknown` past it, and the
connection closed without racing `Tls.Session` across tasks. -/
def exec (s : Session) (timeout_ms : Nat) (command : Command) : Async Conn.Reply := do
  if ← s.transport.closedSock.get then
    s.tell .broken
    return .unknown
  let id ← s.next.modifyGet fun n => (n, n + 1)
  s.notices.set #[]
  if !(← s.deadline.arm timeout_ms s.closeSocket) then
    s.closeSocket; s.tell .broken
  s.tell (.submit id command)
  try
    s.readUntil (return (← s.replies.get).any (·.1 == id))
  finally
    if ← s.deadline.finish then
      s.tell .broken
  return (← s.take id).getD .unknown

def subscribe (s : Session) (names : List ByteArray) (patterns : Bool) : Async Unit :=
  s.tell (.subscribe names patterns)

/-- The pushes and refused subscriptions since the last call. -/
def takeNotices (s : Session) : BaseIO (Array Conn.Action) := s.notices.modifyGet fun n => (n, #[])

/-- The session is over: every command in flight is answered `unknown`, and the socket closes. -/
def close (s : Session) : Async Unit := do
  s.deadline.cancel
  s.tell .stop
  s.transport.closeSocket

end Session

def resolve (host : String) (port : UInt16) : Async (Option Std.Net.SocketAddress) :=
  Net.resolve host port

def connectOn (cfg : Client.Config) (socket : TCP.Socket.Client) : Async (Option Session) := do
  let base ← Net.Transport.ofPlain socket
  let deadline ← Deadline.Slot.new
  if !(← deadline.arm cfg.timeout_ms base.closeSocket) then
    base.closeSocket; return none
  let attempt : Async (Option Session) := do
    -- The deadline closes the socket, which does not end a lookup.
    let some (some addr) ← Net.resolveWithin cfg.timeout_ms cfg.server.host cfg.server.port
      | return none
    socket.connect addr
    let transport ← match cfg.server.tls.trustFor cfg.server.host with
      | some trust => base.upgradeTrust trust cfg.server.host
      | none => pure base
    let (c, actions) := Conn.start cfg.conn
    let s : Session := {
      transport, cfg := cfg.conn, conn := ← IO.mkRef c,
      opened := ← IO.mkRef false, replies := ← IO.mkRef [], notices := ← IO.mkRef #[],
      next := ← IO.mkRef 0, deadline }
    s.perform actions
    s.readUntil s.opened.get
    if ← s.opened.get then return some s else return none
  let res ← observing attempt
  let late ← deadline.finish
  match res, late with
  | .ok (some s), false => return some s
  | .ok (some _), true | .ok none, _ | .error _, _ =>
    deadline.cancel
    base.closeSocket
    return none

/-- Connect, run TLS per `Server.tls`, and authenticate: a session open for commands, or `none`
by the deadline, when the connection closed, or when a socket could not be had. -/
def connect (cfg : Client.Config) : Async (Option Session) := do
  match ← observing TCP.Socket.Client.mk with
  | .error _ => return none
  | .ok socket => connectOn cfg socket

end Lanes.Redis
