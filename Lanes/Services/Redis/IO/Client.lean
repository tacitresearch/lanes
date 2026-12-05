/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Std.Async
public import Lanes.Services.Redis.Conn
public import Lanes.Services.Redis.Request
public import Lanes.Lib.Net.IO.Deadline
public import Lanes.Lib.Net.IO.Resolve
public import Lanes.Lib.Net.IO.Tls

/-!
The IO of a connection to Redis or Valkey: a TCP socket, TLS through `Tls.Session` over it when
the configuration names a trust, and the connection (`Redis.Conn.step`) told what happened and
obeyed, deciding nothing here (rule 3.9). `Session` is a connection used by one task at a time:
`Session.exec` sends a command and reads until its reply. Connecting and authenticating have one
deadline, and each command another, through `Async.within`; when one passes the socket is
closed, the connection is told `broken`, and the reply is `unknown`.
-/

public section

namespace Lanes.Redis

open Std Std.Async

structure Server where
  /-- A name, resolved at each connect, or an IP address. -/
  host : String
  port : UInt16 := 6379
  /-- TLS, with the server's certificate chained to this trust and for `host`; none when absent. -/
  tls : Option Tls.Trust := none

structure Client.Config where
  server : Server
  conn : Conn.Config := {}
  /-- Connecting and authenticating, and each command, each have this long (rule 3.4). -/
  timeout_ms : Nat := 5000

/-- Per-session deadline state: the proved `Deadline.Watch` plus the active watcher's generation
and cancellable timer so a shorter per-command `timeout_ms` cancels and re-arms immediately
without leaking watchers. -/
structure DeadlineSlot where
  watch : Deadline.Watch := .idle false
  gen : Nat := 0
  timer : Option (Nat × Std.Internal.UV.Timer) := none

structure Session where
  socket : TCP.Socket.Client
  cfg : Conn.Config
  conn : IO.Ref Conn
  tls : IO.Ref (Option Tls.Session)
  opened : IO.Ref Bool
  replies : IO.Ref (List (Nat × Conn.Reply))
  /-- Pushes and refused subscriptions, for whoever holds the session; `exec` drops them. -/
  notices : IO.Ref (Array Conn.Action)
  next : IO.Ref Nat
  closedSock : IO.Ref Bool
  deadline : IO.Ref DeadlineSlot

namespace Session

/-- Close the underlying socket at most once. -/
def closeSocket (s : Session) : BaseIO Unit := do
  let shouldClose ← s.closedSock.modifyGet fun c => (!c, true)
  if shouldClose then discard <| s.socket.close.toBaseIO

private def stopTimer (t : Std.Internal.UV.Timer) : BaseIO Unit :=
  discard t.stop.toBaseIO

private partial def runWatcher (slotRef : IO.Ref DeadlineSlot) (gen : Nat)
    (close : BaseIO Unit) : BaseIO Unit := do
  let now ← IO.monoMsNow
  let wake ← slotRef.modifyGet fun slot =>
    if slot.gen != gen then (Deadline.Wake.leave, slot)
    else
      let (w', action) := slot.watch.wake now
      let timer := match action with
        | .leave | .close => none
        | .sleep _ => slot.timer
      (action, { slot with watch := w', timer })
  match wake with
  | .leave => pure ()
  | .close => close
  | .sleep ms =>
    let wakeAt := now + ms
    let ms64 : UInt64 := if ms < UInt64.size then ms.toUInt64 else (UInt64.size - 1).toUInt64
    match ← (do
        let t ← Std.Internal.UV.Timer.mk ms64 false
        let p ← t.next
        return (t, p)).toBaseIO with
    | .error _ => close
    | .ok (t, p) =>
      let keep ← slotRef.modifyGet fun slot =>
        if slot.gen != gen then (0, slot)
        else
          let earlier : Bool := match slot.watch with
            | .busy due_ms _ => decide (due_ms < wakeAt)
            | .idle _ | .late => false
          if earlier then (1, { slot with timer := none })
          else (2, { slot with timer := some (wakeAt, t) })
      if keep == 0 then
        stopTimer t
      else if keep == 1 then
        stopTimer t
        runWatcher slotRef gen close
      else
        BaseIO.chainTask p.result? fun
          | some () => runWatcher slotRef gen close
          | none => pure ()

private def armDeadline (s : Session) (timeout_ms : Nat) : BaseIO Bool := do
  let now ← IO.monoMsNow
  let due := now + timeout_ms
  let (late, spawnGen, oldTimer) ← s.deadline.modifyGet fun slot =>
    match slot.watch with
    | .late => ((true, none, none), slot)
    | .idle watched | .busy _ watched =>
      if !watched then
        let g := slot.gen + 1
        let (w', _) := slot.watch.start now timeout_ms
        ((false, some g, slot.timer.map (·.2)), { watch := w', gen := g, timer := none })
      else
        match slot.timer with
        | some (wakeAt, oldT) =>
          if due < wakeAt then
            let g := slot.gen + 1
            let (w', _) := slot.watch.start now timeout_ms
            ((false, some g, some oldT), { watch := w', gen := g, timer := none })
          else
            let (w', _) := slot.watch.start now timeout_ms
            ((false, none, none), { slot with watch := w' })
        | none =>
          let (w', _) := slot.watch.start now timeout_ms
          ((false, none, none), { slot with watch := w' })
  if let some oldT := oldTimer then stopTimer oldT
  if let some g := spawnGen then runWatcher s.deadline g s.closeSocket
  return !late

private def finishDeadline (s : Session) : BaseIO Bool :=
  s.deadline.modifyGet fun slot =>
    let (w', late) := slot.watch.finish
    (late, { slot with watch := w' })

private def cancelDeadline (s : Session) : BaseIO Unit := do
  let oldTimer ← s.deadline.modifyGet fun slot =>
    (slot.timer.map (·.2), { watch := .idle false, gen := slot.gen + 1, timer := none })
  if let some oldT := oldTimer then stopTimer oldT

def flush (s : Session) (t : Tls.Session) : Async Unit := do
  let out ← t.take
  unless out.isEmpty do s.socket.send out

def transmit (s : Session) (bytes : ByteArray) : Async Unit := do
  match ← s.tls.get with
  | some t => t.write bytes; s.flush t
  | none => s.socket.send bytes

/-- Bytes from the server, decrypted once TLS is up and bounded by `buffer_max_bytes`; `none` at
the connection's end. -/
partial def receive (s : Session) : Async (Option ByteArray) := do
  let used := (← s.conn.get).buffer.size
  let room := min (max 1 (s.cfg.buffer_max_bytes + 1 - used)) 65536
  match ← s.tls.get with
  | none => s.socket.recv? room.toUInt64
  | some t =>
    let got ← t.read room.toUInt32
    unless got.isEmpty do return some got
    let some bytes ← s.socket.recv? 65536 | return none
    if bytes.isEmpty then return none
    t.feed bytes
    s.flush t
    s.receive

/-- The TLS handshake on the socket, for `host`. -/
def handshake (s : Session) (trust : Tls.Trust) (host : String) : Async Unit := do
  let t ← Tls.Session.start trust host
  repeat
    let done ← t.handshake
    s.flush t
    if done then break
    let some bytes ← s.socket.recv? 65536 | throw (.userError "the server closed the connection")
    if bytes.isEmpty then throw (.userError "the server closed the connection")
    t.feed bytes
  s.tls.set (some t)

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

def take (s : Session) (id : Nat) : BaseIO (Option Conn.Reply) :=
  s.replies.modifyGet fun rs => ((rs.lookup id), rs.filter (·.1 != id))

/-- Read and tell until `done` holds or the connection has closed. -/
partial def readUntil (s : Session) (done : BaseIO Bool) : Async Unit := do
  if (← done) || (← s.closed) then return
  s.tell (Conn.receivedEvent (← observing s.receive))
  s.readUntil done

/-- Send `command` and wait for its reply, at most `timeout_ms`; `unknown` past it, and the
connection closed without racing `Tls.Session` across tasks. -/
def exec (s : Session) (timeout_ms : Nat) (command : Command) : Async Conn.Reply := do
  if ← s.closedSock.get then
    s.tell .broken
    return .unknown
  let id ← s.next.modifyGet fun n => (n, n + 1)
  s.notices.set #[]
  if !(← s.armDeadline timeout_ms) then
    s.closeSocket; s.tell .broken
  s.tell (.submit id command)
  try
    s.readUntil (return (← s.replies.get).any (·.1 == id))
  finally
    if ← s.finishDeadline then
      s.tell .broken
  return (← s.take id).getD .unknown

def subscribe (s : Session) (names : List ByteArray) (patterns : Bool) : Async Unit :=
  s.tell (.subscribe names patterns)

/-- The pushes and refused subscriptions since the last call. -/
def takeNotices (s : Session) : BaseIO (Array Conn.Action) := s.notices.modifyGet fun n => (n, #[])

/-- The session is over: every command in flight is answered `unknown`, and the socket closes. -/
def close (s : Session) : Async Unit := do
  s.cancelDeadline
  s.tell .stop

end Session

def resolve (host : String) (port : UInt16) : Async (Option Std.Net.SocketAddress) :=
  Net.resolve host port

def connectOn (cfg : Client.Config) (socket : TCP.Socket.Client) : Async (Option Session) := do
  let s : Session := {
    socket, cfg := cfg.conn, conn := ← IO.mkRef {}, tls := ← IO.mkRef none,
    opened := ← IO.mkRef false, replies := ← IO.mkRef [], notices := ← IO.mkRef #[],
    next := ← IO.mkRef 0, closedSock := ← IO.mkRef false,
    deadline := ← IO.mkRef {} }
  if !(← s.armDeadline cfg.timeout_ms) then
    s.closeSocket; return none
  let attempt : Async Bool := do
    let some addr ← resolve cfg.server.host cfg.server.port | return false
    socket.connect addr
    if let some trust := cfg.server.tls then s.handshake trust cfg.server.host
    let (c, actions) := Conn.start cfg.conn
    s.conn.set c
    s.perform actions
    s.readUntil s.opened.get
    s.opened.get
  let res ← observing attempt
  let late ← s.finishDeadline
  match res, late with
  | .ok true, false => return some s
  | .ok true, true | .ok false, _ | .error _, _ =>
    s.cancelDeadline
    s.closeSocket
    return none

/-- Connect, run TLS if asked, and authenticate: a session open for commands, or `none` by the
deadline, when the connection closed, or when a socket could not be had. -/
def connect (cfg : Client.Config) : Async (Option Session) := do
  match ← observing TCP.Socket.Client.mk with
  | .error _ => return none
  | .ok socket => connectOn cfg socket

end Lanes.Redis
