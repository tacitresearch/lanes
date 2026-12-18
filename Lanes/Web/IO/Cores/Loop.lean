/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Lib.Net.IO.Channel
public import Lanes.Lib.TimerQueue
public import Lanes.Runtime.IO.Socket
public import Lanes.Web.Http.Streaming
public import Lanes.Web.Http.Waiting
public import Lanes.Web.IO.Cores.Types

/-!
Per-core non-blocking HTTP/TLS/SSE event loop:
- Generational connection handles (`ConnHandle`) plus per-batch closed-FD guards prevent FD-reuse
  stale events from hitting freshly accepted sockets.
- Single unified admission gate (`Gate.Pending`) with O(log n) `TimerQueue` deadlines for both
  gate timeouts (`504` + `Behind.cancel`, #323) and offloaded IO timeouts.
- SSE and streaming heads flow through `Ops.observe` (real access logs & metrics),
  and `/metrics` rendering is offloaded off the core epoll loop.
- Push-on-notify SSE delivery (#647) drains `core.streamWakes` immediately on wake-pipe readiness
  and tells `Served.closed` immediately on `Conn.step .ended` / disconnect.
- `Core.halt` stops/closes SSE streams BEFORE `Served.stop`.
-/

public section

namespace Lanes.Http.Cores

open Lanes.Db Lanes.Runtime

/-- A request of a connection: its generational handle, request sequence number, and answer kind. -/
structure Who where
  handle : ConnHandle
  seq : Nat
  kind : Streaming.Kind

structure Line where
  conn : Conn
  /-- Monotonic connection generation (`≥ 1`), paired with socket FD in `ConnHandle`. -/
  use : Nat
  tls : Option Tls.Session := none
  /-- The session's end was written. -/
  farewell : Bool := false
  /-- What the socket has not taken, from `sent` on, and when it began to wait. -/
  out : ByteArray := .empty
  sent : Nat := 0
  waiting_ms : Option Nat := none
  /-- The socket may have bytes: no read has yet found it empty. -/
  readable : Bool := true
  /-- The loop said the peer sends no more: the socket is read until a read finds the end. -/
  hungUp : Bool := false
  /-- A read found the end. -/
  ended : Bool := false
  /-- The connection is over: it closes once what it wrote is sent. -/
  closing : Bool := false
  /-- Nothing more is written, and what the client still sends is dropped until this time, so
  that it reads its last response and no reset. -/
  lingerUntil_ms : Option Nat := none
  heads : Streaming.Heads := []
  /-- The head id of the active streamed response (SSE/chunked), if any, for push wakes & cleanup. -/
  streamId : Option ReqId := none
  /-- Accepted TCP peer IP address, populated onto every incoming `Request.peerAddr`. -/
  peer : Option Ip.Addr := none

structure WsLine where
  id : ReqId
  cfg : WebSocket.Session.Config := {}
  session : WebSocket.Session
  use : Nat
  tls : Option Tls.Session := none
  farewell : Bool := false
  out : ByteArray := .empty
  sent : Nat := 0
  waiting_ms : Option Nat := none
  readable : Bool := true
  hungUp : Bool := false
  ended : Bool := false
  closing : Bool := false

inductive Slot where
  | free
  | http (line : Line)
  | ws (line : WsLine)
  | store

instance : Inhabited Slot := ⟨.free⟩

/-- Each active generation has at most one deadline. Updating or closing a connection
removes the old key, even if the OS immediately reuses the descriptor. -/
structure SocketTimers where
  active : Std.TreeMap UInt32 (Nat × Option Nat) := {}
  ordered : Std.TreeSet (Nat × UInt32) (fun a b => (compare a.1 b.1).then (compare a.2 b.2)) := {}

def SocketTimers.update (t : SocketTimers) (fd : UInt32) (entry : Option (Nat × Option Nat)) :
    SocketTimers := Id.run do
  let old := t.active[fd]?
  if old == entry then return t
  let mut ordered := t.ordered
  if let some (_, some atMs) := old then ordered := ordered.erase (atMs, fd)
  if let some (_, some atMs) := entry then ordered := ordered.insert (atMs, fd)
  return { ordered, active := match entry with
    | none => t.active.erase fd
    | some value => t.active.insert fd value }

def SocketTimers.due (t : SocketTimers) (now : Nat) : List (UInt32 × Nat) := Id.run do
  let mut ready := []
  for (atMs, fd) in t.ordered do
    if now < atMs then break
    if let some (gen, _) := t.active[fd]? then ready := (fd, gen) :: ready
  return ready.reverse

inductive Work where
  | arrive (who : Who) (request : Request) (answer : Response → BaseIO Unit)
  | answer (who : Who) (reply : who.kind.Answer)
  | gate (answer : ReqId × Response)
  | wsPush (id : ReqId) (payload : WebSocket.Session.Push)
  | wsAnswer (id : ReqId) (index : Nat) (verdict : WebSocket.Session.Verdict)

/-- What one core has. Each reference but `shared`'s is made on the core's thread and never
leaves it. -/
structure Core where
  index : Nat
  config : ServerConfig
  conn : Conn.Config
  gate : GateConfig
  /-- Applied once to every request admitted by the gate. -/
  prepare : Request → Request
  loop : UInt32
  /-- The reading end of the pipe the acceptor gives this core its connections through. -/
  feed : UInt32
  /-- Optional per-core `SO_REUSEPORT` listening socket when `config.reusePort` is active. -/
  listener : Option UInt32 := none
  shared : Shared
  dealt : IO.Ref Nat
  left : IO.Ref Nat
  ops : Ops
  served : Served
  /-- By socket. -/
  slots : IO.Ref (Array (IO.Ref Slot))
  timers : IO.Ref SocketTimers
  /-- Active SSE/stream head ids mapped to their generational connection handles. -/
  streams : IO.Ref (Std.HashMap ReqId ConnHandle)
  /-- Active upgraded WebSocket ids mapped to their generational connection handles. -/
  wsConns : IO.Ref (Std.HashMap ReqId ConnHandle)
  /-- Per-upgrade `WebSocket.Session.Config` staged before `answer (id, 101)`. -/
  wsConfigs : IO.Ref (Std.HashMap ReqId WebSocket.Session.Config)
  /-- The ids requests handed on whole entered the gate with, until they are answered: an answer
  that opens a stream is pulled under its id. -/
  entered : IO.Ref (Std.HashMap (ConnHandle × Nat) ReqId)
  /-- Sockets closed during the current `Loop.wait` batch to block stale FD-reuse events. -/
  closedBatch : IO.Ref (Std.HashSet UInt32)
  waiting : IO.Ref (Waiting (Response → BaseIO Unit))
  pending : IO.Ref Gate.Pending
  /-- O(log n) min-heap of gate request deadlines, paired with `deadlineAt` for O(1) disarm: an
  entry is armed while `deadlineAt` maps its id to its due time, and is pruned on push once
  disarmed ones outnumber armed ones. -/
  deadlines : IO.Ref (TimerQueue ReqId)
  deadlineAt : IO.Ref (Std.HashMap ReqId Nat)
  held : IO.Ref Nat
  /-- The acceptor gives no more: it closed its end of `feed`, and every socket was read. -/
  feedEnded : IO.Ref Bool
  uses : IO.Ref Nat
  work : IO.Ref (Array Work)
  /-- Generational handles left readable by a turn that had read enough of them. -/
  again : IO.Ref (Array ConnHandle)
  now_ms : IO.Ref Nat
  wall_ms : IO.Ref Nat
  date : IO.Ref (Nat × Option String)
  stopped : IO.Ref Bool
  /-- Offloaded calls awaiting completion on this core. -/
  calls : IO.Ref (Offload.Pool OffloadWaiter)
  /-- O(log n) min-heap of offload call deadlines: an entry is live while its call is in `calls`,
  and is pruned on push once finished ones outnumber live ones. -/
  callDeadlines : IO.Ref (TimerQueue Nat)
  /-- The calls whose work ended, by number: written by the offload threads. -/
  landed : IO.Ref (Array Nat)
  /-- The ends of the pipe an offload thread or push-SSE notifier wakes the loop through. -/
  wake : UInt32
  waker : UInt32
  holders : IO.Ref Nat
  net : Loop.Ops := .real

export Lanes.Runtime.Socket (push flush)

private def take (slots : IO.Ref (Array (IO.Ref Slot))) (socket : UInt32) : BaseIO Slot := do
  match (← slots.get)[socket.toNat]? with
  | some cell => cell.swap .free
  | none => return .free

def put (slots : IO.Ref (Array (IO.Ref Slot))) (socket : UInt32) (slot : Slot) : BaseIO Unit := do
  while (← slots.get).size ≤ socket.toNat do
    let cell ← IO.mkRef Slot.free
    slots.modify (·.push cell)
  if let some cell := (← slots.get)[socket.toNat]? then cell.set slot

/-- The peer's address, from the bytes the socket gave. -/
private def peerOf (bytes : ByteArray) : Option Ip.Addr :=
  let n := bytes.foldl (fun n b => n * 256 + b.toNat) 0
  if bytes.size == 4 then some (.v4 (.ofNat _ n))
  else if bytes.size == 16 then some (.v6 (.ofNat _ n))
  else none

namespace Core


def todo (core : Core) (work : Work) : BaseIO Unit :=
  core.work.modify (·.push work)

def publish (core : Core) : BaseIO Unit := do
  if h : core.index < core.shared.inflight.size then
    let waiters := (← core.waiting.get).waiters.size
    let streams := (← core.streams.get).size
    core.shared.inflight[core.index].set (waiters + streams)

/-- Push request `id`'s deadline `due` onto `q`, which also holds deadlines since disarmed: those
`armed` no longer maps to their due time. Once they outnumber the armed ones, `prune` drops them,
so `q` holds at most `2 * armed.size + TimerQueue.pruneSlack` entries (`TimerQueue.size_prune_le`)
and keeps every armed one (`TimerQueue.perm_prune_filter`). -/
def pushArmed (armed : Std.HashMap ReqId Nat) (q : TimerQueue ReqId) (due : Nat) (id : ReqId) :
    TimerQueue ReqId :=
  (q.push due id).prune armed.size fun e => armed[e.value]? == some e.due

/-- Do what the single gate decided. -/
def perform (core : Core) (acts : List (Gate.Act (ReqId × Request))) : BaseIO Unit := do
  for act in acts do
    match act with
    | .respond id response =>
      if let some waiter ← core.waiting.modifyGet (·.answer id) then waiter response
    | .forward (id, request) => core.served.enter id (core.prepare request)
    | .arm id =>
      let due := (← core.now_ms.get) + core.gate.requestTimeout_ms
      core.deadlineAt.modify (·.insert id due)
      -- A disarmed deadline stays in the heap until due; `prune` drops those once they outnumber
      -- the armed ones, so the heap holds within a constant of what is in flight.
      let armed ← core.deadlineAt.get
      core.deadlines.modify (pushArmed armed · due id)
    | .disarm id =>
      core.deadlineAt.modify (·.erase id)
  core.publish

/-- Hand `request` to the gate, with what waits for its answer, which is given the id it entered
with: that id. -/
def enterPrepared (core : Core) (request : Request) (answer : ReqId → Response → BaseIO Unit) :
    BaseIO ReqId := do
  let id ← core.waiting.modifyGet fun w => w.wait (answer w.next)
  let acts ← core.pending.modifyGet fun pending =>
    let (pending, acts) :=
      Gate.Pending.admit core.gate pending id (.ok (id, request))
    (acts, pending)
  core.perform acts
  return id

/-! ## Streamed response tracking & immediate disconnect cleanup -/

/-- Release stream tracking for `headId` and tell `Served.closed` immediately. -/
private def closeStream (core : Core) (headId : ReqId) : BaseIO Unit := do
  let removed ← core.streams.modifyGet fun m =>
    if m.contains headId then (true, m.erase headId) else (false, m)
  if removed then
    core.publish
    core.served.closed headId

/-- Synchronize stream tracking with `line.conn`: registers active streams for push wakes and
immediately cleans up when a stream ends or disconnects. -/
private def syncStream (core : Core) (socket : UInt32) (line : Line) : BaseIO Line := do
  if line.conn.isStreaming && !line.closing then
    match Streaming.frontStream (line.heads.lookup line.conn.written) line.streamId with
    | some (hid, ended) =>
      let handle : ConnHandle := ⟨socket, line.use⟩
      if line.streamId != some hid then
        if let some ended := ended then core.closeStream ended
        core.streams.modify (·.insert hid handle)
        core.publish
      return { line with streamId := some hid }
    | none => return line
  else
    if let some hid := line.streamId then
      core.closeStream hid
      return { line with streamId := none }
    return line

/-- Tell `Served.closed` of each stream of the connection not yet written: the connection writes
no more. -/
private def releaseHeads (core : Core) (line : Line) : BaseIO Unit := do
  for (seq, id) in line.heads do
    if line.conn.written ≤ seq && line.streamId != some id then core.served.closed id

private def broke (core : Core) (line : Line) : BaseIO Line := do
  core.releaseHeads line
  if let some hid := line.streamId then core.closeStream hid
  let ⟨conn, use, tls, _, _, _, _, _, hungUp, _, _, _, _, _, peer⟩ := line
  let (conn, _) := Conn.step core.conn (← core.now_ms.get) conn .broken
  return { conn, use, tls, farewell := true, readable := false, hungUp, ended := true,
           closing := true, streamId := none, peer }

def probe (core : Core) : BaseIO Ops.Probe :=
  core.shared.probe

def offload {β : Type} (core : Core) (work : IO β) (tell : Offload.Outcome β → BaseIO Unit) :
    BaseIO Unit :=
  offloadWith core.shared.phase core.shared.offloaded core.shared.jobs core.config.offload_max
    core.gate.requestTimeout_ms core.stopped core.now_ms core.calls core.callDeadlines core.landed
    core.wake core.waker core.holders work tell core.net

/-- Offload `/metrics` rendering off the core event loop when `offload_max > 0`. -/
private def offloadMetrics (core : Core) :
    Option (IO Response → (Response → BaseIO Unit) → BaseIO Unit) :=
  if core.config.offload_max == 0 then none
  else some fun work answer =>
    core.offload work fun told =>
      match told with
      | .done resp => answer resp
      | .failed => answer (.text "metrics unavailable\n" 500)
      | .expired => answer timedOut
      | .stopped | .refused => answer busy

/-- A request enters once the core's turn is done. -/
def submit (core : Core) (who : Who) (request : Request) (answer : Response → BaseIO Unit) :
    BaseIO Unit :=
  core.todo (.arrive who request answer)

/-- How the request `who` of a connection from `peer` enters: past the operators' front. -/
def front (core : Core) (who : Who) (peer : Option Ip.Addr) :
    Request → (Response → BaseIO Unit) → BaseIO Unit :=
  core.ops.frontOffloaded core.probe peer (core.submit who) core.offloadMetrics

/-- Tell the connection `event` and perform each resulting action. Every request enters past the
operators' front; pulls go to `Served.pull`, never through the gate. -/
private def step (core : Core) (socket : UInt32) (line : Line) (event : Conn.Event) : BaseIO Line := do
  let ⟨conn, use, tls, farewell, out, sent, waiting_ms, readable, hungUp, ended, closing,
       lingerUntil_ms, heads, streamId, peer⟩ := line
  let (_, date) ← core.date.get
  let before := conn.refused
  let now ← core.now_ms.get
  let (conn, actions) := Conn.step core.conn now { conn with date } event
  if before.isNone then
    if let some status := conn.refused then core.ops.refusal status
  let mut bytes := ByteArray.empty
  let mut closing := closing
  let handle : ConnHandle := ⟨socket, use⟩
  for action in actions do
    match Streaming.ask heads action with
    | .front seq request =>
      let who : Who := { handle, seq, kind := .whole }
      core.front who peer { request with arrived_ms := ← core.wall_ms.get, peerAddr := peer }
        fun response => core.todo (.answer who response)
    | .pull seq index headId head after =>
      let head := { head with arrived_ms := ← core.wall_ms.get, peerAddr := peer }
      let part ← core.served.pull headId head index after
      core.todo (.answer { handle, seq, kind := .pull index } part)
    | .write b => bytes := if bytes.isEmpty then b else bytes ++ b
    | .close => closing := true
  let line : Line ← if bytes.isEmpty then
      pure { conn, use, tls, farewell, out, sent, waiting_ms, readable, hungUp, ended,
             closing, lingerUntil_ms, heads, streamId, peer }
    else match ← Channel.encrypt tls bytes with
      | none => core.broke { conn, use, tls, farewell, hungUp, ended, streamId, peer }
      | some sealed =>
        match ← Socket.push socket out sent sealed core.net.write with
        | some (out, sent) =>
          let waiting_ms := if out.size ≤ sent then none else waiting_ms <|> some now
          pure { conn, use, tls, farewell, out, sent, waiting_ms, readable, hungUp, ended,
                 closing, lingerUntil_ms, heads, streamId, peer }
        | none => core.broke { conn, use, tls, farewell, hungUp, ended, streamId, peer }
  core.syncStream socket line

/-- `step`, then `sent` while `Streaming.sentDue` says. -/
private def react (core : Core) (socket : UInt32) (line : Line) (event : Conn.Event) : BaseIO Line := do
  let mut line ← core.step socket line event
  for _ in [0:Streaming.sentRounds] do
    if Streaming.sentDue line.conn.unsent line.out.size line.sent then
      line ← core.step socket line .sent
  return line

/-- Write what the session has to send of its own: its handshake, an alert, its end. -/
private def emit (core : Core) (socket : UInt32) (line : Line) (bytes : ByteArray) : BaseIO Line := do
  if bytes.isEmpty then return line
  let out := line.out
  let line := { line with out := .empty }
  match ← Socket.push socket out line.sent bytes core.net.write with
  | some (out, sent) =>
    let now ← core.now_ms.get
    let waiting_ms := if out.size ≤ sent then none else line.waiting_ms <|> some now
    return { line with out, sent, waiting_ms }
  | none => core.broke line

/-- Read while the connection wants bytes, the socket has some and takes what is written. -/
private def pump (core : Core) (socket : UInt32) (line : Line) : BaseIO Line := do
  let mut line := line
  let mut rounds := 0
  repeat
    let wants := line.conn.wantsInput core.conn
    let room := line.conn.room core.conn
    unless line.readable && (line.lingerUntil_ms.isSome
        || (!line.closing && line.out.size ≤ line.sent && wants)) do break
    if rounds == 16 then
      core.again.modify (·.push ⟨socket, line.use⟩)
      break
    rounds := rounds + 1
    let want := if line.lingerUntil_ms.isSome then 65536 else min room 65536
    let lingers := line.lingerUntil_ms.isSome
    let got ← Channel.read socket (if lingers then none else line.tls) want.toUSize core.net.read
    unless lingers do line ← core.emit socket line (← Channel.pending line.tls)
    match got with
    | .bytes b =>
      if Channel.drained (line.tls.isSome && !lingers) line.hungUp want b.size then
        line := { line with readable := false }
      unless lingers || b.isEmpty do
        line ← core.react socket line (.received b)
    | .again => line := { line with readable := false }
    | .ended =>
      line := { line with readable := false, ended := true }
      unless line.lingerUntil_ms.isSome do
        line ← core.react socket line .ended
    | .broken =>
      line := { line with readable := false, ended := true }
      unless line.lingerUntil_ms.isSome do
        line ← core.react socket line .broken
  return line

def leave (core : Core) (socket : UInt32) (streamId : Option ReqId := none) : BaseIO Unit := do
  core.timers.modify (·.update socket none)
  core.closedBatch.modify (·.insert socket)
  if let some hid := streamId then core.closeStream hid
  core.net.close socket
  core.held.modify (· - 1)
  core.left.modify (· + 1)
  if core.listener.isSome then
    core.shared.reuseConns.modify Conn.Count.leave

/-- What `Channel.settle` decides for the connection. -/
private def settling (line : Line) : Channel.Settle :=
  Channel.settle line.closing (line.sent < line.out.size) line.ended line.tls.isSome line.farewell
    line.lingerUntil_ms.isSome

private def keepHttp (core : Core) (socket : UInt32) (line : Line) : BaseIO Unit := do
  let wake := line.lingerUntil_ms <|> Conn.earlier (line.conn.deadline core.conn) (line.conn.wakeAt core.conn)
  let due := Conn.earlier wake (line.waiting_ms.map (· + core.config.write_ms))
  core.timers.modify (·.update socket (some (line.use, due)))
  put core.slots socket (.http line)

/-- Keep the connection, or end it once what it wrote is sent. -/
def settle (core : Core) (socket : UInt32) (line : Line) : BaseIO Unit := do
  let line : Line ← match settling line with
    | .farewell => core.emit socket { line with farewell := true } (← Channel.farewell line.tls)
    | .keep | .leave | .linger | .wait => pure line
  match settling line with
  | .keep | .wait | .farewell => core.keepHttp socket line
  | .leave =>
    core.releaseHeads line
    core.leave socket line.streamId
  | .linger =>
    core.releaseHeads line
    if let some hid := line.streamId then core.closeStream hid
    let line := { line with streamId := none }
    core.net.shutdown socket
    let until_ms := (← core.now_ms.get) + core.config.linger_ms
    let line ← core.pump socket { line with lingerUntil_ms := some until_ms }
    if line.ended then core.leave socket line.streamId else core.keepHttp socket line

private def httpReady (core : Core) (socket : UInt32) (line : Line) (flags : UInt64) : BaseIO Unit := do
  let mut line := line
  if flags &&& 2 != 0 && line.sent < line.out.size then
    let out := line.out
    line := { line with out := .empty }
    match ← Socket.flush socket out line.sent core.net.write with
    | some (out, sent) =>
      line := { line with out, sent, waiting_ms := if out.size ≤ sent then none else line.waiting_ms }
    | none => line ← core.broke line
  if Streaming.sentDue line.conn.unsent line.out.size line.sent then
    line ← core.react socket line .sent
  if flags &&& 1 != 0 then line := { line with readable := true }
  if flags &&& 4 != 0 then line := { line with hungUp := true }
  core.settle socket (← core.pump socket line)

private def wsBroke (core : Core) (line : WsLine) : BaseIO WsLine := do
  let now ← core.now_ms.get
  let (session, actions) := WebSocket.Session.step line.cfg now line.session .broken
  for a in actions do
    if let .deliver index msg := a then core.served.wsDeliver line.id index msg
  return { line with session, out := .empty, sent := 0, waiting_ms := none, readable := false,
                     farewell := true, ended := true, closing := true }

private def wsStep (core : Core) (socket : UInt32) (line : WsLine) (input : WebSocket.Session.Input) :
    BaseIO WsLine := do
  let now ← core.now_ms.get
  let { id, cfg, session, use, tls, farewell, out, sent, waiting_ms, readable, hungUp, ended, closing } := line
  let (session, actions) := WebSocket.Session.step cfg now session input
  let mut bytes := ByteArray.empty
  let mut closing := closing
  for action in actions do
    match action with
    | .write b => bytes := if bytes.isEmpty then b else bytes ++ b
    | .deliver index msg => core.served.wsDeliver id index msg
    | .close => closing := true
  if bytes.isEmpty then
    return { id, cfg, session, use, tls, farewell, out, sent, waiting_ms, readable, hungUp, ended, closing }
  else match ← Channel.encrypt tls bytes with
    | none => core.wsBroke { id, cfg, session, use, tls, farewell, hungUp, ended }
    | some sealed =>
      match ← Socket.push socket out sent sealed core.net.write with
      | some (out, sent) =>
        let waiting_ms := if out.size ≤ sent then none else waiting_ms <|> some now
        return { id, cfg, session, use, tls, farewell, out, sent, waiting_ms, readable, hungUp, ended, closing }
      | none => core.wsBroke { id, cfg, session, use, tls, farewell, hungUp, ended }

private def wsReact (core : Core) (socket : UInt32) (line : WsLine) (input : WebSocket.Session.Input) :
    BaseIO WsLine := do
  let mut line ← core.wsStep socket line input
  for _ in [0:Streaming.sentRounds] do
    if line.session.writing && line.out.size ≤ line.sent then
      line ← core.wsStep socket line .sent
  return line

private def wsEmit (core : Core) (socket : UInt32) (line : WsLine) (bytes : ByteArray) :
    BaseIO WsLine := do
  if bytes.isEmpty then return line
  let out := line.out
  let line := { line with out := .empty }
  match ← Socket.push socket out line.sent bytes core.net.write with
  | some (out, sent) =>
    let now ← core.now_ms.get
    let waiting_ms := if out.size ≤ sent then none else line.waiting_ms <|> some now
    return { line with out, sent, waiting_ms }
  | none => core.wsBroke line

private def wsPump (core : Core) (socket : UInt32) (line : WsLine) : BaseIO WsLine := do
  let mut line := line
  let mut rounds := 0
  repeat
    let wants := line.session.wantsInput line.cfg
    unless line.readable && !line.closing && line.out.size ≤ line.sent && wants do break
    if rounds == 16 then
      core.again.modify (·.push ⟨socket, line.use⟩)
      break
    rounds := rounds + 1
    let want := min line.cfg.read_max 65536
    let got ← Channel.read socket line.tls want.toUSize core.net.read
    line ← core.wsEmit socket line (← Channel.pending line.tls)
    match got with
    | .bytes b =>
      if Channel.drained line.tls.isSome line.hungUp want b.size then
        line := { line with readable := false }
      unless b.isEmpty do
        line ← core.wsReact socket line (.received b)
    | .again => line := { line with readable := false }
    | .ended =>
      line := { line with readable := false, ended := true }
      line ← core.wsReact socket line .ended
    | .broken =>
      line := { line with readable := false, ended := true }
      line ← core.wsReact socket line .broken
  return line

private def wsSettle (core : Core) (socket : UInt32) (line : WsLine) : BaseIO Unit := do
  let line : WsLine ←
    if line.closing && line.out.size ≤ line.sent && line.tls.isSome && !line.farewell then
      core.wsEmit socket { line with farewell := true } (← Channel.farewell line.tls)
    else pure line
  if line.closing && line.out.size ≤ line.sent then
    core.wsConns.modify (·.erase line.id)
    core.served.wsClosed line.id
    core.leave socket
  else
    let due := Conn.earlier (line.session.wakeAt line.cfg) (line.waiting_ms.map (· + core.config.write_ms))
    core.timers.modify (·.update socket (some (line.use, due)))
    put core.slots socket (.ws line)

private def wsReady (core : Core) (socket : UInt32) (line : WsLine) (flags : UInt64) : BaseIO Unit := do
  let mut line := line
  if flags &&& 2 != 0 && line.sent < line.out.size then
    let out := line.out
    line := { line with out := .empty }
    match ← Socket.flush socket out line.sent core.net.write with
    | some (out, sent) =>
      line := { line with out, sent, waiting_ms := if out.size ≤ sent then none else line.waiting_ms }
    | none => line ← core.wsBroke line
  if line.session.writing && line.out.size ≤ line.sent then
    line ← core.wsReact socket line .sent
  if flags &&& 1 != 0 then line := { line with readable := true }
  if flags &&& 4 != 0 then line := { line with hungUp := true }
  core.wsSettle socket (← core.wsPump socket line)

private def wsPushExec (core : Core) (id : ReqId) (payload : WebSocket.Session.Push) : BaseIO Unit := do
  let some handle := (← core.wsConns.get)[id]? | return
  match ← take core.slots handle.socket with
  | .ws line =>
    if line.use != handle.gen then put core.slots handle.socket (.ws line)
    else
      let line ← core.wsReact handle.socket line (.push payload)
      core.wsSettle handle.socket (← core.wsPump handle.socket line)
  | .http line => put core.slots handle.socket (.http line)
  | .store => put core.slots handle.socket .store
  | .free => pure ()

private def wsAnswerExec (core : Core) (id : ReqId) (index : Nat) (verdict : WebSocket.Session.Verdict) :
    BaseIO Unit := do
  let some handle := (← core.wsConns.get)[id]? | return
  match ← take core.slots handle.socket with
  | .ws line =>
    if line.use != handle.gen then put core.slots handle.socket (.ws line)
    else
      let line ← core.wsReact handle.socket line (.answered index verdict)
      core.wsSettle handle.socket (← core.wsPump handle.socket line)
  | .http line => put core.slots handle.socket (.http line)
  | .store => put core.slots handle.socket .store
  | .free => pure ()

private def askedHead (conn : Conn) (seq : Nat) : Option Request :=
  match conn.slots[seq - conn.written]? with
  | some (.asked head _ _) => some head
  | some (.ready _) | some (.stream _) | none => none

def answer (core : Core) (who : Who) (reply : who.kind.Answer) : BaseIO Unit := do
  let (upgrade?, opened) ← (fun (k : Streaming.Kind) (r : k.Answer) => match k, r with
    | .whole, response => do
      let entered ← core.entered.modifyGet fun m =>
        (m[(who.handle, who.seq)]?, m.erase (who.handle, who.seq))
      match entered with
      | some id =>
        if response.status == 101 then pure (some (id, response), none)
        else pure (none, match Stream.mode? response with | some _ => some id | none => none)
      | none => pure (none, none)
    | .pull _, _ => pure (none, none)) who.kind reply
  let unopened : BaseIO Unit := do
    if let some id := opened then core.served.closed id
    if let some (id, _) := upgrade? then
      core.wsConfigs.modify (·.erase id)
      core.served.wsClosed id
  match ← take core.slots who.handle.socket with
  | .http line =>
    if line.use != who.handle.gen then
      put core.slots who.handle.socket (.http line)
      unopened
      return
    if let some (id, response) := upgrade? then
      let now ← core.now_ms.get
      let head := (askedHead line.conn who.seq).getD { method := .get, path := [] }
      let rest := line.conn.buffer.extract line.conn.pos line.conn.buffer.size
      let wsCfg ← core.wsConfigs.modifyGet fun m => (m[id]?.getD {}, m.erase id)
      let session := WebSocket.Session.start wsCfg now head response
      let wsLine : WsLine := {
        id, cfg := wsCfg, session, use := line.use, tls := line.tls, farewell := line.farewell
        out := line.out, sent := line.sent, waiting_ms := line.waiting_ms
        readable := line.readable, hungUp := line.hungUp, ended := line.ended }
      core.wsConns.modify (·.insert id ⟨who.handle.socket, line.use⟩)
      let wsLine ← core.wsReact who.handle.socket wsLine (.attached .empty)
      if wsLine.closing then
        core.wsSettle who.handle.socket wsLine
        return
      core.served.wsAttached id
      let wsLine ← if rest.isEmpty then pure wsLine
        else core.wsReact who.handle.socket wsLine (.received rest)
      core.wsSettle who.handle.socket (← core.wsPump who.handle.socket wsLine)
      return
    let line := match opened with
      | some id => { line with heads := line.heads.enter line.conn.written who.seq id }
      | none => line
    let line ← core.react who.handle.socket line (who.kind.event who.seq reply)
    if !line.conn.streamOpen who.seq && line.streamId != opened then unopened
    core.settle who.handle.socket (← core.pump who.handle.socket line)
  | .ws wsLine =>
    put core.slots who.handle.socket (.ws wsLine)
    unopened
  | .store =>
    put core.slots who.handle.socket .store
    unopened
  | .free => unopened

/-- Register a freshly accepted socket on this core with a new monotonic generation handle. -/
private def admitSocket (core : Core) (socket : UInt32) : BaseIO Unit := do
  core.held.modify (· + 1)
  let added ← if ← core.stopped.get then pure false else core.net.add core.loop socket
  if !added then
    core.leave socket
  else
    let use ← core.uses.modifyGet fun n => (n + 1, n + 1)
    let peer := peerOf (← core.net.peer socket)
    let line : Line :=
      { conn := { since_ms := ← core.now_ms.get }, use
        peer }
    match core.shared.identity with
    | none => core.settle socket (← core.pump socket line)
    | some identity =>
      match ← (Tls.Session.accept (← identity.get)).toBaseIO with
      | .ok session => core.settle socket (← core.pump socket { line with tls := some session })
      | .error _ => core.leave socket

/-- Take the connections the acceptor gave through `core.feed`. -/
def fed (core : Core) : BaseIO Unit := do
  repeat
    let socket ← core.net.receive core.feed
    if socket == Loop.ended then core.feedEnded.set true
    if socket == Loop.failed || socket == Loop.ended then break
    core.admitSocket socket

/-- Direct `SO_REUSEPORT` acceptance on this core's listener, enforcing `connections_max`: at most
`ServerConfig.accepts_max` connections. -/
private def acceptDirect (core : Core) (listener : UInt32) : BaseIO Unit := do
  for _ in [0:core.config.accepts_max] do
    if ← core.stopped.get then break
    let socket ← core.net.accept listener
    if socket == Loop.failed then break
    if socket == Loop.unaccepted then
      core.ops.unaccepted
      break
    let allowed ← core.shared.reuseConns.modifyGet (Conn.Count.admit core.config.connections_max)
    if allowed then
      core.dealt.modify (· + 1)
      core.admitSocket socket
    else
      core.ops.refused
      core.net.close socket

/-! ## Single gate, wake-pipe SSE pushes, and loop execution -/

def arrive (core : Core) (who : Who) (request : Request) (answer : Response → BaseIO Unit) :
    BaseIO Unit := do
  let id ← core.enterPrepared request fun _ => answer
  core.entered.modify (·.insert (who.handle, who.seq) id)

def received (core : Core) (answer : ReqId × Response) : BaseIO Unit := do
  let acts ← core.pending.modifyGet fun pending =>
    let (pending, acts) := Gate.Pending.receive (α := ReqId × Request) pending answer
    (acts, pending)
  discard <| core.perform acts

/-- Expire a gate request (`504`) and immediately cancel its in-flight backend/offload work (#323). -/
def expire (core : Core) (id : ReqId) : BaseIO Unit := do
  core.wsConfigs.modify (·.erase id)
  core.served.cancel id
  let acts ← core.pending.modifyGet fun pending =>
    let (pending, acts) := Gate.Pending.expire (α := ReqId × Request) pending id
    (acts, pending)
  discard <| core.perform (.disarm id :: acts)

/-- Drain `core.streamWakes` and immediately pull ready SSE events without waiting for `poll_ms` (#647). -/
private def drainStreamWakes (core : Core) : BaseIO Unit := do
  let some q := core.shared.streamWakes[core.index]? | return
  let ids ← q.modifyGet fun s => (s, ∅)
  if ids.isEmpty then return
  for headId in ids do
    if let some handle := (← core.streams.get)[headId]? then
      match ← take core.slots handle.socket with
      | .http line =>
        if line.use == handle.gen && !line.closing && line.lingerUntil_ms.isNone && line.conn.isStreaming then
          let line ← core.react handle.socket { line with conn := line.conn.wakeStream } .tick
          core.settle handle.socket (← core.pump handle.socket line)
        else
          put core.slots handle.socket (.http line)
      | .ws line => put core.slots handle.socket (.ws line)
      | .store => put core.slots handle.socket .store
      | .free => pure ()

/-- Tell each call's waiter, if it still waits, what its work gave. -/
private def land (core : Core) : BaseIO Unit := do
  let landed ← core.landed.modifyGet fun l => (l, #[])
  for id in landed do
    let (waiter, calls) := Offload.finish id (← core.calls.get)
    core.calls.set calls
    if let some (told, _, _, _) := waiter then told

/-- Expire overdue offload calls in O(k log n) via `TimerQueue`. -/
private def expireCalls (core : Core) : BaseIO Unit := do
  let due ← core.callDeadlines.modifyGet (·.popDue (← core.now_ms.get))
  for entry in due do
    let (waiter, calls) := Offload.finish entry.value (← core.calls.get)
    core.calls.set calls
    if let some (_, expired, _, cancelled) := waiter then
      cancelled.set true
      core.ops.offloadExpired
      expired

def drain (core : Core) : BaseIO Unit := do
  core.land
  core.drainStreamWakes
  repeat
    let work ← core.work.modifyGet fun w => (w, #[])
    if work.isEmpty then break
    for w in work do
      match w with
      | .arrive who request answer => core.arrive who request answer
      | .answer who reply => core.answer who reply
      | .gate a => core.received a
      | .wsPush id payload => core.wsPushExec id payload
      | .wsAnswer id index verdict => core.wsAnswerExec id index verdict

def ready (core : Core) (socket : UInt32) (flags : UInt64) : BaseIO Unit := do
  if socket == core.feed then return ← core.fed
  if core.listener == some socket then return ← core.acceptDirect socket
  if socket == core.wake then
    repeat
      let got ← core.net.receive core.wake
      if got == Loop.failed || got == Loop.ended then break
    return
  if (← core.closedBatch.get).contains socket then return
  match ← take core.slots socket with
  | .http line => core.httpReady socket line flags
  | .ws line => core.wsReady socket line flags
  | .store =>
    put core.slots socket .store
    core.served.ready socket flags
  | .free => pure ()

/-- Replay a generational handle from `core.again` only if its socket still holds the same generation. -/
private def replayAgain (core : Core) (handle : ConnHandle) : BaseIO Unit := do
  match ← take core.slots handle.socket with
  | .http line =>
    if line.use == handle.gen then core.httpReady handle.socket line 1
    else put core.slots handle.socket (.http line)
  | .ws line =>
    if line.use == handle.gen then core.wsReady handle.socket line 1
    else put core.slots handle.socket (.ws line)
  | .store => put core.slots handle.socket .store
  | .free => pure ()

/-- Stop the core in safe order:
1. Close/stop all active SSE/HTTP/WebSocket streams FIRST (so `Served.closed`/`wsClosed` runs
   while what is served is still alive).
2. Cancel & drop all waiting gate requests (`503 busy`) and pending offload calls.
3. Stop `Served` LAST so store drivers and hubs tear down after all client sessions are closed. -/
private def halt (core : Core) : BaseIO Unit := do
  core.stopped.set true
  if let some l := core.listener then
    core.net.close l
    core.feedEnded.set true
  for (socket, (gen, _)) in (← core.timers.get).active.toList do
    match ← take core.slots socket with
    | .http line =>
      if line.use == gen then
        let line ← core.react socket line .stop
        core.settle socket (← core.pump socket line)
      else
        put core.slots socket (.http line)
    | .ws line =>
      if line.use == gen then
        let line ← core.wsReact socket line .stop
        core.wsSettle socket (← core.wsPump socket line)
      else
        put core.slots socket (.ws line)
    | .store => put core.slots socket .store
    | .free => pure ()
  for (hid, _) in (← core.streams.get).toList do
    core.closeStream hid
  let (waiting, calls) := Offload.drop (← core.calls.get)
  core.calls.set calls
  core.callDeadlines.set .empty
  for (_, _, stopped, cancelled) in waiting do
    cancelled.set true
    stopped
  let waiters ← core.waiting.modifyGet (·.drain)
  let acts ← core.pending.modifyGet fun pending =>
    let (pending, acts) := Gate.Pending.stop (α := ReqId × Request) pending
    (acts, pending)
  discard <| core.perform acts
  core.deadlines.set .empty
  core.wsConfigs.set {}
  for (id, waiter) in waiters do
    core.served.cancel id
    waiter busy
  core.publish
  core.served.stop

/-- Check connection deadlines, O(k log n) `TimerQueue` gate/offload expirations, and backend tick. -/
def tick (core : Core) : BaseIO Unit := do
  let now ← core.now_ms.get
  let phase ← core.shared.phase.get
  let stopped ← core.stopped.get
  if phase == .stopping && !stopped then core.halt
  core.expireCalls
  for (socket, gen) in (← core.timers.get).due now do
    match ← take core.slots socket with
    | .http line =>
      if line.use != gen then
        put core.slots socket (.http line)
      else if line.lingerUntil_ms.any (· ≤ now) then core.leave socket line.streamId
      else if line.waiting_ms.any (· + core.config.write_ms ≤ now) then
        core.settle socket (← core.broke line)
      else if (Conn.earlier (line.conn.deadline core.conn) (line.conn.wakeAt core.conn)).any (· ≤ now)
          && line.lingerUntil_ms.isNone then
        let line ← core.react socket line .tick
        core.settle socket (← core.pump socket line)
      else put core.slots socket (.http line)
    | .ws line =>
      if line.use != gen then
        put core.slots socket (.ws line)
      else if line.waiting_ms.any (· + core.config.write_ms ≤ now) then
        core.wsSettle socket (← core.wsBroke line)
      else if (line.session.wakeAt line.cfg).any (· ≤ now) then
        let line ← core.wsReact socket line .tick
        core.wsSettle socket (← core.wsPump socket line)
      else put core.slots socket (.ws line)
    | .store => put core.slots socket .store
    | .free => pure ()
  let dueEntries ← core.deadlines.modifyGet (·.popDue now)
  for entry in dueEntries do
    let stillDue ← core.deadlineAt.modifyGet fun m =>
      if m[entry.value]? == some entry.due then (true, m.erase entry.value) else (false, m)
    if stillDue then core.expire entry.value
  -- The listener is edge-triggered: it does not say again that connections `acceptDirect` left wait.
  if let some listener := core.listener then core.acceptDirect listener
  unless ← core.stopped.get do core.served.tick

def clock (core : Core) : BaseIO Unit := do
  let mono ← core.net.monoMsNow
  let prevMono ← core.now_ms.get
  core.now_ms.set mono
  let wall ← match ← core.net.wallMs.toBaseIO with
    | .ok w => pure w
    | .error _ =>
      -- Never fall back to epoch 0; advance from the last valid reading using monotonic elapsed time.
      let prevWall ← core.wall_ms.get
      pure (prevWall + (mono - prevMono))
  core.wall_ms.set wall
  if (← core.date.get).1 != wall / 1000 then
    core.date.set (wall / 1000, Conn.httpDate (wall / 1000 * 1000))

/-- Outcome of one `Core.stepOnce` turn: either continue with the reusable event buffer and next
scheduled tick timestamp (`tickAt`), or stop once halted, feed-ended, and holding zero sockets. -/
inductive Turn where
  | again (events : ByteArray) (tickAt : Nat)
  | stop

/-- One iteration of a core's event loop. -/
def stepOnce (core : Core) (events : ByteArray) (tickAt : Nat) : BaseIO Turn := do
  let again ← core.again.modifyGet fun a => (a, #[])
  let now ← core.now_ms.get
  let behindWake := (← core.served.wakeAt).getD tickAt
  let timerWake := (← core.deadlines.get).nextDue?.getD tickAt
  let callWake := (← core.callDeadlines.get).nextDue?.getD tickAt
  let wakeAt := min (min behindWake timerWake) callWake
  let wait := if again.isEmpty then min (wakeAt - now) (tickAt - now) else 0
  let events ← core.net.wait core.loop events (clampUInt32 wait)
  core.clock
  core.closedBatch.set ∅
  for handle in again do
    core.replayAgain handle
    core.drain
  for i in [0:events.size / 8] do
    let event := core.net.event events i.toUSize
    core.ready (event >>> 8).toUInt32 (event &&& 7)
    core.drain
  let now ← core.now_ms.get
  let wakeAt ← core.served.wakeAt
  let deadlines ← core.deadlines.get
  let callDeadlines ← core.callDeadlines.get
  let mut tickAt := tickAt
  if tickAt ≤ now || wakeAt.any (· ≤ now) || deadlines.nextDue?.any (· ≤ now)
      || callDeadlines.nextDue?.any (· ≤ now) then
    core.tick
    core.drain
    tickAt := now + core.config.tick_ms
  let stopped ← core.stopped.get
  let feedEnded ← core.feedEnded.get
  let held ← core.held.get
  if stopped && feedEnded && held == 0 then
    return .stop
  else
    return .again events tickAt

/-- Wait for the core's sockets and drive readiness until stopped, feed ended, and all connections closed. -/
def run (core : Core) : BaseIO Unit := do
  let mut events := ByteArray.emptyWithCapacity 2048
  let mut tickAt := 0
  repeat
    match ← core.stepOnce events tickAt with
    | .again ev nextTick =>
      events := ev
      tickAt := nextTick
    | .stop => break

end Core

/-- Build one core on its dedicated thread, attaching its feed, wake pipe, and optional `SO_REUSEPORT` listener. -/
def start (index cores : Nat) (config : ServerConfig) (prepare : Request → Request)
    (make : Place → IO Served) (shared : Shared) (root : Ops)
    (feed : UInt32) (listener : Option UInt32) (dealt left : IO.Ref Nat)
    (wake waker : UInt32) (holders : IO.Ref Nat) (net : Loop.Ops := .real) : IO Core := do
  discard <| net.pin index.toUInt32
  let loop ← net.new
  if loop == Loop.failed then throw (IO.userError s!"lanes: core {index} has no loop")
  try
    -- Direct listeners never receive descriptors. Watching the unused pipe after
    -- its writer closes can report EOF continuously on kqueue.
    if listener.isNone then
      unless ← net.add loop feed do throw (IO.userError s!"lanes: core {index} has no feed")
    unless ← net.add loop wake do throw (IO.userError s!"lanes: core {index} has no wake pipe")
    if let some l := listener then
      unless ← net.add loop l do throw (IO.userError s!"lanes: core {index} has no listener")
    let slots ← IO.mkRef #[]
    let work ← IO.mkRef #[]
    let now_ms ← IO.mkRef (← net.monoMsNow)
    let wall_ms ← IO.mkRef (← net.wallMs)
    let stopped ← IO.mkRef false
    let calls ← IO.mkRef {}
    let callDeadlines ← IO.mkRef TimerQueue.empty
    let landed ← IO.mkRef #[]
    let ops ← root.part
    let wsConfigs ← IO.mkRef ({} : Std.HashMap ReqId WebSocket.Session.Config)
    let closedBatch ← IO.mkRef (∅ : Std.HashSet UInt32)
    let place : Place := {
      index, cores
      watch := fun socket => do
        if ← net.add loop socket then
          put slots socket .store
          return true
        else return false
      close := fun socket => do
        put slots socket .free
        -- As `Core.leave`: an event of this turn still to come for the socket's number is not
        -- the next socket's that takes the number.
        closedBatch.modify (·.insert socket)
        net.close socket
      answer := fun a => work.modify (·.push (.gate a))
      wakeStream := shared.wakeStream
      wsConfigure := fun id cfg => wsConfigs.modify (·.insert id cfg)
      wsPush := fun id p => work.modify (·.push (.wsPush id p))
      wsAnswer := fun id idx v => work.modify (·.push (.wsAnswer id idx v))
      now_ms := now_ms.get, wall_ms := wall_ms.get
      offloadCancellable := fun work tell =>
        offloadCancellableWith shared.phase shared.offloaded shared.jobs
          config.offload_max config.gate.requestTimeout_ms stopped now_ms calls callDeadlines landed
          wake waker holders ops.offloadExpired work tell net }
    let core : Core := {
      index, config, prepare, loop, feed, listener, shared, dealt, left, slots, work, now_ms, wall_ms
      timers := ← IO.mkRef {}, streams := ← IO.mkRef {}, wsConns := ← IO.mkRef {}, wsConfigs
      entered := ← IO.mkRef {}, closedBatch
      conn := config.conn
      gate := { config.gate with pending_max := config.perCorePending_max cores }
      ops, served := ← make place
      waiting := ← IO.mkRef (Waiting.start (index * idSpan)), pending := ← IO.mkRef {}
      deadlines := ← IO.mkRef TimerQueue.empty, deadlineAt := ← IO.mkRef {}
      held := ← IO.mkRef 0, feedEnded := ← IO.mkRef listener.isSome
      uses := ← IO.mkRef 0, again := ← IO.mkRef #[], date := ← IO.mkRef (0, none)
      stopped, calls, callDeadlines, landed, wake, waker, holders, net }
    core.clock
    return core
  catch e =>
    net.close loop
    throw e

/-- One core's whole life. `started` is told once the core waits for its feed, or why it does not. -/
def thread (index cores : Nat) (config : ServerConfig) (prepare : Request → Request)
    (make : Place → IO Served) (shared : Shared) (root : Ops) (feed : UInt32)
    (listener : Option UInt32) (dealt left : IO.Ref Nat)
    (wake waker : UInt32) (holders : IO.Ref Nat) (started : IO.Promise (Option IO.Error)) :
    BaseIO Unit := do
  match ← (start index cores config prepare make shared root feed listener dealt left wake waker holders).toBaseIO with
  | .ok core =>
    started.resolve none
    core.run
    core.net.close core.loop
  | .error e =>
    if let some l := listener then Loop.close l
    started.resolve (some e)
  releaseWake holders wake waker
  Loop.close feed

/-- Close the offload job queue once every core has ended. -/
def close (shared : Shared) : BaseIO Unit :=
  shared.jobs.close

end Lanes.Http.Cores
