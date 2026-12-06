/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Lib.Net.IO.Channel
public import Lanes.Lib.TimerQueue
public import Lanes.Web.Http.Streaming
public import Lanes.Web.Http.Waiting
public import Lanes.Web.IO.Cores.Types

/-!
Per-core non-blocking HTTP/TLS/WebSocket/SSE event loop:
- Generational connection handles (`ConnHandle`) plus per-batch closed-FD guards prevent FD-reuse
  stale events from hitting freshly accepted sockets.
- Single unified admission gate (`Gate.Pending`) with O(log n) `TimerQueue` deadlines for both
  gate timeouts (`504` + `Behind.cancel`, #323) and offloaded IO timeouts.
- `protoOnce` / `protoAlone` take `WebSocket.Session` out of `core.protos` via `modifyGet` before
  stepping so `rc = 1` enables in-place `ByteArray` appends (eliminating O(N²) copies).
- WebSockets, SSE, and streaming heads flow through `Ops.observe` (real access logs & metrics),
  and `/metrics` rendering is offloaded off the core epoll loop.
- Push-on-notify SSE delivery (#647) drains `core.streamWakes` immediately on wake-pipe readiness
  and invokes `onStreamClose` immediately on `Conn.step .ended` / disconnect.
- `Core.halt` stops/closes WebSockets and SSE streams BEFORE `behind.stop`.
-/

public section

namespace Lanes.Http.Cores

open Lanes.Db

/-- A request of a connection: its generational handle, request sequence number, and answer kind. -/
structure Who where
  handle : ConnHandle
  seq : Nat
  kind : Streaming.Kind
  /-- The request the protocol of the head that entered with this id handed on as this index. -/
  proto : Option (ReqId × Nat) := none
  /-- If this answer opened a protocol (`101`), its head id, so a disconnected socket detaches it. -/
  upgrading : Option ReqId := none

structure Line where
  conn : Conn
  /-- Monotonic connection generation (`≥ 1`), paired with socket FD in `ConnHandle`. -/
  use : Nat
  /-- How the connection's requests enter: past the operators' front, for its peer. -/
  front : Request → (Response → BaseIO Unit) → BaseIO Unit
  tls : Option Tls.Session := none
  /-- The session's end was written. -/
  farewell : Bool := false
  /-- What the socket has not taken, from `sent` on, and when it began to wait. -/
  out : ByteArray := .empty
  sent : Nat := 0
  waiting_ms : Nat := 0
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
  /-- The connection is the protocol's it switched to (`Cores.Core.protos`). -/
  switched : Bool := false
  /-- The id its last head that may switch entered with. -/
  proto : Option ReqId := none
  /-- The head id of the active streamed response (SSE/chunked), if any, for push wakes & cleanup. -/
  streamId : Option ReqId := none
  /-- Accepted TCP peer IP address, populated onto every incoming `Request.peerAddr`. -/
  peer : Option Ip.Addr := none

/-- A protocol after `101`: its state, and the generational handle of its connection. -/
structure Proto (S : Type) where
  state : S
  handle : ConnHandle
  /-- The socket has closed: the protocol is told the system's answers, pushes, ticks and the
  stop, and what it writes is dropped. -/
  gone : Bool := false
  broken : Bool := false

inductive Slot where
  | free
  | http (line : Line)
  | store

instance : Inhabited Slot := ⟨.free⟩

inductive Work where
  | arrive (request : Request) (answer : Response → BaseIO Unit)
  | answer (who : Who) (response : Response)
  | gate (answer : ReqId × Response)
  | push (id : ReqId) (payload : Upgrade.Push)
  | lost (id : ReqId)

/-- What one core has. Each reference but `shared`'s is made on the core's thread and never
leaves it. -/
structure Core (α : Type) (up : Upgrade) where
  index : Nat
  config : ServerConfig
  conn : Conn.Config
  gate : GateConfig
  dispatch : Dispatch α
  loop : UInt32
  /-- The reading end of the pipe the acceptor gives this core its connections through. -/
  feed : UInt32
  /-- Optional per-core `SO_REUSEPORT` listening socket when `config.reusePort` is active. -/
  listener : Option UInt32 := none
  shared : Shared
  dealt : IO.Ref Nat
  left : IO.Ref Nat
  ops : Ops
  behind : Behind α
  /-- By socket. -/
  slots : IO.Ref (Array Slot)
  /-- Active HTTP sockets mapped to their monotonic generation (`O(open)` scans). -/
  active : IO.Ref (Std.HashMap UInt32 Nat)
  /-- Active SSE/stream head ids mapped to their generational connection handles. -/
  streams : IO.Ref (Std.HashMap ReqId ConnHandle)
  /-- Sockets closed during the current `Loop.wait` batch to block stale FD-reuse events. -/
  closedBatch : IO.Ref (Std.HashSet UInt32)
  /-- By the id its head entered with, of each head answered `101`, until it is done. -/
  protos : IO.Ref (Std.HashMap ReqId (Proto up.State))
  waiting : IO.Ref (Waiting (Response → BaseIO Unit))
  pending : IO.Ref Gate.Pending
  /-- O(log n) min-heap of armed gate request deadlines, paired with `deadlineAt` for O(1) disarm. -/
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
  /-- Work a request needs before it enters, run off the core's thread. -/
  arriving : Option (Request → IO (Except Response Request))
  /-- Offloaded calls awaiting completion on this core. -/
  calls : IO.Ref (Offload.Pool OffloadWaiter)
  /-- O(log n) min-heap of armed offload call deadlines. -/
  callDeadlines : IO.Ref (TimerQueue Nat)
  /-- The calls whose work ended, by number: written by the offload threads. -/
  landed : IO.Ref (Array Nat)
  /-- The ends of the pipe an offload thread or push-SSE notifier wakes the loop through. -/
  wake : UInt32
  waker : UInt32
  holders : IO.Ref Nat

/-- Write `bytes` after what waits. What the socket does not take waits; `none` if it is broken. -/
def push (socket : UInt32) (out : ByteArray) (sent : Nat) (bytes : ByteArray) :
    BaseIO (Option (ByteArray × Nat)) := do
  if sent < out.size then
    if sent > 0 && sent * 2 ≥ out.size then
      return some (out.extract sent out.size ++ bytes, 0)
    return some (out ++ bytes, sent)
  let n ← Loop.write socket bytes 0
  if n == Loop.broken then return none
  return if n.toNat == bytes.size then some (.empty, 0) else some (bytes, n.toNat)

def flush (socket : UInt32) (out : ByteArray) (sent : Nat) : BaseIO (Option (ByteArray × Nat)) := do
  if out.size ≤ sent then return some (.empty, 0)
  let n ← Loop.write socket out sent.toUSize
  if n == Loop.broken then return none
  let sent := sent + n.toNat
  if sent ≥ out.size then return some (.empty, 0)
  if sent * 2 ≥ out.size then return some (out.extract sent out.size, 0)
  return some (out, sent)

def take (slots : IO.Ref (Array Slot)) (socket : UInt32) : BaseIO Slot :=
  slots.modifyGet fun slots =>
    if socket.toNat < slots.size then slots.swapAt! socket.toNat .free else (.free, slots)

def put (slots : IO.Ref (Array Slot)) (socket : UInt32) (slot : Slot) : BaseIO Unit :=
  slots.modify fun slots =>
    let slots := if socket.toNat < slots.size then slots
      else slots ++ Array.replicate (socket.toNat + 1 - slots.size) Slot.free
    slots.set! socket.toNat slot

/-- The peer's address, from the bytes the socket gave. -/
def peerOf (bytes : ByteArray) : Option Ip.Addr :=
  let n := bytes.foldl (fun n b => n * 256 + b.toNat) 0
  if bytes.size == 4 then some (.v4 (.ofNat _ n))
  else if bytes.size == 16 then some (.v6 (.ofNat _ n))
  else none

namespace Core

variable {α : Type} [DecidableEq α] {up : Upgrade}

def todo (core : Core α up) (work : Work) : BaseIO Unit :=
  core.work.modify (·.push work)

def publish (core : Core α up) : BaseIO Unit := do
  if h : core.index < core.shared.inflight.size then
    let waiters := (← core.waiting.get).waiters.size
    let protos := (← core.protos.get).size
    let streams := (← core.streams.get).size
    core.shared.inflight[core.index].set (waiters + protos + streams)

/-- Do what the single gate decided. `true` if what stands behind the gate refused an input. -/
def perform (core : Core α up) (acts : List (Gate.Act α)) : BaseIO Bool := do
  let mut refused := false
  for act in acts do
    match act with
    | .respond id response =>
      if let some waiter ← core.waiting.modifyGet (·.answer id) then waiter response
    | .forward x => refused := refused || !(← core.behind.forward x)
    | .arm id =>
      let due := (← core.now_ms.get) + core.gate.requestTimeout_ms
      core.deadlineAt.modify (·.insert id due)
      core.deadlines.modify (·.push due id)
    | .disarm id =>
      core.deadlineAt.modify (·.erase id)
  core.publish
  return refused

/-- Hand an already-prepared `request` to the gate, with what waits for its answer, which is given
the id it entered with: that id. -/
def enterPrepared (core : Core α up) (request : Request) (answer : ReqId → Response → BaseIO Unit) :
    BaseIO ReqId := do
  let id ← core.waiting.modifyGet fun w => w.wait (answer w.next)
  let acts ← core.pending.modifyGet fun pending =>
    let (pending, acts) :=
      Gate.Pending.admit (α := α) core.gate Gate.acts pending id (core.dispatch.decode id request)
    (acts, pending)
  if ← core.perform acts then core.todo (.gate (id, busy))
  return id

/-- Hand `request` to the gate after running `dispatch.prepare` once. -/
def enterAs (core : Core α up) (request : Request) (answer : ReqId → Response → BaseIO Unit) :
    BaseIO ReqId :=
  core.enterPrepared (core.dispatch.prepare request) answer

def enter (core : Core α up) (request : Request) (answer : Response → BaseIO Unit) :
    BaseIO ReqId :=
  core.enterAs request fun _ => answer

/-! ## Upgraded protocol (WebSocket) handling with rc = 1 take-out-of-map -/

/-- Deliver a typed upstream message from protocol `id` directly to `behind.onUpgrade` (zero colon headers). -/
def protoDeliver (core : Core α up) (id : ReqId) (index : Nat) (msg : Upgrade.Incoming) :
    BaseIO Unit := do
  let who : Who :=
    { handle := ⟨0, 0⟩, seq := 0, kind := .whole, proto := some (id, index) }
  core.behind.onUpgrade id msg fun response =>
    core.todo (.answer who response)

/-- Legacy fallback for protocols emitting `Upgrade.Action.submit`. -/
def protoSubmit (core : Core α up) (id : ReqId) (index : Nat) (request : Request) : BaseIO Unit := do
  let who : Who :=
    { handle := ⟨0, 0⟩, seq := 0, kind := .whole, proto := some (id, index) }
  discard <| core.enter { Stream.tag request id with arrived_ms := ← core.wall_ms.get } fun response =>
    core.todo (.answer who response)

/-- Tell the protocol `event` with no socket to write to: takes `Proto` out of `core.protos` via
`modifyGet` so `rc = 1` enables in-place `ByteArray` updates. -/
def protoAlone (core : Core α up) (id : ReqId) (event : Upgrade.Event) : BaseIO Unit := do
  let some p ← core.protos.modifyGet fun m => (m[id]?, m.erase id) | return
  let (state, actions) := up.step (← core.now_ms.get) p.state event
  let broken := p.broken || event matches .broken
  unless p.gone && up.closed state do
    core.protos.modify (·.insert id { p with state, broken })
  core.publish
  for action in actions do
    match action with
    | .deliver index msg => core.protoDeliver id index msg
    | .submit index request => core.protoSubmit id index request
    | .write _ | .close => pure ()

/-- The socket of a switched connection broke: the protocol is told, and the connection closes
with nothing more to write. -/
def protoBroken (core : Core α up) (line : Line) : BaseIO Line := do
  if let some id := line.proto then core.protoAlone id .broken
  return { line with out := .empty, sent := 0, waiting_ms := 0,
                     readable := line.hungUp && !line.ended, closing := true }

/-- Tell the connection's protocol `event`: takes `Proto` out of `core.protos` via `modifyGet`
before calling `up.step` so `rc = 1` enables in-place `ByteArray` updates (eliminating O(N²)
frame buffer copies). -/
def protoOnce (core : Core α up) (socket : UInt32) (line : Line) (event : Upgrade.Event) :
    BaseIO Line := do
  let some id := line.proto | return line
  let some p ← core.protos.modifyGet fun m => (m[id]?, m.erase id) | return line
  let now ← core.now_ms.get
  let (state, actions) := up.step now p.state event
  core.protos.modify (·.insert id { p with state })
  let mut bytes := ByteArray.empty
  let mut closing := line.closing || up.closed state
  for action in actions do
    match action with
    | .write b => bytes := if bytes.isEmpty then b else bytes ++ b
    | .deliver index msg => core.protoDeliver id index msg
    | .submit index request => core.protoSubmit id index request
    | .close => closing := true
  let line := { line with closing }
  if bytes.isEmpty then return line
  let some sealed ← Channel.encrypt line.tls bytes | return ← core.protoBroken line
  let out := line.out
  let line := { line with out := .empty }
  match ← push socket out line.sent sealed with
  | some (out, sent) =>
    let waiting_ms := if out.size ≤ sent then 0 else if line.waiting_ms == 0 then now else line.waiting_ms
    return { line with out, sent, waiting_ms }
  | none => core.protoBroken line

/-- Whether the connection's protocol is in a state `f` holds of. -/
def protoIs (core : Core α up) (line : Line) (f : up.State → Bool) : BaseIO Bool := do
  let some id := line.proto | return false
  return (← core.protos.get)[id]?.any (f ·.state)

/-- `protoOnce`, then, once the connection is handed over, `sent` while the socket has taken
every byte written and the protocol waits for it. -/
def protoStep (core : Core α up) (socket : UInt32) (line : Line) (event : Upgrade.Event) :
    BaseIO Line := do
  let mut line ← core.protoOnce socket line event
  -- The WebSocket session writes its whole queue on a `sent`, whose own `sent` writes nothing.
  for _ in [0:2] do
    if line.switched && line.out.size ≤ line.sent && !line.closing
        && (← core.protoIs line up.unsent) then
      line ← core.protoOnce socket line .sent
  return line

/-- The connection is the protocol's from now on: it is told the bytes read after the head. -/
def adopt (core : Core α up) (socket : UInt32) (line : Line) (rest : ByteArray) : BaseIO Line :=
  core.protoStep socket { line with switched := true } (.attached rest)

/-! ## Streamed response tracking & immediate disconnect cleanup -/

/-- Release stream tracking for `headId` and notify `onStreamClose` immediately. -/
def closeStream (core : Core α up) (headId : ReqId) : BaseIO Unit := do
  let removed ← core.streams.modifyGet fun m =>
    if m.contains headId then (true, m.erase headId) else (false, m)
  if removed then
    core.publish
    if let some cb := core.config.onStreamClose then cb headId

/-- Synchronize stream tracking with `line.conn`: registers active streams for push wakes and
immediately cleans up when a stream ends or disconnects. -/
def syncStream (core : Core α up) (socket : UInt32) (line : Line) : BaseIO Line := do
  if line.conn.isStreaming && !line.closing then
    let headId? := line.streamId.or (line.heads.lookup line.conn.written)
    match headId? with
    | some hid =>
      let handle : ConnHandle := ⟨socket, line.use⟩
      if line.streamId != some hid then
        core.streams.modify (·.insert hid handle)
        core.publish
      return { line with streamId := some hid }
    | none => return line
  else
    if let some hid := line.streamId then
      core.closeStream hid
      return { line with streamId := none }
    return line

def broke (core : Core α up) (line : Line) : BaseIO Line := do
  if let some hid := line.streamId then core.closeStream hid
  if line.switched then return ← core.protoBroken { line with streamId := none }
  let ⟨conn, use, front, tls, farewell, _, _, _, _, hungUp, ended, _, _, heads, _, proto, _, peer⟩ := line
  let (conn, actions) := Conn.step core.conn (← core.now_ms.get) conn .broken
  for action in actions do
    match Streaming.ask heads action with
    | .notify request =>
      discard <| core.enter { request with arrived_ms := ← core.wall_ms.get, peerAddr := peer } fun _ => pure ()
    | .front .. | .enter .. | .write _ | .close => pure ()
  return { conn, use, front, tls, farewell, readable := hungUp && !ended, hungUp, ended,
           closing := true, proto, streamId := none, peer }

/-- Extract `(head, after)` directly from the front `Conn.Slot.stream` without colon-header parsing. -/
private def frontStreamHead (conn : Conn) (fallback : Request) : Request × Option String :=
  match conn.slots with
  | .stream o :: _ => (o.head, o.after)
  | .asked .. :: _ | .ready _ :: _ | .opened .. :: _ | .upgrading _ :: _ | .switched .. :: _ | [] =>
    (fallback, none)

/-- Tell the connection `event` and perform each resulting action. Stream and WebSocket heads
flow through `Ops.observe` so they receive real access logs, request IDs, and metrics; live
pulls use typed `onPull` without colon-header parsing. -/
def step (core : Core α up) (socket : UInt32) (line : Line) (event : Conn.Event) : BaseIO Line := do
  let ⟨conn, use, front, tls, farewell, out, sent, waiting_ms, readable, hungUp, ended, closing,
       lingerUntil_ms, heads, _, proto, streamId, peer⟩ := line
  let (_, date) ← core.date.get
  let before := conn.refused
  let now ← core.now_ms.get
  let (conn, actions) := Conn.step core.conn now { conn with date } event
  if before.isNone then
    if let some status := conn.refused then core.ops.refusal status
  let mut bytes := ByteArray.empty
  let mut closing := closing
  let mut heads := heads
  let mut proto := proto
  let mut switchTo := none
  let handle : ConnHandle := ⟨socket, use⟩
  for action in actions do
    if let some (_, _, rest) := Streaming.switches up.wants action then
      switchTo := some rest
      continue
    match Streaming.ask heads action with
    | .front seq request =>
      let who : Who := { handle, seq, kind := .whole }
      front { request with arrived_ms := ← core.wall_ms.get, peerAddr := peer } fun response =>
        core.todo (.answer who response)
    | .enter seq kind request =>
      let arrived ← core.wall_ms.get
      let request := { request with arrived_ms := arrived, peerAddr := peer }
      let who : Who := { handle, seq, kind }
      let answered ← match kind with
        | .pull index =>
          let (rawHead, after) := frontStreamHead conn request
          let headId := (heads.lookup seq).getD 0
          let headWithTime := { rawHead with arrived_ms := arrived, peerAddr := peer }
          match core.config.onPull with
          | some pullFn =>
            match ← pullFn headWithTime headId index after with
            | some resp => pure (some resp)
            | none =>
              match core.config.pulled with
              | some ask => ask request
              | none => pure none
          | none =>
            match core.config.pulled with
            | some ask => ask request
            | none => pure none
        | .whole | .head | .piece _ => pure none
      if let some response := answered then
        core.todo (.answer who response)
        continue
      let wants := kind == .head && up.wants request
      let deliverAnswer : ReqId → Response → BaseIO Unit ←
        if kind == .head then
          let observed ← core.ops.observe request fun response =>
            core.todo (.answer who response)
          pure fun id response => do
            if wants && response.status == 101 then
              core.protos.modify (·.insert id { state := up.start (← core.now_ms.get) request response, handle })
              core.publish
              -- Also record access log/metrics for the 101 upgrade before handing to Conn.
              let observedUp ← core.ops.observe request fun r =>
                core.todo (.answer { who with upgrading := some id } r)
              observedUp response
            else
              observed response
        else
          pure fun _ response => core.todo (.answer who response)
      let id ← core.enterAs request deliverAnswer
      heads := heads.after conn.written id (.enter seq kind request)
      if wants then proto := some id
    | .notify request =>
      discard <| core.enter { request with arrived_ms := ← core.wall_ms.get, peerAddr := peer } fun _ => pure ()
    | .write b => bytes := if bytes.isEmpty then b else bytes ++ b
    | .close => closing := true
  let line : Line ← if bytes.isEmpty then
      pure { conn, use, front, tls, farewell, out, sent, waiting_ms, readable, hungUp, ended,
             closing, lingerUntil_ms, heads, proto, streamId, peer }
    else match ← Channel.encrypt tls bytes with
      | none => core.broke { conn, use, front, tls, farewell, hungUp, ended, proto, streamId, peer }
      | some sealed =>
        match ← push socket out sent sealed with
        | some (out, sent) =>
          let waiting_ms := if out.size ≤ sent then 0 else if waiting_ms == 0 then now else waiting_ms
          pure { conn, use, front, tls, farewell, out, sent, waiting_ms, readable, hungUp, ended,
                 closing, lingerUntil_ms, heads, proto, streamId, peer }
        | none => core.broke { conn, use, front, tls, farewell, hungUp, ended, proto, streamId, peer }
  let line ← core.syncStream socket line
  match switchTo with
  | some rest => if line.closing then return line else core.adopt socket line rest
  | none => return line

/-- `step`, then `sent` while `Streaming.sentDue` says. -/
def react (core : Core α up) (socket : UInt32) (line : Line) (event : Conn.Event) : BaseIO Line := do
  let mut line ← core.step socket line event
  for _ in [0:Streaming.sentRounds] do
    if Streaming.sentDue line.conn.unsent line.out.size line.sent then
      line ← core.step socket line .sent
  return line

/-- Write what the session has to send of its own: its handshake, an alert, its end. -/
def emit (core : Core α up) (socket : UInt32) (line : Line) (bytes : ByteArray) : BaseIO Line := do
  if bytes.isEmpty then return line
  let out := line.out
  let line := { line with out := .empty }
  match ← push socket out line.sent bytes with
  | some (out, sent) =>
    let now ← core.now_ms.get
    let waiting_ms := if out.size ≤ sent then 0 else if line.waiting_ms == 0 then now else line.waiting_ms
    return { line with out, sent, waiting_ms }
  | none => core.broke line

/-- Read while the connection wants bytes, the socket has some and takes what is written. -/
def pump (core : Core α up) (socket : UInt32) (line : Line) : BaseIO Line := do
  let mut line := line
  let mut rounds := 0
  repeat
    let proto : Option up.State ← match line.switched, line.proto with
      | true, some id => (fun ps => ps[id]?.map (·.state)) <$> core.protos.get
      | true, none | false, _ => pure none
    let (wants, room) := match proto with
      | some state => (up.wantsInput state, up.room state)
      | none => (line.conn.wantsInput core.conn, line.conn.room core.conn)
    -- A switched connection reads while it writes, as its protocol bounds what waits to be sent.
    unless line.readable && (line.lingerUntil_ms.isSome
        || (!line.closing && (line.switched || line.out.size ≤ line.sent) && wants)) do break
    if rounds == 16 then
      core.again.modify (·.push ⟨socket, line.use⟩)
      break
    rounds := rounds + 1
    let want := if line.lingerUntil_ms.isSome then 65536 else min room 65536
    let lingers := line.lingerUntil_ms.isSome
    let got ← Channel.read socket (if lingers then none else line.tls) want.toUSize
    unless lingers do line ← core.emit socket line (← Channel.pending line.tls)
    match got with
    | .bytes b =>
      if Channel.drained (line.tls.isSome && !lingers) line.hungUp want b.size then
        line := { line with readable := false }
      unless lingers || b.isEmpty do
        line ← if line.switched then core.protoStep socket line (.received b)
          else core.react socket line (.received b)
    | .again => line := { line with readable := false }
    | .ended =>
      line := { line with readable := false, ended := true }
      unless line.lingerUntil_ms.isSome do
        line ← if line.switched then core.protoStep socket line .ended else core.react socket line .ended
    | .broken =>
      line := { line with readable := false, ended := true }
      unless line.lingerUntil_ms.isSome do
        line ← if line.switched then core.protoStep socket line .broken
          else core.react socket line .broken
  return line

/-- The socket of the protocol of the head that entered with `id` has closed. -/
def detach (core : Core α up) (id : ReqId) : BaseIO Unit := do
  let some p := (← core.protos.get)[id]? | return
  if up.closed p.state then
    core.protos.modify (·.erase id)
    core.publish
  else
    core.protos.modify (·.insert id { p with gone := true })
    unless p.broken do core.protoAlone id .broken

def leave (core : Core α up) (socket : UInt32) (proto : Option ReqId := none)
    (streamId : Option ReqId := none) : BaseIO Unit := do
  core.active.modify (·.erase socket)
  core.closedBatch.modify (·.insert socket)
  if let some hid := streamId then core.closeStream hid
  if let some id := proto then core.detach id
  Loop.close socket
  core.held.modify (· - 1)
  core.left.modify (· + 1)
  if core.listener.isSome then
    core.shared.reuseConns.modify (· - 1)

/-- What `Channel.settle` decides for the connection. -/
def settling (line : Line) : Channel.Settle :=
  Channel.settle line.closing (line.sent < line.out.size) line.ended line.tls.isSome line.farewell
    line.lingerUntil_ms.isSome

/-- Keep the connection, or end it once what it wrote is sent. -/
def settle (core : Core α up) (socket : UInt32) (line : Line) : BaseIO Unit := do
  let line : Line ← match settling line with
    | .farewell => core.emit socket { line with farewell := true } (← Channel.farewell line.tls)
    | .keep | .leave | .linger | .wait => pure line
  match settling line with
  | .keep | .wait | .farewell => put core.slots socket (.http line)
  | .leave => core.leave socket line.proto line.streamId
  | .linger =>
    if let some hid := line.streamId then core.closeStream hid
    let line := { line with streamId := none }
    Loop.shutdown socket
    let until_ms := (← core.now_ms.get) + core.config.linger_ms
    let line ← core.pump socket { line with lingerUntil_ms := some until_ms }
    if line.ended then core.leave socket line.proto line.streamId else put core.slots socket (.http line)

def httpReady (core : Core α up) (socket : UInt32) (line : Line) (flags : UInt64) : BaseIO Unit := do
  let mut line := line
  if flags &&& 2 != 0 && line.sent < line.out.size then
    let out := line.out
    line := { line with out := .empty }
    match ← flush socket out line.sent with
    | some (out, sent) =>
      line := { line with out, sent, waiting_ms := if out.size ≤ sent then 0 else line.waiting_ms }
    | none => line ← core.broke line
  if line.switched then
    if line.out.size ≤ line.sent && (← core.protoIs line up.unsent) then
      line ← core.protoStep socket line .sent
  else if Streaming.sentDue line.conn.unsent line.out.size line.sent then
    line ← core.react socket line .sent
  if flags &&& 1 != 0 then line := { line with readable := true }
  if flags &&& 4 != 0 then line := { line with hungUp := true }
  core.settle socket (← core.pump socket line)

/-- Tell the protocol of the head that entered with `id` `event`. -/
def protoEvent (core : Core α up) (id : ReqId) (event : Upgrade.Event) : BaseIO Unit := do
  let some p := (← core.protos.get)[id]? | return
  if p.gone then return ← core.protoAlone id event
  match ← take core.slots p.handle.socket with
  | .http line =>
    if line.use != p.handle.gen || line.proto != some id || line.lingerUntil_ms.isSome then
      put core.slots p.handle.socket (.http line)
      core.protoAlone id event
    else core.settle p.handle.socket (← core.pump p.handle.socket (← core.protoStep p.handle.socket line event))
  | .store =>
    put core.slots p.handle.socket .store
    core.protoAlone id event
  | .free => core.protoAlone id event

def answer (core : Core α up) (who : Who) (response : Response) : BaseIO Unit := do
  if let some (id, index) := who.proto then return ← core.protoEvent id (.answered index response)
  match ← take core.slots who.handle.socket with
  | .http line =>
    if line.use != who.handle.gen then
      put core.slots who.handle.socket (.http line)
      if let some id := who.upgrading then core.detach id
      return
    let line ← core.react who.handle.socket line (who.kind.event who.seq response)
    core.settle who.handle.socket (← core.pump who.handle.socket line)
  | .store =>
    put core.slots who.handle.socket .store
    if let some id := who.upgrading then core.detach id
  | .free =>
    if let some id := who.upgrading then core.detach id

def probe (core : Core α up) : BaseIO Ops.Probe :=
  core.shared.probe

/-- The answer to a request whose work in IO threw. -/
def unprepared : Response := .text "the request could not be prepared\n" 500

def offload {β : Type} (core : Core α up) : IO β → (Offload.Told β → BaseIO Unit) → BaseIO Unit :=
  offloadWith core.shared.phase core.shared.offloaded core.shared.jobs core.config.offload_max
    core.gate.requestTimeout_ms core.stopped core.now_ms core.calls core.callDeadlines core.landed
    core.wake core.waker core.holders

/-- Offload `/metrics` rendering off the core event loop when `offload_max > 0`. -/
def offloadMetrics (core : Core α up) :
    Option (IO Response → (Response → BaseIO Unit) → BaseIO Unit) :=
  if core.config.offload_max == 0 then none
  else some fun work answer =>
    core.offload work fun told =>
      match told with
      | .done resp => answer resp
      | .failed => answer (.text "metrics unavailable\n" 500)
      | .expired => answer timedOut
      | .stopped | .refused => answer busy

/-- A request whose `arrive` is work in IO enters, is answered or refused as `Offload.classify`
says of what its work was told. -/
def submit (core : Core α up) (request : Request) (answer : Response → BaseIO Unit) :
    BaseIO Unit :=
  match core.arriving with
  | none => core.todo (.arrive request answer)
  | some work =>
    if !core.config.arrives request then core.todo (.arrive request answer) else
    core.offload (work request) fun told =>
      match Offload.classify told with
      | .enter request => core.todo (.arrive request answer)
      | .answer response => answer response
      | .fail => answer unprepared
      | .expire => answer timedOut
      | .refuse => answer busy

/-- Register a freshly accepted socket on this core with a new monotonic generation handle. -/
def admitSocket (core : Core α up) (socket : UInt32) : BaseIO Unit := do
  core.held.modify (· + 1)
  if (← core.stopped.get) || !(← Loop.add core.loop socket) then
    core.leave socket
  else
    let use ← core.uses.modifyGet fun n => (n + 1, n + 1)
    core.active.modify (·.insert socket use)
    let peer := peerOf (← Loop.peer socket)
    let line : Line :=
      { conn := { since_ms := ← core.now_ms.get }, use
        front := core.ops.frontOffloaded core.probe peer core.submit core.offloadMetrics
        peer }
    match core.shared.identity with
    | none => core.settle socket (← core.pump socket line)
    | some identity =>
      match ← (Tls.Session.accept (← identity.get)).toBaseIO with
      | .ok session => core.settle socket (← core.pump socket { line with tls := some session })
      | .error _ => core.leave socket

/-- Take the connections the acceptor gave through `core.feed`. -/
def fed (core : Core α up) : BaseIO Unit := do
  repeat
    let socket ← Loop.receive core.feed
    if socket == Loop.ended then core.feedEnded.set true
    if socket == Loop.failed || socket == Loop.ended then break
    core.admitSocket socket

/-- Direct `SO_REUSEPORT` acceptance on this core's listener, enforcing `connections_max`. -/
def acceptDirect (core : Core α up) (listener : UInt32) : BaseIO Unit := do
  for _ in [0:256] do
    if ← core.stopped.get then break
    let socket ← Loop.accept listener
    if socket == Loop.failed then break
    if socket == Loop.unaccepted then
      core.ops.unaccepted
      break
    let allowed ← core.shared.reuseConns.modifyGet fun n =>
      if n < core.config.connections_max then (true, n + 1) else (false, n)
    if allowed then
      core.dealt.modify (· + 1)
      core.admitSocket socket
    else
      core.ops.refused
      Loop.close socket

/-! ## Single gate, wake-pipe SSE pushes, and loop execution -/

def arrive (core : Core α up) (request : Request) (answer : Response → BaseIO Unit) :
    BaseIO Unit :=
  let request := core.dispatch.prepare request
  discard <| core.enterPrepared request fun _ => answer

def lost (core : Core α up) (id : ReqId) : BaseIO Unit := do
  if (← core.protos.get).contains id then core.protoEvent id .broken

def received (core : Core α up) (answer : ReqId × Response) : BaseIO Unit := do
  if (← core.protos.get).contains answer.1 then return ← core.protoEvent answer.1 (.pushed answer.2)
  let acts ← core.pending.modifyGet fun pending =>
    let (pending, acts) := Gate.Pending.receive (α := α) Gate.acts pending answer
    (acts, pending)
  discard <| core.perform acts

/-- Expire a gate request (`504`) and immediately cancel its in-flight backend/offload work (#323). -/
def expire (core : Core α up) (id : ReqId) : BaseIO Unit := do
  core.behind.cancel id
  let acts ← core.pending.modifyGet fun pending =>
    let (pending, acts) := Gate.Pending.expire (α := α) Gate.acts pending id
    (acts, pending)
  discard <| core.perform (.disarm id :: acts)

/-- Drain `core.streamWakes` and immediately pull ready SSE events without waiting for `poll_ms` (#647). -/
def drainStreamWakes (core : Core α up) : BaseIO Unit := do
  let some q := core.shared.streamWakes[core.index]? | return
  let ids ← q.modifyGet fun a => (a, #[])
  for headId in ids do
    if let some handle := (← core.streams.get)[headId]? then
      match ← take core.slots handle.socket with
      | .http line =>
        if line.use == handle.gen && !line.closing && line.lingerUntil_ms.isNone && line.conn.isStreaming then
          let line ← core.react handle.socket { line with conn := line.conn.wakeStream } .tick
          core.settle handle.socket (← core.pump handle.socket line)
        else
          put core.slots handle.socket (.http line)
      | .store => put core.slots handle.socket .store
      | .free => pure ()

/-- Tell each call's waiter, if it still waits, what its work gave. -/
def land (core : Core α up) : BaseIO Unit := do
  let landed ← core.landed.modifyGet fun l => (l, #[])
  for id in landed do
    let (waiter, calls) := Offload.finish id (← core.calls.get)
    core.calls.set calls
    if let some ((told, _, _, _), _) := waiter then told

/-- Expire overdue offload calls in O(k log n) via `TimerQueue`. -/
def expireCalls (core : Core α up) : BaseIO Unit := do
  let due ← core.callDeadlines.modifyGet (·.popDue (← core.now_ms.get))
  for entry in due do
    let (waiter, calls) := Offload.finish entry.value (← core.calls.get)
    core.calls.set calls
    if let some ((_, expired, _, cancelled), _) := waiter then
      cancelled.set true
      expired

def drain (core : Core α up) : BaseIO Unit := do
  core.land
  core.drainStreamWakes
  repeat
    let work ← core.work.modifyGet fun w => (w, #[])
    if work.isEmpty then break
    for w in work do
      match w with
      | .arrive request answer => core.arrive request answer
      | .answer who response => core.answer who response
      | .gate a => core.received a
      | .push id payload => core.protoEvent id (.push payload)
      | .lost id => core.lost id

def ready (core : Core α up) (socket : UInt32) (flags : UInt64) : BaseIO Unit := do
  if socket == core.feed then return ← core.fed
  if core.listener == some socket then return ← core.acceptDirect socket
  if socket == core.wake then
    repeat
      let got ← Loop.receive core.wake
      if got == Loop.failed || got == Loop.ended then break
    return
  if (← core.closedBatch.get).contains socket then return
  match ← take core.slots socket with
  | .http line => core.httpReady socket line flags
  | .store =>
    put core.slots socket .store
    core.behind.ready socket flags
  | .free => pure ()

/-- Replay a generational handle from `core.again` only if its socket still holds the same generation. -/
def replayAgain (core : Core α up) (handle : ConnHandle) : BaseIO Unit := do
  match ← take core.slots handle.socket with
  | .http line =>
    if line.use == handle.gen then core.httpReady handle.socket line 1
    else put core.slots handle.socket (.http line)
  | .store => put core.slots handle.socket .store
  | .free => pure ()

/-- Stop the core in safe order:
1. Close/stop all active WebSockets and SSE/HTTP streams FIRST (so `onClose` and `onStreamClose`
   run while `behind` is still alive!).
2. Cancel & drop all waiting gate requests (`503 busy`) and pending offload calls.
3. Stop `behind` LAST so store drivers and hubs tear down after all client sessions are closed. -/
def halt (core : Core α up) : BaseIO Unit := do
  core.stopped.set true
  if let some l := core.listener then
    Loop.close l
    core.feedEnded.set true
  for (socket, gen) in (← core.active.get).toList do
    match ← take core.slots socket with
    | .http line =>
      if line.use == gen then
        let line ← if line.switched then core.protoStep socket line .stop
          else core.react socket (← core.protoOnce socket line .stop) .stop
        core.settle socket (← core.pump socket line)
      else
        put core.slots socket (.http line)
    | .store => put core.slots socket .store
    | .free => pure ()
  for (id, p) in (← core.protos.get).toList do
    if p.gone then core.protoAlone id .stop
  for (hid, _) in (← core.streams.get).toList do
    core.closeStream hid
  let (waiting, calls) := Offload.drop (← core.calls.get)
  core.calls.set calls
  core.callDeadlines.set .empty
  for ((_, _, stopped, cancelled), _) in waiting do
    cancelled.set true
    stopped
  let waiters ← core.waiting.modifyGet (·.drain)
  core.pending.set {}
  core.deadlines.set .empty
  core.deadlineAt.set {}
  for (id, waiter) in waiters do
    core.behind.cancel id
    waiter busy
  core.publish
  core.behind.stop

/-- Check connection deadlines, O(k log n) `TimerQueue` gate/offload expirations, and backend tick. -/
def tick (core : Core α up) : BaseIO Unit := do
  let now ← core.now_ms.get
  if (← core.shared.phase.get) != 0 && !(← core.stopped.get) then core.halt
  core.expireCalls
  for (socket, gen) in (← core.active.get).toList do
    match ← take core.slots socket with
    | .http line =>
      if line.use != gen then
        put core.slots socket (.http line)
      else if line.lingerUntil_ms.any (· ≤ now) then core.leave socket line.proto line.streamId
      else if line.waiting_ms != 0 && line.waiting_ms + core.config.write_ms ≤ now then
        core.settle socket (← core.broke line)
      else if line.switched then
        if ← core.protoIs line fun state => (up.wakeAt state).any (· ≤ now) then
          match line.proto, line.lingerUntil_ms with
          | some id, some _ =>
            core.protoAlone id .tick
            put core.slots socket (.http line)
          | some _, none | none, _ => core.settle socket (← core.pump socket (← core.protoStep socket line .tick))
        else put core.slots socket (.http line)
      else if (Conn.earlier (line.conn.deadline core.conn) (line.conn.wakeAt core.conn)).any (· ≤ now)
          && line.lingerUntil_ms.isNone then
        let line ← core.react socket line .tick
        core.settle socket (← core.pump socket line)
      else put core.slots socket (.http line)
    | .store => put core.slots socket .store
    | .free => pure ()
  for (id, p) in (← core.protos.get).toList do
    if p.gone && (up.wakeAt p.state).any (· ≤ now) then core.protoAlone id .tick
  let dueEntries ← core.deadlines.modifyGet (·.popDue now)
  for entry in dueEntries do
    let stillDue ← core.deadlineAt.modifyGet fun m =>
      if m[entry.value]? == some entry.due then (true, m.erase entry.value) else (false, m)
    if stillDue then core.expire entry.value
  unless ← core.stopped.get do core.behind.tick

def clock (core : Core α up) : BaseIO Unit := do
  let mono ← IO.monoMsNow
  let prevMono ← core.now_ms.get
  core.now_ms.set mono
  let wall ← match ← Clock.wallMs.toBaseIO with
    | .ok w => pure w
    | .error _ =>
      -- Never fall back to epoch 0; advance from the last valid reading using monotonic elapsed time.
      let prevWall ← core.wall_ms.get
      pure (prevWall + (mono - prevMono))
  core.wall_ms.set wall
  if (← core.date.get).1 != wall / 1000 then
    core.date.set (wall / 1000, Conn.httpDate (wall / 1000 * 1000))

/-- Wait for the core's sockets and drive readiness until stopped, feed ended, and all connections closed. -/
def run (core : Core α up) : BaseIO Unit := do
  let mut events := ByteArray.emptyWithCapacity 2048
  let mut tickAt := 0
  let mut busy := false
  repeat
    let again ← core.again.modifyGet fun a => (a, #[])
    let now ← core.now_ms.get
    let behindWake := (← core.behind.wakeAt).getD tickAt
    let timerWake := (← core.deadlines.get).nextDue?.getD tickAt
    let wakeAt := min behindWake timerWake
    let wait := if again.isEmpty && !busy then min (wakeAt - now) (tickAt - now) else 0
    events ← Loop.wait core.loop events (clampUInt32 wait)
    core.clock
    core.closedBatch.set ∅
    for handle in again do
      core.replayAgain handle
      core.drain
    for i in [0:events.size / 8] do
      let event := Loop.event events i.toUSize
      core.ready (event >>> 8).toUInt32 (event &&& 7)
      core.drain
    busy ← core.behind.turn
    core.drain
    let now ← core.now_ms.get
    if tickAt ≤ now || (← core.behind.wakeAt).any (· ≤ now)
        || (← core.deadlines.get).nextDue?.any (· ≤ now) then
      core.tick
      core.drain
      tickAt := now + core.config.tick_ms
    if (← core.stopped.get) && (← core.feedEnded.get) && (← core.held.get) == 0
        then break

end Core

/-- Build one core on its dedicated thread, attaching its feed, wake pipe, and optional `SO_REUSEPORT` listener. -/
def start {α : Type} [DecidableEq α] (index cores : Nat) (config : ServerConfig) (dispatch : Dispatch α)
    (upgrade : Option Upgrade) (make : Place → IO (Behind α)) (shared : Shared) (root : Ops)
    (feed : UInt32) (listener : Option UInt32) (dealt left : IO.Ref Nat)
    (arrive : Option (Request → IO (Except Response Request)))
    (wake waker : UInt32) (holders : IO.Ref Nat) : IO (Core α (upgrade.getD .none)) := do
  discard <| Loop.pin index.toUInt32
  let loop ← Loop.new
  if loop == Loop.failed then throw (IO.userError s!"lanes: core {index} has no loop")
  try
    unless ← Loop.add loop feed do throw (IO.userError s!"lanes: core {index} has no feed")
    unless ← Loop.add loop wake do throw (IO.userError s!"lanes: core {index} has no wake pipe")
    if let some l := listener then
      unless ← Loop.add loop l do throw (IO.userError s!"lanes: core {index} has no listener")
    let slots ← IO.mkRef #[]
    let work ← IO.mkRef #[]
    let now_ms ← IO.mkRef (← IO.monoMsNow)
    let wall_ms ← IO.mkRef (← Clock.wallMs)
    let stopped ← IO.mkRef false
    let calls ← IO.mkRef {}
    let callDeadlines ← IO.mkRef TimerQueue.empty
    let landed ← IO.mkRef #[]
    let place : Place := {
      index, cores
      watch := fun socket => do
        if ← Loop.add loop socket then
          put slots socket .store
          return true
        else return false
      close := fun socket => do
        put slots socket .free
        Loop.close socket
      answer := fun a => work.modify (·.push (.gate a))
      push := fun id payload => work.modify (·.push (.push id payload))
      wakeStream := shared.wakeStream
      lost := fun id => work.modify (·.push (.lost id))
      now_ms := now_ms.get, wall_ms := wall_ms.get
      offload := offloadWith shared.phase shared.offloaded shared.jobs config.offload_max
        config.gate.requestTimeout_ms stopped now_ms calls callDeadlines landed wake waker holders
      offloadCancellable := offloadCancellableWith shared.phase shared.offloaded shared.jobs
        config.offload_max config.gate.requestTimeout_ms stopped now_ms calls callDeadlines landed
        wake waker holders }
    let core : Core α (upgrade.getD .none) := {
      index, config, dispatch, loop, feed, listener, shared, dealt, left, slots, work, now_ms, wall_ms
      active := ← IO.mkRef {}, streams := ← IO.mkRef {}, closedBatch := ← IO.mkRef ∅
      protos := ← IO.mkRef {}
      conn := config.conn (upgrade.map (·.wants))
      gate := { config.gate with maxPending := config.perCoreMaxPending cores }
      ops := ← root.part, behind := ← make place
      waiting := ← IO.mkRef (Waiting.start (index * idSpan)), pending := ← IO.mkRef {}
      deadlines := ← IO.mkRef TimerQueue.empty, deadlineAt := ← IO.mkRef {}
      held := ← IO.mkRef 0, feedEnded := ← IO.mkRef listener.isSome
      uses := ← IO.mkRef 0, again := ← IO.mkRef #[], date := ← IO.mkRef (0, none)
      stopped, arriving := arrive, calls, callDeadlines, landed, wake, waker, holders }
    core.clock
    return core
  catch e =>
    Loop.close loop
    throw e

/-- One core's whole life. `started` is told once the core waits for its feed, or why it does not. -/
def thread {α : Type} [DecidableEq α] (index cores : Nat) (config : ServerConfig) (dispatch : Dispatch α)
    (up : Option Upgrade) (make : Place → IO (Behind α)) (shared : Shared) (root : Ops) (feed : UInt32)
    (listener : Option UInt32) (dealt left : IO.Ref Nat)
    (arrive : Option (Request → IO (Except Response Request)))
    (wake waker : UInt32) (holders : IO.Ref Nat) (started : IO.Promise (Option IO.Error)) :
    BaseIO Unit := do
  match ← (start index cores config dispatch up make shared root feed listener dealt left arrive wake waker holders).toBaseIO with
  | .ok core =>
    started.resolve none
    core.run
    Loop.close core.loop
  | .error e =>
    if let some l := listener then Loop.close l
    started.resolve (some e)
  releaseWake holders wake waker
  Loop.close feed

/-- Close the offload job queue once every core has ended. -/
def close (shared : Shared) : BaseIO Unit :=
  shared.jobs.close

end Lanes.Http.Cores
