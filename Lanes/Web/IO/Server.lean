/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Std.Async
public import Lanes.Web.Http.Admit
public import Lanes.Web.Http.Compress
public import Lanes.Web.Http.Conn
public import Lanes.Web.Http.Upgrade
public import Lanes.Web.Http.View
public import Lanes.Web.Http.Waiting
public import Lanes.Web.IO.Ops
public import Lanes.Web.IO.Transport
public import Lanes.Web.Http.Shutdown
public import Lanes.Runtime.IO.Signal

/-!
The HTTP server adapter: the IO around the gate and the connections. It accepts connections on
`Std.Net`, tells each one's `Conn` what happened and does what it answers: it reads the socket
when the connection wants bytes, puts each request it reads before the gate, hands the runtime
what the gate admits, writes the responses it is given and closes. A request is prepared as the
bridge says (`Bridge.prepare`) and given an id no other request has before the gate sees it;
before that, work it needs in IO is done by `arrive`, if it is given, on a task of its own.
What the bytes are as requests, in what order responses go out, when to answer `100 Continue`,
when a client has taken too long and when to close are `Conn.step`'s decisions; which requests
are waiting, when one times out and when the system is too busy are the gate's (`Gate.step`).
Neither is this file's.

The gate is not an actor of the system: its decisions
are made here, under the lock of the table of waiting requests, on the thread of the request,
the runtime's answer or the ticker. The runtime runs `admitted sys` (`serve`) or
`admittedFronted sys`, which also takes inputs that are no request and puts out what is no
response (`serveFronted`); both are `sys` with no actor that every request goes through. What
is trusted is that this file does what `Gate.step` returns, as `Lanes/Web/Http/AdmitSound.lean`
models it. It keeps the requests waiting as a set (`Gate.Pending`), which decides what
`Gate.step` decides on a list of the same ids (`Gate.Pending.admit_holds`).

`serveDirect` runs no runtime: what the gate admits goes to a function, on the task that put
the request before the gate, and the function gives the gate each answer. `Http.serveHandler`
(`Lanes/Web/IO/Store.lean`) serves an application whose logic is a handler so, as
`Lanes/Web/Http/DirectSound.lean` models it.

A request the application's `view` names is a read (`Http.View`): it never enters the system.
It waits behind a gate of its own (`readBridge`, bounded by `ServerConfig.reads`) for a peek of
the actors it reads, each between two of its steps (`Runtime.tryPeek`), and is answered from
their states off the workers' threads, or `504` at its deadline. It takes an id from the same
table as every request.

A connection whose request switches protocols (`Http.Upgrade`) is run by the same loop once
`Conn` hands it over: the loop tells the protocol's machine what happened and does what it
answers, as it does for `Conn`, but reads while it writes. Its requests go through the gate as
pieces do. An output of the system that answers the id the head entered with, once the gate has
answered that id `101`, goes to the connection instead of the gate (`Gate.receive_absent`): it
is registered under that id when the gate hands the `101` to the connection, on the runtime's
thread, so every later output finds it.

With `ServerConfig.tls`, every connection is a TLS session (`Transport`), whose handshake is the
first bytes it reads: the connection's deadlines run from its start, through the handshake, as
they run for one in the clear, and a handshake that fails ends the connection as a broken socket
does. The identity is loaded before the server listens, and again by `Server.reloadTls`, or on
SIGHUP while `stopOnSignal` waits; each connection keeps the one it began with. Without it nothing
of TLS is loaded or run.

One refusal is made here: `503` when the runtime's inbox is full. Before each step the loop
tells the connection the date by the wall clock (`Conn.date`), so that what it writes carries a
`Date` header, and when the step notes a refusal of the connection's own (`Conn.refused`), the
loop counts and logs it (`Ops.refusal`).
-/

public section

namespace Lanes.Http

open Std Std.Async

variable {σ τ : Signature}

/-- The server's certificate and key, PEM files read at the start and at each reload. -/
structure TlsConfig where
  /-- The certificate chain: the server's certificate, then the intermediates. -/
  cert : System.FilePath
  /-- The private key of the certificate, unencrypted. -/
  key : System.FilePath

/-- Every limit is explicit (rule 2.6). -/
structure ServerConfig where
  /-- The IPv4 address to bind. -/
  host : String := "127.0.0.1"
  /-- `0` picks a free port. -/
  port : UInt16 := 8080
  /-- Larger request bodies are refused with `413`. -/
  maxBodyBytes : Nat := 1048576
  /-- The other limits of a request; its `body_max` is `maxBodyBytes`. -/
  limits : Request.Limits := {}
  /-- Requests read from one connection whose responses are not yet written. -/
  inflight_max : Nat := 16
  /-- Connections open at once. One more is closed as soon as it is accepted. -/
  connections_max : Nat := 1024
  /-- Requests whose `arrive` runs at once, each on a thread of its own; one more is answered
  `503` before its work begins. -/
  arriving_max : Nat := 64
  /-- How long a connection with nothing in flight is kept open for the next request. -/
  idle_ms : Nat := 10000
  head_ms : Nat := 10000
  body_ms : Nat := 30000
  /-- Which requests stream, by their head (`Conn.Config.streams`): the body is handed to the
  system in pieces, and the answer may open a response whose parts the system gives one at a
  time. -/
  streams : Option (Request → Bool) := none
  piece_max : Nat := 65536
  streamBody_max : Nat := 1099511627776
  part_max : Nat := 1048576
  poll_ms : Nat := 1000
  heartbeat_ms : Nat := 15000
  /-- A response that the client has not taken in this long ends the connection. -/
  write_ms : Nat := 30000
  /-- How long what the client still sends is read and dropped before the socket is closed, so
  that the client reads the last response rather than a reset. -/
  linger_ms : Nat := 2000
  /-- How often deadlines are looked at: a connection is told one has passed up to this late. -/
  tick_ms : Nat := 25
  /-- Threads of the server's own that run the connections, each connection on one of them for
  its whole life, dealt in turn as they are accepted. With `0`, a connection's loop runs on
  whichever of Lean's task threads tells it something. Four by default: on the warm machine they
  serve 21–30% more requests a second than `0` for a quarter less CPU (`bench/README.md`). -/
  ioThreads : Nat := 4
  /-- The gate's bounds. -/
  gate : GateConfig := {}
  /-- The bounds of the reads, the requests a view answers from the state: how long one waits for
  the runtime's peek before it is answered `504`, and how many may wait at once. -/
  reads : GateConfig := {}
  /-- Metrics, health and the access log, answered and written by the server: all off by
  default (`Lanes/Web/IO/Ops.lean`). -/
  ops : OpsConfig := {}
  /-- Responses compressed with gzip for clients that take it, on the connection's thread
  (`Lanes/Web/Http/Compress.lean`). Off by default: see BREACH there. -/
  compression : Option Compression := none
  /-- Serve TLS with this certificate and key; with none, connections are in the clear. -/
  tls : Option TlsConfig := none

private def ServerConfig.conn (config : ServerConfig) (upgrades : Option (Request → Bool)) :
    Conn.Config where
  limits := { config.limits with body_max := config.maxBodyBytes }
  inflight_max := config.inflight_max
  idle_ms := config.idle_ms
  head_ms := config.head_ms
  body_ms := config.body_ms
  streams := config.streams
  piece_max := config.piece_max
  streamBody_max := config.streamBody_max
  part_max := config.part_max
  poll_ms := config.poll_ms
  heartbeat_ms := config.heartbeat_ms
  upgrades

/-- What a connection's loop is told. -/
private inductive Ev where
  | conn (e : Conn.Event)
  /-- The read the loop started has ended: bytes, the end of them, or an error. -/
  | read (r : Option (Except IO.Error (Option ByteArray)))
  /-- Look again: the connection has begun, or the write the loop waited for has ended. -/
  | resume
  /-- A deadline the loop gave may have passed. -/
  | alarm
  /-- The write the loop waited for to tell the connection it was sent has ended. -/
  | sent
  /-- For the protocol the connection switched to. -/
  | proto (e : Upgrade.Event)
  /-- The answer to a request, to be compressed as its `Accept-Encoding` allows before the
  connection is told it. -/
  | answer (seq : Nat) (acceptEncoding : Option String) (r : Response)

/-- What the loop of a connection and those who tell it something share. The loop runs on the
thread that tells it something while it is not running, and never waits. -/
private structure Box where
  /-- Newest first. -/
  events : List Ev := []
  running : Bool := false
  /-- When to tell the loop `alarm`. -/
  alarm_ms : Option Nat := none

private abbrev ReadEnd := Transport.ReadEnd
private abbrev WriteEnd := Transport.WriteEnd

/-- What only the running loop touches. -/
private structure Loop (up : Upgrade) where
  conn : Conn
  /-- The read started that has not ended. One at a time. -/
  reading : Option ReadEnd := none
  /-- The last write and when it began. While it has not ended nothing is read, so that what
  waits to be written is bounded by what is in flight. -/
  writing : Option (WriteEnd × Nat) := none
  resumeSet : Bool := false
  /-- The ids the heads of the requests that stream entered the system with, by number. -/
  heads : List (Nat × ReqId) := []
  /-- The connection will be told `sent` when the last write ends. -/
  sentSet : Bool := false
  left : Bool := false
  /-- The protocol the connection switches to, from the system's `101`, and the id its head
  entered with. -/
  proto : Option up.State := none
  protoId : Option ReqId := none
  /-- `Conn` has handed the connection over to `proto`. -/
  switched : Bool := false
  /-- The connection closed before it was handed over, and `proto` has been told. -/
  abandoned : Bool := false

/-- A thread of the server's own that runs the loops of the connections dealt to it, one after
another, and parks when none has anything to do. -/
private structure Lane where
  parker : Parker
  ready : Mutex (Array (BaseIO Unit))
  done : IO.Promise Unit

private def Lane.post (lane : Lane) (job : BaseIO Unit) : BaseIO Unit := do
  lane.ready.atomically (modify (·.push job))
  lane.parker.unpark

/-- Run what is posted until `down` is resolved. -/
private def Lane.run (lane : Lane) : BaseIO Unit := do
  repeat
    let jobs ← lane.ready.atomically (modifyGet fun jobs => (jobs, #[]))
    if jobs.isEmpty then
      if ← IO.hasFinished lane.done.result? then break
      lane.parker.park
    else
      for job in jobs do job

private structure Line (up : Upgrade) where
  transport : Transport
  box : Mutex Box
  loop : IO.Ref (Loop up)
  ended : IO.Promise Unit
  /-- The thread this connection's loop runs on, if the server has threads of its own. -/
  lane : Option Lane := none

/-- What the server keeps of a connection. -/
private structure Open where
  box : Mutex Box
  ended : IO.Promise Unit
  tell : Ev → BaseIO Unit

private structure Connections where
  count : Conn.Count := {}
  alive : Std.HashMap Nat Open := {}
  next : Nat := 0

/-- The server's front: who waits on which id, and the gate's state, the requests waiting for
the system (`Gate.step`) with when each is due. -/
private structure Desk where
  waiting : Waiting (Response → BaseIO Unit)
  pending : Gate.Pending := {}
  /-- The reads waiting for their peek: the state of their gate. -/
  reads : Gate.Pending := {}
  deadlines : Std.HashMap ReqId Nat := {}

/-- What the lock's cell holds while its desk is out of it. -/
private def Desk.hole : Desk := { waiting := Waiting.start 0 }

/-- Do what the gate decided, but pass nothing on: arm and disarm deadlines, and take the
waiters of the requests it answers, with their answers. -/
private def Desk.apply {σ : Signature} (d : Desk) (due_ms : Nat) :
    List (Gate.Act σ) → Desk × List (BaseIO Unit)
  | [] => (d, [])
  | act :: acts =>
    let (d, now) : Desk × List (BaseIO Unit) := match act with
      | .respond id response =>
        let (waiter, waiting) := d.waiting.answer id
        ({ d with waiting }, (waiter.map (· response)).toList)
      | .forward _ => (d, [])
      | .arm id => ({ d with deadlines := d.deadlines.insert id due_ms }, [])
      | .disarm id => ({ d with deadlines := d.deadlines.erase id }, [])
    let (d, later) := d.apply due_ms acts
    (d, now ++ later)

/-- The runtime is private because the gate answers each request once only if request ids are
never reused, and the server is what allocates them. -/
structure Server (system : System τ) [Hashable τ.Id] where
  private mk ::
  /-- None when the server makes the system's steps itself (`serveDirect`). -/
  private runtime : Option (Runtime system)
  private listener : TCP.Socket.Server
  private desk : Mutex Desk
  private connections : Mutex Connections
  private down : IO.Promise Unit
  private localPort : UInt16
  private lanes : Array Lane
  private ops : Ops
  /-- The identity new connections present, with the files it is read from. -/
  private identity : Option (TlsConfig × IO.Ref Tls.Identity)

/-- How a connection's loop reaches the rest of the server. -/
private structure Ctx (up : Upgrade) where
  config : ServerConfig
  conn : Conn.Config
  /-- Hand a request to the system, with whom to tell its answer. -/
  submit : Request → (Response → BaseIO Unit) → BaseIO Unit
  /-- Hand a request that streams, or a piece or a pull of one, or a request of a protocol
  switched to, to the system, with whom to tell its answer and the id it entered with; that id,
  unless the system was too busy to take it. These pass by the operations front (`Ops.front`),
  whose answers are whole. -/
  submitStream : Request → (ReqId → Response → BaseIO Unit) → BaseIO (Option ReqId)
  /-- Send the outputs that answer this id, from now on, to the connection that switched. -/
  route : ReqId → (Response → BaseIO Unit) → BaseIO Unit
  unroute : ReqId → BaseIO Unit
  /-- Forget the connection, which has closed. -/
  leave : BaseIO Unit
  /-- The value of the `Date` header now. -/
  date : BaseIO (Option String)
  /-- Count and log a request the connection refused itself, with its status. -/
  refused : Nat → BaseIO Unit

/-- Whether the last write has failed. One still going on has not. -/
private def failedWrite {up : Upgrade} (loop : Loop up) : BaseIO Bool := do
  let some (w, _) := loop.writing | return false
  if !(← IO.hasFinished w.result?) then return false
  return !(w.result?.get matches some (.ok ()))

/-- When the last write is to have ended, while it has not. -/
private def writeBy {up : Upgrade} (write_ms : Nat) (loop : Loop up) : BaseIO (Option Nat) := do
  let some (w, start) := loop.writing | return none
  return if ← IO.hasFinished w.result? then none else some (start + write_ms)

/-- Write `bytes`, unless the last write failed; `none` if it could not be. -/
private def write {up : Upgrade} (line : Line up) (loop : Loop up) (bytes : ByteArray) :
    BaseIO (Option (Loop up)) := do
  let failed ← failedWrite loop
  let sent ← (line.transport.send bytes).toBaseIO
  match failed, sent with
  | false, .ok w => return some { loop with writing := some (w, ← IO.monoMsNow) }
  | _, _ => return none

mutual

/-- Tell the connection's loop `ev`. If the loop is not running it runs now: on its lane if it
has one, else on this thread when `here`, else on a task of its own. -/
private partial def tell {up : Upgrade} (ctx : Ctx up) (line : Line up) (here : Bool) (ev : Ev) :
    BaseIO Unit := do
  let start ← line.box.atomically do
    modifyGet fun b => (!b.running, { b with events := ev :: b.events, running := true })
  if start then
    match line.lane with
    | some lane => lane.post (run ctx line)
    | none => if here then run ctx line else discard <| BaseIO.asTask (run ctx line)

/-- Do what the connection asks after `event`. When a write fails, what the connection asks
after `broken` is done in place of the rest. -/
private partial def react {up : Upgrade} (ctx : Ctx up) (line : Line up) (loop : Loop up)
    (event : Conn.Event) : BaseIO (Loop up) := do
  let event := if ← failedWrite loop then .broken else event
  let before := loop.conn.refused
  let (conn, actions) := { loop.conn with date := ← ctx.date }.step ctx.conn (← IO.monoMsNow) event
  if before.isNone then
    if let some status := conn.refused then ctx.refused status
  let mut loop := { loop with conn }
  let mut todo := actions
  repeat
    match todo with
    | [] => break
    | action :: rest =>
      todo := rest
      match action with
      | .submit seq request =>
        let accept := request.header? "accept-encoding"
        ctx.submit request fun r => tell ctx line false (.answer seq accept r)
      | .begin seq request =>
        let id ← ctx.submitStream request fun id r => do
          if r.status == 101 && up.wants request then
            ctx.route id fun r => tell ctx line false (.proto (.pushed r))
          tell ctx line false (.conn (.responded seq r))
        let heads := loop.heads.filter (·.1 ≥ loop.conn.written)
        loop := { loop with heads := match id with
          | some id => (seq, id) :: heads
          | none => heads }
      | .piece seq index request =>
        let reply := fun (_ : ReqId) r => tell ctx line false (.conn (.took seq index r))
        match loop.heads.lookup seq with
        | some id => discard <| ctx.submitStream (Stream.tag request id) reply
        | none => reply 0 (.text "the request is not with the system\n" 400)
      | .pull seq index request =>
        let reply := fun (_ : ReqId) r => tell ctx line false (.conn (.pulled seq index r))
        match loop.heads.lookup seq with
        | some id => discard <| ctx.submitStream (Stream.tag request id) reply
        | none => reply 0 (.text "the request is not with the system\n" 400)
      | .interim _ bytes | .write _ bytes | .part _ bytes =>
        match ← write line loop bytes with
        | some l => loop := l
        | none =>
          let (broken, actions) := loop.conn.step ctx.conn (← IO.monoMsNow) .broken
          loop := { loop with conn := broken }
          todo := actions
      | .switch _ _ _ rest =>
        if loop.proto.isSome then
          loop ← reactProto ctx line { loop with switched := true } (.attached rest)
        else line.transport.hangUp loop.reading ctx.config.linger_ms
      | .close => line.transport.hangUp loop.reading ctx.config.linger_ms
  return loop

/-- Do what the protocol the connection switched to asks after `event`. When a write fails, what
it asks after `broken` is done in place of the rest. -/
private partial def reactProto {up : Upgrade} (ctx : Ctx up) (line : Line up) (loop : Loop up)
    (event : Upgrade.Event) : BaseIO (Loop up) := do
  let some state := loop.proto | return loop
  let event := if loop.switched && (← failedWrite loop) then .broken else event
  let (state, actions) := up.step (← IO.monoMsNow) state event
  let mut loop := { loop with proto := some state }
  let mut todo := actions
  repeat
    match todo with
    | [] => break
    | action :: rest =>
      todo := rest
      match action with
      | .write bytes =>
        match ← write line loop bytes with
        | some l => loop := l
        | none =>
          let some state := loop.proto | break
          let (state, actions) := up.step (← IO.monoMsNow) state .broken
          loop := { loop with proto := some state }
          todo := actions
      | .submit index request =>
        let reply := fun (_ : ReqId) r => tell ctx line false (.proto (.answered index r))
        match loop.protoId with
        | some id => discard <| ctx.submitStream (Stream.tag request id) reply
        | none => reply 0 (.text "the request is not with the system\n" 400)
      | .close => line.transport.hangUp loop.reading ctx.config.linger_ms
  return loop

/-- What the connection is told goes to `Conn` until it is handed over, then to the protocol.
A `101` to the request numbered `seq`, if that request may switch, starts the protocol, which
from then on is told when the server stops. -/
private partial def handleConn {up : Upgrade} (ctx : Ctx up) (line : Line up) (loop : Loop up)
    (e : Conn.Event) : BaseIO (Loop up) := do
  if loop.switched then
    return ← match e with
      | .stop => reactProto ctx line loop .stop
      | _ => pure loop
  let mut loop := loop
  match e with
  | .responded seq r =>
    if r.status == 101 then
      if let (some head, some id) := (loop.conn.upgrading? seq, loop.heads.lookup seq) then
        loop := { loop with proto := some (up.start (← IO.monoMsNow) head r), protoId := some id }
  | .stop => loop ← reactProto ctx line loop .stop
  | _ => pure ()
  react ctx line loop e

private partial def handle {up : Upgrade} (ctx : Ctx up) (line : Line up) (loop : Loop up) :
    Ev → BaseIO (Loop up)
  | .conn e => handleConn ctx line loop e
  | .proto e => reactProto ctx line loop e
  | .read r =>
    let loop := { loop with reading := none }
    if loop.switched then
      reactProto ctx line loop <| match r with
        | some (.ok (some bytes)) => .received bytes
        | some (.ok none) => .ended
        | _ => .broken
    else
      react ctx line loop <| match r with
        | some (.ok (some bytes)) => .received bytes
        | some (.ok none) => .ended
        | _ => .broken
  | .resume => return { loop with resumeSet := false }
  | .sent =>
    let loop := { loop with sentSet := false }
    if loop.switched then reactProto ctx line loop .sent else react ctx line loop .sent
  | .answer seq accept r =>
    react ctx line loop (.answered seq (match ctx.config.compression with
      | some c => c.respond accept r
      | none => r))
  | .alarm => do
    let now ← IO.monoMsNow
    let late := (← writeBy ctx.config.write_ms loop).any (· ≤ now)
    if loop.switched then reactProto ctx line loop (if late then .broken else .tick)
    else
      let loop ← if loop.conn.closed then reactProto ctx line loop .tick else pure loop
      react ctx line loop (if late then .broken else .tick)

/-- Tell the connection `sent` once the last write has ended. -/
private partial def awaitSent {up : Upgrade} (ctx : Ctx up) (line : Line up) (loop : Loop up)
    (writing : Option Nat) : BaseIO (Loop up) := do
  match loop.writing, writing with
  | some (w, _), some _ =>
    discard <| BaseIO.mapTask (t := w.result?) (sync := line.lane.isSome) fun _ =>
      tell ctx line true .sent
  | _, _ => tell ctx line true .sent
  return { loop with sentSet := true }

/-- Start a read of at most `size` bytes. -/
private partial def startRead {up : Upgrade} (ctx : Ctx up) (line : Line up) (loop : Loop up)
    (size : Nat) : BaseIO (Loop up) := do
  match ← (line.transport.recv? size).toBaseIO with
  | .ok r =>
    discard <| BaseIO.mapTask (t := r.result?) (sync := line.lane.isSome) fun res =>
      tell ctx line true (.read res)
    return { loop with reading := some r }
  | .error e =>
    tell ctx line true (.read (some (.error e)))
    return loop

/-- After the events: read if the connection wants bytes and the last write has ended, say when
to be told `alarm`, and once it has closed, leave. A connection handed over reads while it
writes, as its protocol asks. One that closed before it was handed over tells its protocol it
is broken, and leaves once the protocol is done. -/
private partial def settle {up : Upgrade} (ctx : Ctx up) (line : Line up) (loop : Loop up) :
    BaseIO (Loop up) := do
  let mut loop := loop
  if loop.conn.closed && !loop.switched && !loop.abandoned && loop.proto.isSome then
    loop ← reactProto ctx line { loop with abandoned := true } .broken
  let conn := loop.conn
  if conn.closed && loop.proto.all up.closed then
    unless loop.left do
      for (_, id) in loop.heads do ctx.unroute id
      ctx.leave
      line.ended.resolve ()
    line.box.atomically (modify fun b => { b with alarm_ms := none })
    return { loop with left := true }
  let writing ← writeBy ctx.config.write_ms loop
  if let (true, some state) := (loop.switched, loop.proto) then
    if up.wantsInput state && loop.reading.isNone then
      loop ← startRead ctx line loop (up.room state)
    if up.unsent state && !loop.sentSet then
      loop ← awaitSent ctx line loop writing
    let alarm_ms := Conn.earlier (up.wakeAt state) writing
    line.box.atomically (modify fun b => { b with alarm_ms })
    return loop
  if conn.closed then
    let alarm_ms := loop.proto.bind up.wakeAt
    line.box.atomically (modify fun b => { b with alarm_ms })
    return loop
  if conn.wantsInput ctx.conn && loop.reading.isNone then
    if writing.isNone then
      loop ← startRead ctx line loop (conn.room ctx.conn)
    else if !loop.resumeSet then
      if let some (w, _) := loop.writing then
        loop := { loop with resumeSet := true }
        discard <| BaseIO.mapTask (t := w.result?) (sync := line.lane.isSome) fun _ =>
          tell ctx line true .resume
  if conn.unsent && !loop.sentSet then
    loop ← awaitSent ctx line loop writing
  let alarm_ms := Conn.earlier (Conn.earlier (conn.deadline ctx.conn) writing)
    (Conn.earlier (conn.wakeAt ctx.conn) (loop.proto.bind up.wakeAt))
  line.box.atomically (modify fun b => { b with alarm_ms })
  return loop

/-- Handle what the connection has been told, oldest first, until nothing more is. -/
private partial def run {up : Upgrade} (ctx : Ctx up) (line : Line up) : BaseIO Unit := do
  repeat
    let taken ← line.box.atomically do
      modifyGet fun b =>
        if b.events.isEmpty then ([], { b with running := false })
        else (b.events, { b with events := [] })
    if taken.isEmpty then break
    let mut loop ← line.loop.get
    for ev in taken.reverse do loop ← handle ctx line loop ev
    loop ← settle ctx line loop
    line.loop.set loop

end

/-- The server is down, and its lanes end. -/
private def Server.finish {system : System τ} [Hashable τ.Id] (server : Server system) :
    BaseIO Unit := do
  server.down.resolve ()
  for lane in server.lanes do lane.parker.unpark

private def shutDown {system : System τ} [Hashable τ.Id] (server : Server system) :
    Async Unit := do
  try server.listener.close catch _ => pure ()
  let alive ← server.connections.atomically do
    modify fun c => { c with count.stopping := true }
    return (← get).alive.toList
  for (_, c) in alive do c.tell (.conn .stop)

private def awaitConnections {system : System τ} [Hashable τ.Id] (server : Server system) :
    Async Unit := do
  for (_, c) in ← server.connections.atomically (return (← get).alive.toList) do
    discard <| await c.ended.result?

/-- The address a connection comes from, if the socket tells it. -/
private def peerOf (socket : TCP.Socket.Client) : BaseIO (Option Ip.Addr) := do
  match ← socket.getPeerName.toBaseIO with
  | .ok (.v4 a) => return some (.v4 (.ofNat _ (a.addr.octets.foldl (· * 256 + ·.toNat) 0)))
  | .ok (.v6 a) => return some (.v6 (.ofNat _ (a.addr.segments.foldl (· * 65536 + ·.toNat) 0)))
  | .error _ => return none

/-- Every `tick_ms`, pass the deadlines that have passed to the gate, and tell each connection
whose alarm has passed, until the server is down. -/
private def ticker {system : System τ} [Hashable τ.Id] (server : Server system) (tick_ms : Nat)
    (expire : Nat → BaseIO Unit) : IO Unit := do
  repeat
    IO.sleep (max 1 tick_ms).toUInt32
    if ← IO.hasFinished server.down.result? then break
    let now ← IO.monoMsNow
    expire now
    for (_, c) in ← server.connections.atomically (return (← get).alive.toList) do
      if let some t ← c.box.atomically (return (← get).alarm_ms) then
        if t ≤ now then c.tell .alarm

/--
The server's loop, for any runtime behind the gate: `enter` is how a request the gate admitted
enters `system`, and `onOutput` says of each output whether it is a response, which the gate
reads (`Gate.step`'s `answer`), or something else to do. A runtime that ends on an error takes
the server down with it: requests in flight are answered `503`, and `Server.wait` throws.

Which id a request gets, who waits on it and who is answered is `Waiting`, pure and proved: ids
are handed out in order from 0, never twice in one process. A restart starts the system afresh
too, so no id it holds is from before.

An arrival takes the table's lock once: it is given its id, decoded, and the gate decides
(`Gate.admit`); an admitted request is handed to the runtime under the same lock, so that a
refusal by the runtime's inbox (`503`) leaves the gate's state as it was. `decode` runs under the
lock too, since taking it out would cost an arrival a second lock. An answer is encoded on the
worker whose step put it out, and read by the gate under the lock (`Gate.receive`); deadlines are
looked at by the ticker.

With `direct`, no runtime runs: what the gate admitted goes to `direct` once the lock is
released, on the same thread, with how to give the gate an answer.

A read takes the lock as an arrival does, and its gate admits it (`Gate.admit` over `readSig`);
the peek is asked under the lock, so that a refusal by the inbox leaves that gate as it was. The
view's response is made on the task the peek's answer runs on, and read by the gate under the lock
(`Gate.receive`).
-/
private def serveOn (system : System τ) [Hashable τ.Id] (bridge : Bridge σ) (config : ServerConfig)
    (runtimeConfig : Runtime.Config)
    (enter : ReqId × Request → τ.In) (output : τ.Out → σ.Out)
    (other : σ.Out → Async Unit)
    (arrive : Option (Request → IO (Except Response Request)))
    (view : Request → Option (View system)) (upgrade : Option Upgrade)
    (direct : Option (σ.In → (ReqId × Response → BaseIO Unit) → BaseIO Unit) := none) :
    Async (Server system) := do
  let some addr := Std.Net.IPv4Addr.ofString config.host
    | throw (IO.userError s!"lanes: {config.host} is not an IPv4 address")
  let identity ← config.tls.mapM fun tls => do
    return (tls, ← IO.mkRef (← Tls.Identity.load tls.cert tls.key))
  let up := upgrade.getD .none
  let connConfig := config.conn (upgrade.map (·.wants))
  /- The connections that switched protocols, by the id their head entered with. -/
  let routes ← Mutex.new ({} : Std.HashMap ReqId (Response → BaseIO Unit))
  let ops ← Ops.new config.ops
  /- The `Date` header's value, made again when the second changes. -/
  let dates ← IO.mkRef ((0 : Nat), (none : Option String))
  let date : BaseIO (Option String) := do
    let now_s := (← Log.wallMs) / 1000
    let (at_s, last) ← dates.get
    if at_s == now_s && last.isSome then return last
    let made := Conn.httpDate (now_s * 1000)
    dates.set (now_s, made)
    return made
  let gate := config.gate
  let desk ← Mutex.new ({ waiting := Waiting.start 0 } : Desk)
  /- Do what the gate decides on `msg`, but pass nothing on; answer whom it answers. -/
  let decide (now : Nat) (msg : Desk → Gate.Pending × List (Gate.Act σ)) : BaseIO Unit := do
    let calls ← desk.atomically (modifyGet fun d =>
      let (pending, acts) := msg d
      let (d, calls) := Desk.apply { d with pending } (now + gate.requestTimeout_ms) acts
      (calls, d))
    for call in calls do call
  /- The same, for the gate of reads. -/
  let decideRead (now : Nat) (msg : Gate.Pending → Gate.Pending × List (Gate.Act readSig)) :
      BaseIO Unit := do
    let calls ← desk.atomically (modifyGet fun d =>
      let (reads, acts) := msg d.reads
      let (d, calls) := Desk.apply { d with reads } (now + config.reads.requestTimeout_ms) acts
      (calls, d))
    for call in calls do call
  /- Give the gate an answer, or the connection that switched protocols under its id. -/
  let receive (answer : ReqId × Response) : BaseIO Unit := do
    if upgrade.isSome then
      if let some push ← routes.atomically (return (← get)[answer.1]?) then
        return ← push answer.2
    decide (← IO.monoMsNow) (Gate.Pending.receive Gate.acts ·.pending answer)
  let runtime ← match direct with
    | some _ => pure none
    | none => some <$> Runtime.startWith system runtimeConfig fun _ out => do
      let out := output out
      match bridge.encode out with
      | some answer => receive answer
      | none => other out
  let listener ← try
      let listener ← TCP.Socket.Server.mk
      listener.bind (.v4 ⟨addr, config.port⟩)
      listener.listen 1024
      pure listener
    catch e =>
      if let some runtime := runtime then runtime.stop
      throw e
  try listener.noDelay catch _ => pure ()
  let down ← IO.Promise.new
  let lanes ← (List.range config.ioThreads).toArray.mapM fun _ => do
    let lane : Lane := { parker := ← Parker.new, ready := ← Mutex.new #[], done := down }
    discard <| IO.asTask (prio := .dedicated) lane.run
    return lane
  let server : Server system := {
    runtime, listener, desk, connections := ← Mutex.new {}, down
    localPort := (← listener.getSockName).port, lanes, ops, identity }
  let read (v : View system) (answer : ReqId → Response → BaseIO Unit) : BaseIO Unit := do
    let now ← IO.monoMsNow
    let calls ← desk.atomically do
      let d ← modifyGet fun d => (d, Desk.hole)
      let (id, waiting) := d.waiting.wait (answer d.waiting.next)
      let d := { d with waiting }
      let (reads, acts) := Gate.Pending.admit (σ := readSig) config.reads Gate.acts d.reads id (.ok id)
      if acts.any (· matches .forward _) then
        let reply := fun (peek : Option (Peek system v.reads)) => do
          let response := match peek with
            | some peek => v.respond peek
            | none => busy
          decideRead (← IO.monoMsNow) (Gate.Pending.receive Gate.acts · (id, response))
        let asked ← match runtime with
          | some runtime => runtime.tryPeek v.reads (every := v.every) reply
          | none => pure false
        unless asked do
          let (waiter, waiting) := d.waiting.answer id
          set { d with waiting }
          return (waiter.map (· busy)).toList
      let (d', calls) := Desk.apply { d with reads } (now + config.reads.requestTimeout_ms) acts
      set d'
      return calls
    for call in calls do call
  let hand (request : Request) (answer : ReqId → Response → BaseIO Unit) :
      BaseIO (Option ReqId) := do
    let request := bridge.prepare request
    if let some v := view request then
      read v answer
      return none
    let now ← IO.monoMsNow
    let (id, taken, calls, acts) ← desk.atomically do
      -- Taken out of the lock's cell while it is held, so that its tables are updated in place.
      let d ← modifyGet fun d => (d, Desk.hole)
      let (id, waiting) := d.waiting.wait (answer d.waiting.next)
      let d := { d with waiting }
      let (pending, acts) := Gate.Pending.admit gate Gate.acts d.pending id (bridge.decode id request)
      if let some runtime := runtime then
        if acts.any (· matches .forward _) then
          unless ← runtime.tryInput (enter (id, request)) do
            let (waiter, waiting) := d.waiting.answer id
            set { d with waiting }
            return (id, false, (waiter.map (· busy)).toList, [])
      let (d', calls) := Desk.apply { d with pending } (now + gate.requestTimeout_ms) acts
      set d'
      return (id, true, calls, acts)
    for call in calls do call
    if let some run := direct then
      for act in acts do
        if let .forward x := act then run x receive
    return if taken then some id else none
  let arriving ← IO.mkRef (0 : Nat)
  let arrived (request : Request) (answer : Response → BaseIO Unit) : BaseIO Unit :=
    match arrive with
    | none => discard <| hand request fun _ => answer
    | some work => do
      let taken ← arriving.modifyGet fun n =>
        if n < config.arriving_max then (true, n + 1) else (false, n)
      unless taken do return ← answer busy
      discard <| IO.asTask (prio := .dedicated) do
        let done ← (work request).toBaseIO
        arriving.modify (· - 1)
        match done with
        | .ok (.ok request) => discard <| hand request fun _ => answer
        | .ok (.error response) => answer response
        | .error _ => answer (.text "the request could not be prepared\n" 500)
  let probe : BaseIO Ops.Probe := do
    let count ← server.connections.atomically (return (← get).count)
    let (recovered, inbox) ← match runtime with
      | some runtime => pure (← runtime.hasRecovered, ← runtime.depth)
      | none => pure (true, 0)
    return { recovered, stopping := count.stopping, connections := count.count, inbox
             inflight := ← desk.atomically (return (← get).waiting.waiters.size) }
  let adopt (socket : TCP.Socket.Client) : Async Unit := do
    try socket.noDelay catch _ => pure ()
    let some transport ← (match identity with
        | none => pure (some { socket })
        | some (_, current) => do
          match ← (do Tls.Session.accept (← current.get)).toBaseIO with
          | .ok session => pure (some { socket, tls := some (← Mutex.new session) })
          | .error _ => pure none) |
      ops.refused
      socket.close
    let front := ops.front probe (← if config.ops.active then peerOf socket else pure none) arrived
    let next ← server.connections.atomically (return (← get).next)
    let line : Line up := {
      transport, box := ← Mutex.new {}, loop := ← IO.mkRef { conn := { since_ms := ← IO.monoMsNow } }
      ended := ← IO.Promise.new, lane := server.lanes[next % max 1 server.lanes.size]? }
    let admitted ← server.connections.atomically do
      let c ← get
      let (admitted, count) := c.count.admit config.connections_max
      if !admitted then return none
      let id := c.next
      let ctx : Ctx up := {
        config, conn := connConfig, submit := front, submitStream := hand
        route id push := routes.atomically (modify (·.insert id push))
        unroute id := if upgrade.isSome then routes.atomically (modify (·.erase id)) else pure ()
        leave := server.connections.atomically do
          modify fun c => { c with count := c.count.leave, alive := c.alive.erase id }
        date, refused := ops.refusal }
      set { c with count, alive := c.alive.insert id
                     { box := line.box, ended := line.ended, tell := tell ctx line false },
                   next := c.next + 1 }
      return some ctx
    match admitted with
    | none =>
      ops.refused
      socket.close
    | some ctx => tell ctx line false .resume
  let expire (now : Nat) : BaseIO Unit := do
    let due ← desk.atomically do
      return (← get).deadlines.fold (fun due id at_ms => if at_ms ≤ now then id :: due else due) []
    for id in due do
      decide now fun d =>
        let (pending, acts) := Gate.Pending.expire Gate.acts d.pending id
        (pending, .disarm id :: acts)
      decideRead now fun reads =>
        let (reads, acts) := Gate.Pending.expire Gate.acts reads id
        (reads, .disarm id :: acts)
  discard <| IO.asTask (prio := .dedicated) (ticker server config.tick_ms expire)
  background do
    repeat
      match ← (try some <$> listener.accept catch _ => pure none) with
      | some socket => adopt socket
      | none =>
        if (← server.connections.atomically (return (← get).count.stopping)) then break
        Async.sleep 50
  if let some runtime := runtime then
    background do
      if (← runtime.ended).isSome then
        for (_, waiter) in ← desk.atomically (modifyGet fun d =>
            let (all, waiting) := d.waiting.drain
            (all, { d with waiting })) do waiter busy
        shutDown server
        awaitConnections server
        server.finish
  return server

/-- Serve `sys` behind a gate it shares the process with other things: an output of `sys` that
the bridge does not read as a response comes to `onOutput`, and `Server.tryInput` hands `sys` an
input that is no request. -/
def serveFronted (sys : System σ) [Hashable σ.Id] (bridge : Bridge σ) (config : ServerConfig := {})
    (runtimeConfig : Runtime.Config := {})
    (onOutput : σ.Out → Async Unit := fun _ => pure ())
    (arrive : Option (Request → IO (Except Response Request)) := none)
    (view : Request → Option (View sys) := fun _ => none) (upgrade : Option Upgrade := none) :
    Async (Server (admittedFronted sys bridge)) :=
  serveOn (admittedFronted sys bridge) bridge config runtimeConfig .inl id onOutput arrive
    (fun request => (view request).map View.fronted) upgrade

/-- Serve `sys` behind the gate with no runtime. `run` makes the steps of `sys` on an input the
gate admitted, on the task that put the request before the gate, and hands the gate each answer
`sys` would put out. That `run` does what `sys` does is its caller's to show:
`Http.serveHandler` is the caller, for the relay. -/
def serveDirect (sys : System σ) [Hashable σ.Id] (bridge : Bridge σ)
    (run : σ.In → (ReqId × Response → BaseIO Unit) → BaseIO Unit) (config : ServerConfig := {})
    (arrive : Option (Request → IO (Except Response Request)) := none) :
    Async (Server (admittedFronted sys bridge)) :=
  serveOn (admittedFronted sys bridge) bridge config {} .inl id (fun _ => pure ()) arrive
    (fun _ => none) none (some run)

/-- Serve `sys` over HTTP: the gate stands before the runtime, `bridge` turns requests into
inputs and outputs into responses, and the runtime (`Runtime`) runs `sys` as `admitted sys`.
Returns once the server is listening. Each request is answered exactly once by the gate.
`arrive` is work a request needs in IO before it is prepared, done on a task of its own: what it
returns enters as the request, or is the answer and nothing enters. The sign-in (`SignIn.arrive`) is such work.
Requests of one connection may then enter in another order than they were read; their answers
are still written in that order. A request `view` names, once prepared, is a read: it is
answered from the states of the actors it reads and never enters the system (`View`); with none,
every request enters. A request `upgrade` wants may switch to its protocol when the system
answers it `101` (`Http.Upgrade`, WebSockets' `WebSocket.Server.upgrade`); with none, none does. -/
def serve (sys : System σ) [Hashable σ.Id] (bridge : Bridge σ) (config : ServerConfig := {})
    (runtimeConfig : Runtime.Config := {})
    (arrive : Option (Request → IO (Except Response Request)) := none)
    (view : Request → Option (View sys) := fun _ => none) (upgrade : Option Upgrade := none) :
    Async (Server (admitted sys bridge)) :=
  serveOn (admitted sys bridge) bridge config runtimeConfig id id (fun _ => pure ()) arrive
    (fun request => (view request).map View.admitted) upgrade

namespace Server

variable {system : System τ} [Hashable τ.Id]

/-- The port the server listens on: the one picked when `ServerConfig.port` is `0`. -/
def port (server : Server system) : Option UInt16 :=
  some server.localPort

/-- Stop accepting connections and stop the runtime; requests in flight are answered `503`.
Returns once every connection has written what it owes and closed. -/
def stop (server : Server system) : Async Unit := do
  shutDown server
  if let some runtime := server.runtime then runtime.stop
  for (_, waiter) in ← server.desk.atomically (modifyGet fun d =>
      let (all, waiting) := d.waiting.drain
      (all, { d with waiting })) do waiter busy
  awaitConnections server
  server.finish

/-- Read the certificate and key of `ServerConfig.tls` again, for the connections accepted from
now on; those open keep theirs. On an error, which is OpenSSL's reason, the identity is left as
it was. Nothing to do without TLS. -/
def reloadTls (server : Server system) : IO Unit := do
  if let some (tls, current) := server.identity then
    current.set (← Tls.Identity.load tls.cert tls.key)

/-- Readiness answers `503` from now on, while the server goes on serving, so that a load
balancer stops sending it requests before `stop`. -/
def drain (server : Server system) : BaseIO Unit :=
  server.ops.drain

/-- The requests the runtime has taken and the server has not yet answered. -/
def inFlight (server : Server system) : BaseIO Nat :=
  server.desk.atomically (return (← get).waiting.waiters.size)

/-- The events performed, if the runtime was started with `record`. For conformance tests. -/
def trace (server : Server system) : BaseIO (Array (Event τ)) :=
  match server.runtime with
  | some runtime => runtime.trace
  | none => pure #[]

/-- Returns when the server has shut down, and throws if the runtime ended on an error, so that a
`main` that waits here exits with a failure and can be started again. -/
def wait (server : Server system) : Async Unit := do
  discard <| await server.down.result?
  if let some runtime := server.runtime then
    if let some e ← runtime.ended then throw e

/-- Wait for SIGHUP, from `next` on, and at each `reloadTls`, until `hup` is stopped. A reload
that fails is said on stderr, with OpenSSL's reason, and changes nothing. -/
private def reloadOnHangup (server : Server system) (hup : Signal.Waiter) (next : AsyncTask Int) :
    Async Unit := do
  let mut next := next
  repeat
    let some _ ← (try some <$> await next catch _ => pure none) | break
    try server.reloadTls
    catch e => IO.eprintln s!"lanes: the TLS certificate and key were not reloaded: {e}"
    next ← hup.wait

private def awaitStop (server : Server system) (drain_ms : Nat) (listening : IO Unit) :
    Async Unit := do
  if (← awaitStopSignal (discard <| await server.down.result?) listening).isSome then
    return ← server.wait
  let mut phase := Shutdown.Phase.serving
  let mut event := Shutdown.Event.signal (← IO.monoMsNow)
  repeat
    let (next, actions) := Shutdown.step drain_ms phase event
    phase := next
    for a in actions do
      match a with
      | .drain => server.drain
      | .stop => server.stop
    if phase == .stopping then break
    Async.sleep 10
    event := .tick (← IO.monoMsNow) (← server.inFlight)

/-- Wait as `wait` does, and on SIGTERM or SIGINT stop without dropping the requests in flight,
as `Http.Shutdown.step` decides: readiness answers `503` (`drain`) while the runtime's answers to
the requests it has taken go out, until none is in flight or `drain_ms` has passed, then `stop`.
Returns then, so a `main` that ends here exits with status 0. A second signal ends the process at
once (`awaitStopSignal`). A server with TLS also reloads its certificate and key on each SIGHUP
(`reloadTls`). `listening` runs once the signals are caught. -/
def stopOnSignal (server : Server system) (drain_ms : Nat) (listening : IO Unit := pure ()) :
    Async Unit := do
  let hangup ← server.identity.mapM fun _ => Signal.Waiter.mk .sighup true
  if let some hup := hangup then
    let first ← hup.wait
    background (reloadOnHangup server hup first)
  try awaitStop server drain_ms listening
  finally if let some hup := hangup then hup.stop

/-- Hand the system behind the gate an input that is not a request, such as an adapter's answer.
`false` if the runtime's inbox is full, or if the server runs none (`serveDirect`). A request
cannot be handed in this way, so request ids stay the server's. -/
def tryInput {sys : System σ} [Hashable σ.Id] {bridge : Bridge σ}
    (server : Server (admittedFronted sys bridge)) (x : σ.In) : Async Bool :=
  match server.runtime with
  | some runtime => runtime.tryInput (.inr x)
  | none => pure false

end Server

end Lanes.Http
