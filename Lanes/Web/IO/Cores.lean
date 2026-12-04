/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Lib.Net.IO.Channel
public import Lanes.Web.Http.Accept
public import Lanes.Web.Http.Direct
public import Lanes.Web.Http.Offload
public import Lanes.Web.Http.Streaming
public import Lanes.Web.Http.Upgrade
public import Lanes.Web.IO.ServerConfig
public import Lanes.Web.Http.Waiting
public import Lanes.Web.Http.Shutdown
public import Lanes.Web.Auth.OAuth
public import Lanes.Db.Version

/-!
The HTTP server on a loop a core (issue #415), with no task between a request's bytes and its
answer's.

`serveWith` starts threads, each on a CPU of its own, and one more that accepts. A core's
thread has the connections it was given, the gate's state for their requests, and what stands
behind its gate (`Cores.Behind`): for an application whose logic is a handler (`Cores.serveRelay`), a
store it runs calls on (`Cores.Driver`), which holds what the store needs on that thread, for
PostgreSQL its connections (`Lanes/Services/Postgres/IO/Core.lean`); for WebSockets, per-core
connection state and `Http.Hub` (`Lanes/Web/IO/WebSocket.lean`). One loop waits for all of
the thread's sockets (`Lanes/Lib/Net/IO/Loop.lean`). Nothing a request touches leaves its
thread, so no count of a reference to it is atomic and its state is updated in place.

The loop decides nothing (rule 3.9). What a connection's bytes mean, the order of its responses,
its deadlines and when it closes are `Conn.step`'s. Which request waits, which is refused and
which times out are the gate's, on a set of the requests waiting (`Gate.Pending.admit`,
`Gate.Pending.receive`, `Gate.Pending.expire`). What an admitted request
does and what a reply of the store becomes are `Direct.admitted`'s and `Direct.replied`'s, as
`Lanes/Web/Http/DirectSound.lean` models them: a core is one such path, with a gate of its own.
The operators' requests are `Ops.front`'s. Each core has an equal share of the gate's
`maxPending`.

One thread accepts on the one listening socket. Which core a connection goes to, and when it is
refused, are `Acceptor.decide`'s and `Acceptor.settle`'s: the core that holds the fewest, while
the cores hold fewer than `connections_max` between them. The connection reaches its core as
its socket's number, through a pipe the core's loop waits for.

What the threads share is read and written at a core's ticks or by its operators' requests,
never by another request: whether the server stops, the connections given to each core and
closed by it, each core's requests in flight, and the operators' counts (`Ops.part`).

It serves requests in the clear or over TLS: a connection's session is made on its core's
thread. Work in IO a core runs off its thread (`Core.offload`), a request's `arrive` and a store's
calls (`Seat.offload`) among it, waits in one queue for one of `offloadThreads` threads the cores
share, at most `offload_max` calls across the cores, and what it gave comes back to the core
through a pipe of the core's (`Offload`). A request that streams, its pieces and its pulls enter
the core's gate as `Streaming.ask` says, and a stream asks for its next part once the socket has
taken what it wrote (`Streaming.sentDue`). A request that may switch protocols (`Http.Upgrade`) and is answered
`101` gets its protocol's machine as the gate answers, by the id its head entered with
(`Cores.Core.protos`); an output that answers that id goes to the machine from then on. The
connection is handed to it when `Streaming.switches` says, and the machine outlives the socket
until it is done (`Upgrade.closed`).
-/

public section

namespace Lanes.Http

open Lanes.Db

/-- A server that is running on loops. -/
structure Running where
  private mk ::
  private listening : UInt16
  /-- Its cores, a loop each. -/
  cores : Nat
  /-- Why its store's calls run on offload threads (`Http.Cores.offloaded`), if they do. -/
  offloaded : Option String := none
  /-- Readiness answers `503` from now on, while the server goes on serving. -/
  drain : BaseIO Unit
  /-- The requests taken and not yet answered. -/
  inFlight : BaseIO Nat
  /-- The connections each core holds, as the acceptor counts them. -/
  connections : BaseIO (Array Nat)
  /-- The calls of `ServerConfig.offload_max` taken and not yet given back. -/
  offloading : BaseIO Nat
  /-- Stop accepting connections; requests in flight are answered `503`. Returns once every
  connection has written what it owes and closed. -/
  stop : Std.Async.Async Unit
  /-- Returns when the server has shut down, and throws if it ended on an error. -/
  wait : Std.Async.Async Unit
  /-- Read the certificate and key of `ServerConfig.tls` again, for connections accepted from now
  on. On an error, which is OpenSSL's reason, the identity is left as it was. -/
  reloadTls : IO Unit
  private awaitStop : Nat → IO Unit → Std.Async.Async Unit

namespace Running

/-- The port the server listens on: the one picked when `ServerConfig.port` is `0`. -/
def port (r : Running) : UInt16 := r.listening

/-- Wait as `wait` does, and on SIGTERM or SIGINT stop without dropping the requests in flight,
as `Http.Shutdown.step` decides. `listening` runs once the signals are caught. -/
def stopOnSignal (r : Running) (drain_ms : Nat) (listening : IO Unit := pure ()) :
    Std.Async.Async Unit :=
  r.awaitStop drain_ms listening

/-- The same server, which runs `after` once it has stopped. -/
def alsoStop (r : Running) (after : BaseIO Unit) : Running :=
  { r with stop := do r.stop; after, awaitStop := fun n l => do r.awaitStop n l; after }

/-- The same server, its store's calls run on offload threads for `why`. -/
def offloadedFor (r : Running) (why : String) : Running := { r with offloaded := some why }

end Running

namespace Cores

/-- What a store is given of the core it runs on. -/
structure Seat (A : Type) where
  index : Nat
  cores : Nat
  /-- From now on the core tells the store, through `Driver.ready`, when `socket` is readable or
  writable. `false` if the loop did not take it. -/
  watch : UInt32 → BaseIO Bool
  /-- The core forgets `socket` and closes it. -/
  close : UInt32 → BaseIO Unit
  /-- A call's reply, which the core gives the relay and the gate after what it is doing. -/
  reply : Reply A → BaseIO Unit
  /-- A live query's reply (`Driver.watch`), with the version it read at and the spans it read. -/
  watched : Reply (A × Db.Version × List Db.Span) → BaseIO Unit
  /-- The monotonic clock and the wall clock, as the core read them before this turn. -/
  now_ms : BaseIO Nat
  wall_ms : BaseIO Nat
  /-- Run work off the core's thread, told on it what became of it (`Core.offload`). -/
  offload : IO Unit → (Offload.Told Unit → BaseIO Unit) → BaseIO Unit

/-- A store one core runs calls on. It is made on the core's thread and used by no other. -/
structure Driver (Q : Type) where
  /-- Start a call. Its reply is given to `Seat.reply`, now or later. -/
  call : Call Q → BaseIO Unit
  /-- Start a live query (`Program.live`). Its reply is given to `Seat.watched`, now or later.
  `none`: the store serves no live route. -/
  watch : Option (Call Q → BaseIO Unit) := none
  /-- A socket the store had the core watch is readable (1) or writable (2). -/
  ready : UInt32 → UInt64 → BaseIO Unit
  /-- Called at each tick of the core. -/
  tick : BaseIO Unit
  /-- When the store next has something to do without a socket being ready, if it knows. -/
  wakeAt : BaseIO (Option Nat)
  /-- The server stops: the store lets go of what it holds. -/
  stop : BaseIO Unit

/-- How each core gets its store: called on the core's thread. -/
abbrev Backend (Q A : Type) := Seat A → IO (Driver Q)

/-- What whatever stands behind a core's gate is given of the core. -/
structure Place where
  index : Nat
  cores : Nat
  watch : UInt32 → BaseIO Bool
  close : UInt32 → BaseIO Unit
  /-- An answer to a request waiting at this core's gate, given it after what the core is
  doing. -/
  answer : ReqId × Response → BaseIO Unit
  /-- An answer to `id` that did not reach this core: a connection that switched protocols under
  `id` is broken, and a request is answered at its deadline. -/
  lost : ReqId → BaseIO Unit
  now_ms : BaseIO Nat
  wall_ms : BaseIO Nat
  offload : IO Unit → (Offload.Told Unit → BaseIO Unit) → BaseIO Unit

/-- How a relay serves live routes: the live query a request is, as prepared, and the response to
it from its reply; or a response of its own, as the script is. -/
structure Watching (Q A : Type) where
  query : Request → Option (Q ⊕ Response)
  respond : Request → Db.Result (A × Db.Version × List Db.Span) → BaseIO Response

/-- Minimal signature carrying a decoded request value `α` through `Gate.Pending`. -/
abbrev dispatchSig (α : Type) [DecidableEq α] : Signature where
  Id := Unit
  Msg _ := Empty
  In := α
  Out := ReqId × Response

/-- How an HTTP request enters a core's gate: optional pre-processing and decoding to either an
immediate response (`.error`) or a typed request value (`.ok`). -/
structure Dispatch (α : Type) where
  prepare : Request → Request := id
  decode : ReqId → Request → Except Response α

def _root_.Lanes.Http.Bridge.dispatch {σ : Signature} (b : Bridge σ) : Dispatch σ.In where
  prepare := b.prepare
  decode := b.decode

/-- What stands behind a core's gate: a store's driver, router, or WebSocket handler. Made on the
core's thread and used by no other. -/
structure Behind (α : Type) where
  /-- An input the gate admitted. `false`: it was refused, and its request is answered `503`. -/
  forward : α → BaseIO Bool
  ready : UInt32 → UInt64 → BaseIO Unit
  /-- Work of its own, at each turn of the loop: `true` while some is left. -/
  turn : BaseIO Bool
  tick : BaseIO Unit
  /-- When it next has work, on the monotonic clock. -/
  wakeAt : BaseIO (Option Nat)
  stop : BaseIO Unit
  /-- For a request that is a read (`Http.View`, or a live query): what asks for it under its id,
  whose response comes back to the core as an answer to that id. `false`: nothing was asked. -/
  read : Request → Option (ReqId → BaseIO Bool) := fun _ => none

/-- The seat a store's driver is given at `place`: a reply of the store reaches the gate as
`Direct.replied` reads it, and a live query's reply goes to what waits for its id. -/
def Place.seat {Q A : Type} [DecidableEq Q] [DecidableEq A] (place : Place)
    (bridge : Bridge (Relay.sig Q A))
    (waits : IO.Ref (Std.HashMap Nat (Db.Result (A × Db.Version × List Db.Span) → BaseIO Unit))) :
    Seat A where
  index := place.index
  cores := place.cores
  watch := place.watch
  close := place.close
  reply r := match Direct.replied bridge r with
    | some a => place.answer a
    | none => pure ()
  watched r := do
    if let some k ← waits.modifyGet fun m => (m[r.id]?, m.erase r.id) then k r.result
  now_ms := place.now_ms
  wall_ms := place.wall_ms
  offload := place.offload

/-- The relay behind a gate, its calls run by `driver`: what an admitted input does is
`Direct.admitted`'s. -/
def Behind.relay {Q A : Type} [DecidableEq Q] [DecidableEq A] (bridge : Bridge (Relay.sig Q A))
    (place : Place) (driver : Driver Q)
    (waits : IO.Ref (Std.HashMap Nat (Db.Result (A × Db.Version × List Db.Span) → BaseIO Unit)))
    (watching : Option (Watching Q A) := none) : Behind (Relay.sig Q A).In where
  forward x := do
    match Direct.admitted bridge x with
    | .answer a => place.answer a
    | .call c => driver.call c
    | .nothing => pure ()
    return true
  ready := driver.ready
  turn := pure false
  tick := driver.tick
  wakeAt := driver.wakeAt
  stop := driver.stop
  read request := watching.bind fun w => (w.query request).bind fun
    | .inr response => some fun id => do place.answer (id, response); return true
    | .inl q => driver.watch.map fun start id => do
      waits.modify (·.insert id fun result => do place.answer (id, ← w.respond request result))
      start { id, request := q }
      return true

/-- How the acceptor gives one core its connections, and what the two count. -/
structure Feed where
  /-- The writing end of the core's pipe. -/
  pipe : UInt32
  /-- The connections given to the core, which the acceptor alone writes. -/
  dealt : IO.Ref Nat
  /-- The connections the core has closed, which the core alone writes. -/
  left : IO.Ref Nat

/-- The connections the core holds, as `Acceptor.held` counts them. -/
def Feed.held (feed : Feed) : BaseIO Nat := do
  -- Read before `dealt`: a core's closes only grow, and the acceptor counts before it gives.
  let left ← feed.left.get
  return Acceptor.held (← feed.dealt.get) left

/-- A call's work, as an offload thread takes it: run, or skipped with its place given back. -/
structure Job where
  due_ms : Nat
  run : BaseIO Unit
  skip : BaseIO Unit

/-- What the cores of one server share. -/
structure Shared where
  /-- 0 while serving, 1 once the server stops. -/
  phase : IO.Ref Nat
  feeds : Array Feed
  /-- What a new connection's session presents; none in the clear. -/
  identity : Option (IO.Ref Tls.Identity) := none
  inflight : Array (IO.Ref Nat)
  /-- The calls whose work waits for a thread or runs, across the cores: written by the cores
  and the offload threads. -/
  offloaded : IO.Ref Nat
  /-- The calls' work, which the offload threads take in turn. -/
  jobs : Std.CloseableChannel Job

def Shared.sum (refs : Array (IO.Ref Nat)) : BaseIO Nat :=
  refs.foldlM (fun n r => return n + (← r.get)) 0

def Shared.held (shared : Shared) : BaseIO (Array Nat) :=
  shared.feeds.mapM (·.held)

def Shared.probe (shared : Shared) : BaseIO Ops.Probe := do
  return { stopping := (← shared.phase.get) != 0
           connections := (← shared.held).sum
           inflight := ← Shared.sum shared.inflight }

/-- A request of a connection: the connection's socket, which use of that socket it is, the
request's number on it, and which answer it waits for. -/
structure Who where
  socket : UInt32
  use : Nat
  seq : Nat
  kind : Streaming.Kind
  /-- The request the protocol of the head that entered with this id handed on as this index. -/
  proto : Option (ReqId × Nat) := none
  /-- If this answer opened a protocol (`101`), its head id, so a disconnected socket detaches it. -/
  upgrading : Option ReqId := none

structure Line where
  conn : Conn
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

/-- A protocol after `101`: its state, and the socket of its connection. -/
structure Proto (S : Type) where
  state : S
  socket : UInt32
  use : Nat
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
  | lost (id : ReqId)

/-- What one core has. Each reference but `shared`'s is made on the core's thread and never
leaves it. -/
structure Core (α : Type) (up : Upgrade) where
  index : Nat
  config : ServerConfig
  conn : Conn.Config
  gate : GateConfig
  /-- The bounds of the reads, the gate of reads' share of `ServerConfig.reads`. -/
  readGate : GateConfig
  dispatch : Dispatch α
  loop : UInt32
  /-- The reading end of the pipe the acceptor gives this core its connections through. -/
  feed : UInt32
  shared : Shared
  left : IO.Ref Nat
  ops : Ops
  behind : Behind α
  /-- By socket. -/
  slots : IO.Ref (Array Slot)
  /-- Open HTTP sockets currently in `slots`, so `tick` and `halt` scan `O(open)` instead of `O(max_fd)`. -/
  active : IO.Ref (Std.HashSet UInt32)
  /-- By the id its head entered with, of each head answered `101`, until it is done. -/
  protos : IO.Ref (Std.HashMap ReqId (Proto up.State))
  waiting : IO.Ref (Waiting (Response → BaseIO Unit))
  pending : IO.Ref Gate.Pending
  /-- The reads that wait for their peek. -/
  reads : IO.Ref Gate.Pending
  deadlines : IO.Ref (Std.HashMap ReqId Nat)
  held : IO.Ref Nat
  /-- The acceptor gives no more: it closed its end of `feed`, and every socket was read. -/
  feedEnded : IO.Ref Bool
  uses : IO.Ref Nat
  work : IO.Ref (Array Work)
  /-- Sockets left readable by a turn that had read enough of them. -/
  again : IO.Ref (Array UInt32)
  now_ms : IO.Ref Nat
  wall_ms : IO.Ref Nat
  date : IO.Ref (Nat × Option String)
  stopped : IO.Ref Bool
  /-- Work a request needs before it enters, run off the core's thread. -/
  arriving : Option (Request → IO (Except Response Request))
  /-- The calls whose waiters wait, each with what tells it what its work gave, that its
  deadline passed and that the server stopped, and its deadline. None of it leaves the core's
  thread. -/
  calls : IO.Ref (Offload.Pool ((BaseIO Unit × BaseIO Unit × BaseIO Unit) × Nat))
  /-- The calls whose work ended, by number: written by the offload threads. -/
  landed : IO.Ref (Array Nat)
  /-- The ends of the pipe an offload thread wakes the loop through, and how many of the core and
  the jobs still hold them: the last closes them. -/
  wake : UInt32
  waker : UInt32
  holders : IO.Ref Nat

/-- Write `bytes` after what waits. What the socket does not take waits; `none` if it is broken. -/
def push (socket : UInt32) (out : ByteArray) (sent : Nat) (bytes : ByteArray) :
    BaseIO (Option (ByteArray × Nat)) := do
  if sent < out.size then return some (out ++ bytes, sent)
  let n ← Loop.write socket bytes 0
  if n == Loop.broken then return none
  return if n.toNat == bytes.size then some (.empty, 0) else some (bytes, n.toNat)

def flush (socket : UInt32) (out : ByteArray) (sent : Nat) : BaseIO (Option (ByteArray × Nat)) := do
  if out.size ≤ sent then return some (.empty, 0)
  let n ← Loop.write socket out sent.toUSize
  if n == Loop.broken then return none
  let sent := sent + n.toNat
  return if sent == out.size then some (.empty, 0) else some (out, sent)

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
    core.shared.inflight[core.index].set (← core.waiting.get).waiters.size

/-- Do what the gate decided. `true` if what stands behind the gate refused an input. -/
def perform (core : Core α up) (acts : List (Gate.Act (dispatchSig α))) : BaseIO Bool := do
  let mut refused := false
  for act in acts do
    match act with
    | .respond id response =>
      if let some waiter ← core.waiting.modifyGet (·.answer id) then waiter response
    | .forward x => refused := refused || !(← core.behind.forward x)
    | .arm id =>
      let due := (← core.now_ms.get) + core.gate.requestTimeout_ms
      core.deadlines.modify (·.insert id due)
    | .disarm id => core.deadlines.modify (·.erase id)
  core.publish
  return refused

abbrev readSig : Signature := dispatchSig ReqId

/-- Do what the gate of reads decided; `ask` asks for the read it forwards. -/
def performRead (core : Core α up) (ask : ReqId → BaseIO Bool) (acts : List (Gate.Act readSig)) :
    BaseIO Unit := do
  for act in acts do
    match act with
    | .respond id response =>
      if let some waiter ← core.waiting.modifyGet (·.answer id) then waiter response
    | .forward id => unless ← ask id do core.todo (.gate (id, busy))
    | .arm id =>
      let due := (← core.now_ms.get) + core.readGate.requestTimeout_ms
      core.deadlines.modify (·.insert id due)
    | .disarm id => core.deadlines.modify (·.erase id)
  core.publish

/-- A read enters the gate of reads with an id from the same table as every request. -/
def read (core : Core α up) (ask : ReqId → BaseIO Bool) (answer : Response → BaseIO Unit) :
    BaseIO Unit := do
  let id ← core.waiting.modifyGet (·.wait answer)
  let acts ← core.reads.modifyGet fun reads =>
    let (reads, acts) := Gate.Pending.admit (σ := readSig) core.readGate Gate.acts reads id (.ok id)
    (acts, reads)
  core.performRead ask acts

/-- Hand an already-prepared `request` to the gate, with what waits for its answer, which is given
the id it entered with: that id. -/
def enterPrepared (core : Core α up) (request : Request) (answer : ReqId → Response → BaseIO Unit) :
    BaseIO ReqId := do
  let id ← core.waiting.modifyGet fun w => w.wait (answer w.next)
  let acts ← core.pending.modifyGet fun pending =>
    let (pending, acts) :=
      Gate.Pending.admit (σ := dispatchSig α) core.gate Gate.acts pending id (core.dispatch.decode id request)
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

/-! ## A connection of a client -/

/-- Hand the system a request of the protocol of the head that entered with `id`, tagged with
that id; its answer is told the protocol as `index`'s. -/
def protoSubmit (core : Core α up) (id : ReqId) (index : Nat) (request : Request) : BaseIO Unit := do
  let who : Who :=
    { socket := 0, use := 0, seq := 0, kind := .whole, proto := some (id, index) }
  discard <| core.enter { Stream.tag request id with arrived_ms := ← core.wall_ms.get } fun response =>
    core.todo (.answer who response)

/-- Tell the protocol `event` with no socket to write to: of what it answers only its requests
are done. One whose socket has closed goes once it is done. -/
def protoAlone (core : Core α up) (id : ReqId) (event : Upgrade.Event) : BaseIO Unit := do
  let some p := (← core.protos.get)[id]? | return
  let (state, actions) := up.step (← core.now_ms.get) p.state event
  let broken := p.broken || event matches .broken
  if p.gone && up.closed state then core.protos.modify (·.erase id)
  else core.protos.modify (·.insert id { p with state, broken })
  for action in actions do
    match action with
    | .submit index request => core.protoSubmit id index request
    | .write _ | .close => pure ()

/-- The socket of a switched connection broke: the protocol is told, and the connection closes
with nothing more to write. -/
def protoBroken (core : Core α up) (line : Line) : BaseIO Line := do
  if let some id := line.proto then core.protoAlone id .broken
  return { line with out := .empty, sent := 0, waiting_ms := 0,
                     readable := line.hungUp && !line.ended, closing := true }

/-- Tell the connection's protocol `event`, and do what it answers: its bytes are written and its
requests go to the gate. -/
def protoOnce (core : Core α up) (socket : UInt32) (line : Line) (event : Upgrade.Event) :
    BaseIO Line := do
  let some id := line.proto | return line
  let some p := (← core.protos.get)[id]? | return line
  let now ← core.now_ms.get
  let (state, actions) := up.step now p.state event
  core.protos.modify (·.insert id { p with state })
  let mut bytes := ByteArray.empty
  let mut closing := line.closing || up.closed state
  for action in actions do
    match action with
    | .write b => bytes := if bytes.isEmpty then b else bytes ++ b
    | .submit index request => core.protoSubmit id index request
    | .close => closing := true
  let line := { line with closing }
  if bytes.isEmpty then return line
  let some sealed ← Channel.encrypt line.tls bytes | return ← core.protoBroken line
  match ← push socket line.out line.sent sealed with
  | some (out, sent) =>
    let waiting_ms := if out.size ≤ sent then 0 else if line.waiting_ms == 0 then now else line.waiting_ms
    return { line with out, sent, waiting_ms }
  | none => core.protoBroken line

/-- Whether the connection's protocol is in a state `f` holds of. -/
def protoIs (core : Core α up) (line : Line) (f : up.State → Bool) : BaseIO Bool := do
  let some id := line.proto | return false
  return (← core.protos.get)[id]?.any (f ·.state)

/-- `protoOnce`, then, once the connection is handed over, `sent` while the socket has taken
every byte written and the protocol waits for it: a socket that took every byte reports no
readiness to write. -/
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

def broke (core : Core α up) (line : Line) : BaseIO Line := do
  if line.switched then return ← core.protoBroken line
  let ⟨conn, use, front, tls, farewell, _, _, _, _, hungUp, ended, _, _, heads, _, proto⟩ := line
  let (conn, actions) := Conn.step core.conn (← core.now_ms.get) conn .broken
  for action in actions do
    match Streaming.ask heads action with
    | .notify request =>
      discard <| core.enter { OAuth.strip request with arrived_ms := ← core.wall_ms.get } fun _ => pure ()
    | .front .. | .enter .. | .write _ | .close => pure ()
  return { conn, use, front, tls, farewell, readable := hungUp && !ended, hungUp, ended, closing := true, proto }

/-- Tell the connection `event` and do what `Streaming.ask` says of each action it answers: its
requests go to its front, a stream's head and its pieces and pulls to the gate, and its bytes
are written. -/
def step (core : Core α up) (socket : UInt32) (line : Line) (event : Conn.Event) : BaseIO Line := do
  let ⟨conn, use, front, tls, farewell, out, sent, waiting_ms, readable, hungUp, ended, closing, lingerUntil_ms, heads, _, proto⟩ := line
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
  for action in actions do
    if let some (_, _, rest) := Streaming.switches up.wants action then
      switchTo := some rest
      continue
    match Streaming.ask heads action with
    | .front seq request =>
      let who : Who := { socket, use, seq, kind := .whole }
      front { request with arrived_ms := ← core.wall_ms.get } fun response =>
        core.todo (.answer who response)
    | .enter seq kind request =>
      let request := { OAuth.strip request with arrived_ms := ← core.wall_ms.get }
      let who : Who := { socket, use, seq, kind }
      let answered ← match kind, core.config.pulled with
        | .pull _, some ask => ask request
        | .pull _, none | .whole, _ | .head, _ | .piece _, _ => pure none
      if let some response := answered then
        core.todo (.answer who response)
        continue
      let wants := kind == .head && up.wants request
      -- The protocol starts as the gate answers, so an output of the same step reaches it.
      let id ← core.enterAs request fun id response => do
        let mut who := who
        if wants && response.status == 101 then
          core.protos.modify (·.insert id { state := up.start (← core.now_ms.get) request response, socket, use })
          who := { who with upgrading := some id }
        core.todo (.answer who response)
      heads := heads.after conn.written id (.enter seq kind request)
      if wants then proto := some id
    | .notify request =>
      discard <| core.enter { OAuth.strip request with arrived_ms := ← core.wall_ms.get } fun _ => pure ()
    | .write b => bytes := if bytes.isEmpty then b else bytes ++ b
    | .close => closing := true
  let line : Line ← if bytes.isEmpty then
      pure { conn, use, front, tls, farewell, out, sent, waiting_ms, readable, hungUp, ended, closing, lingerUntil_ms, heads, proto }
    else match ← Channel.encrypt tls bytes with
      | none => core.broke { conn, use, front, tls, farewell, hungUp, ended, proto }
      | some sealed =>
        match ← push socket out sent sealed with
        | some (out, sent) =>
          let waiting_ms := if out.size ≤ sent then 0 else if waiting_ms == 0 then now else waiting_ms
          pure { conn, use, front, tls, farewell, out, sent, waiting_ms, readable, hungUp, ended, closing, lingerUntil_ms, heads, proto }
        | none => core.broke { conn, use, front, tls, farewell, hungUp, ended, proto }
  match switchTo with
  | some rest => if line.closing then return line else core.adopt socket line rest
  | none => return line

/-- `step`, then `sent` while `Streaming.sentDue` says: a stream asks for its next part only once
the socket has taken what it wrote. -/
def react (core : Core α up) (socket : UInt32) (line : Line) (event : Conn.Event) : BaseIO Line := do
  let mut line ← core.step socket line event
  for _ in [0:Streaming.sentRounds] do
    if Streaming.sentDue line.conn.unsent line.out.size line.sent then
      line ← core.step socket line .sent
  return line

/-- Write what the session has to send of its own: its handshake, an alert, its end. -/
def emit (core : Core α up) (socket : UInt32) (line : Line) (bytes : ByteArray) : BaseIO Line := do
  if bytes.isEmpty then return line
  match ← push socket line.out line.sent bytes with
  | some (out, sent) =>
    let now ← core.now_ms.get
    let waiting_ms := if out.size ≤ sent then 0 else if line.waiting_ms == 0 then now else line.waiting_ms
    return { line with out, sent, waiting_ms }
  | none => core.broke line

/-- Read while the connection wants bytes, the socket has some and takes what is written. A
connection that lingers reads and drops. -/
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
      core.again.modify (·.push socket)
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

/-- The socket of the protocol of the head that entered with `id` has closed: a protocol that is
done goes, and one that is not is told the socket broke, if it was not, and stays until it is. -/
def detach (core : Core α up) (id : ReqId) : BaseIO Unit := do
  let some p := (← core.protos.get)[id]? | return
  if up.closed p.state then core.protos.modify (·.erase id)
  else
    core.protos.modify (·.insert id { p with gone := true })
    unless p.broken do core.protoAlone id .broken

def leave (core : Core α up) (socket : UInt32) (proto : Option ReqId := none) : BaseIO Unit := do
  core.active.modify (·.erase socket)
  if let some id := proto then core.detach id
  Loop.close socket
  core.held.modify (· - 1)
  core.left.modify (· + 1)

/-- What `Channel.settle` decides for the connection. -/
def settling (line : Line) : Channel.Settle :=
  Channel.settle line.closing (line.sent < line.out.size) line.ended line.tls.isSome line.farewell
    line.lingerUntil_ms.isSome

/-- Keep the connection, or end it once what it wrote is sent, over TLS with the session's end:
the socket closes when the client has sent its end, or `linger_ms` later. -/
def settle (core : Core α up) (socket : UInt32) (line : Line) : BaseIO Unit := do
  let line : Line ← match settling line with
    | .farewell => core.emit socket { line with farewell := true } (← Channel.farewell line.tls)
    | .keep | .leave | .linger | .wait => pure line
  match settling line with
  | .keep | .wait | .farewell => put core.slots socket (.http line)
  | .leave => core.leave socket line.proto
  | .linger =>
    Loop.shutdown socket
    let until_ms := (← core.now_ms.get) + core.config.linger_ms
    let line ← core.pump socket { line with lingerUntil_ms := some until_ms }
    if line.ended then core.leave socket line.proto else put core.slots socket (.http line)

def httpReady (core : Core α up) (socket : UInt32) (line : Line) (flags : UInt64) : BaseIO Unit := do
  let mut line := line
  if flags &&& 2 != 0 && line.sent < line.out.size then
    match ← flush socket line.out line.sent with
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

/-- Tell the protocol of the head that entered with `id` `event`: on its connection while its
socket is open, else with none. -/
def protoEvent (core : Core α up) (id : ReqId) (event : Upgrade.Event) : BaseIO Unit := do
  let some p := (← core.protos.get)[id]? | return
  if p.gone then return ← core.protoAlone id event
  match ← take core.slots p.socket with
  | .http line =>
    if line.use != p.use || line.proto != some id || line.lingerUntil_ms.isSome then
      put core.slots p.socket (.http line)
      core.protoAlone id event
    else core.settle p.socket (← core.pump p.socket (← core.protoStep p.socket line event))
  | .store =>
    put core.slots p.socket .store
    core.protoAlone id event
  | .free => core.protoAlone id event

def answer (core : Core α up) (who : Who) (response : Response) : BaseIO Unit := do
  if let some (id, index) := who.proto then return ← core.protoEvent id (.answered index response)
  match ← take core.slots who.socket with
  | .http line =>
    if line.use != who.use then
      put core.slots who.socket (.http line)
      if let some id := who.upgrading then core.detach id
      return
    let line ← core.react who.socket line (who.kind.event who.seq response)
    core.settle who.socket (← core.pump who.socket line)
  | .store =>
    put core.slots who.socket .store
    if let some id := who.upgrading then core.detach id
  | .free =>
    if let some id := who.upgrading then core.detach id

def probe (core : Core α up) : BaseIO Ops.Probe :=
  core.shared.probe

/-- The answer to a request whose work in IO threw. -/
def unprepared : Response := .text "the request could not be prepared\n" 500

/-- Let go of the wake pipe: the last of the core and the jobs closes it. -/
def release (holders : IO.Ref Nat) (wake waker : UInt32) : BaseIO Unit := do
  if ← holders.modifyGet fun n => (n == 1, n - 1) then
    Loop.close wake
    Loop.close waker

/-- Run `work` off the core's thread, on an offload thread, while fewer than `offload_max` calls
wait or run across the cores; `tell` is told, on the core's thread, what became of it, once
(`Offload.Told`): one more call, and one after the stop, is told `refused`. The job is given the
work, a reference for its outcome, the call's number and the wake pipe, and none of the core's
state: what a thread can reach Lean no longer updates in place. -/
def offloadWith {β : Type} (shared : Shared) (max timeout_ms : Nat) (stopped : IO.Ref Bool)
    (now_ms : IO.Ref Nat) (calls : IO.Ref (Offload.Pool ((BaseIO Unit × BaseIO Unit × BaseIO Unit) × Nat)))
    (landed : IO.Ref (Array Nat)) (wake waker : UInt32) (holders : IO.Ref Nat) (work : IO β)
    (tell : Offload.Told β → BaseIO Unit) : BaseIO Unit := do
  let stopped ← stopped.get
  let taken ← shared.offloaded.modifyGet fun n =>
    match Offload.take stopped max n with
    | some n => (true, n)
    | none => (false, n)
  unless taken do return ← tell .refused
  let due_ms := (← now_ms.get) + timeout_ms
  let outcome ← IO.mkRef (Offload.Outcome.failed : Offload.Outcome β)
  let landedTell : BaseIO Unit := do tell (← outcome.get).told
  let (id, pool) := Offload.start ((landedTell, tell .expired, tell .stopped), due_ms) (← calls.get)
  calls.set pool
  holders.modify (· + 1)
  let offloaded := shared.offloaded
  let job : Job := {
    due_ms
    run := do
      outcome.set (Offload.outcome (← work.toBaseIO))
      landed.modify (·.push id)
      -- Given back before the wake, so a request the result's answer lets the client send finds
      -- the place free.
      offloaded.modify (· - 1)
      discard <| Loop.give waker 0
      release holders wake waker
    skip := do
      offloaded.modify (· - 1)
      release holders wake waker }
  unless ← shared.jobs.trySend job do
    job.skip
    let (_, pool) := Offload.finish id (← calls.get)
    calls.set pool
    tell .refused

def offload {β : Type} (core : Core α up) : IO β → (Offload.Told β → BaseIO Unit) → BaseIO Unit :=
  offloadWith core.shared core.config.offload_max core.gate.requestTimeout_ms core.stopped
    core.now_ms core.calls core.landed core.wake core.waker core.holders

/-- A request whose `arrive` is work in IO enters, is answered or refused as `Offload.classify`
says of what its work was told. -/
def submit (core : Core α up) (request : Request) (answer : Response → BaseIO Unit) :
    BaseIO Unit :=
  let request := OAuth.strip request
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

/-- Take the connections the acceptor gave. One that comes once the server stops is closed. -/
def fed (core : Core α up) : BaseIO Unit := do
  let submit : Request → (Response → BaseIO Unit) → BaseIO Unit := core.submit
  repeat
    let socket ← Loop.receive core.feed
    if socket == Loop.ended then core.feedEnded.set true
    if socket == Loop.failed || socket == Loop.ended then break
    core.held.modify (· + 1)
    if (← core.stopped.get) || !(← Loop.add core.loop socket) then
      core.leave socket
    else
      core.active.modify (·.insert socket)
      let peer ← if core.config.ops.active then peerOf <$> Loop.peer socket else pure none
      let use ← core.uses.modifyGet fun n => (n, n + 1)
      let line : Line :=
        { conn := { since_ms := ← core.now_ms.get }, use, front := core.ops.front core.probe peer submit }
      match core.shared.identity with
      | none => core.settle socket (← core.pump socket line)
      | some identity =>
        match ← (Tls.Session.accept (← identity.get)).toBaseIO with
        | .ok session => core.settle socket (← core.pump socket { line with tls := some session })
        | .error _ => core.leave socket

/-! ## The gate and the relay -/

/-- A request enters the gate, or the gate of reads if it is a read, prepared once. -/
def arrive (core : Core α up) (request : Request) (answer : Response → BaseIO Unit) :
    BaseIO Unit :=
  let request := core.dispatch.prepare request
  match core.behind.read request with
  | some ask => core.read ask answer
  | none => discard <| core.enterPrepared request fun _ => answer

def lost (core : Core α up) (id : ReqId) : BaseIO Unit := do
  if (← core.protos.get).contains id then core.protoEvent id .broken

/-- An output that answers the id of a head answered `101` goes to its protocol: the gate takes
no answer to an id it has answered. -/
def received (core : Core α up) (answer : ReqId × Response) : BaseIO Unit := do
  if (← core.protos.get).contains answer.1 then return ← core.protoEvent answer.1 (.pushed answer.2)
  if (← core.reads.get).contains answer.1 then
    let acts ← core.reads.modifyGet fun reads =>
      let (reads, acts) := Gate.Pending.receive (σ := readSig) Gate.acts reads answer
      (acts, reads)
    return ← core.performRead (fun _ => pure true) acts
  let acts ← core.pending.modifyGet fun pending =>
    let (pending, acts) := Gate.Pending.receive (σ := dispatchSig α) Gate.acts pending answer
    (acts, pending)
  discard <| core.perform acts

def expire (core : Core α up) (id : ReqId) : BaseIO Unit := do
  if (← core.reads.get).contains id then
    let acts ← core.reads.modifyGet fun reads =>
      let (reads, acts) := Gate.Pending.expire (σ := readSig) Gate.acts reads id
      (acts, reads)
    return ← core.performRead (fun _ => pure true) (.disarm id :: acts)
  let acts ← core.pending.modifyGet fun pending =>
    let (pending, acts) := Gate.Pending.expire (σ := dispatchSig α) Gate.acts pending id
    (acts, pending)
  discard <| core.perform (.disarm id :: acts)

/-! ## The loop -/

/-- Tell each call's waiter, if it still waits, what its work gave. -/
def land (core : Core α up) : BaseIO Unit := do
  let landed ← core.landed.modifyGet fun l => (l, #[])
  for id in landed do
    let (waiter, calls) := Offload.finish id (← core.calls.get)
    core.calls.set calls
    if let some ((told, _, _), _) := waiter then told

/-- Tell each call's waiter whose deadline has passed; its call's result is dropped when it
comes. -/
def expireCalls (core : Core α up) : BaseIO Unit := do
  for id in Offload.overdue (← core.now_ms.get) (← core.calls.get) do
    let (waiter, calls) := Offload.finish id (← core.calls.get)
    core.calls.set calls
    if let some ((_, expired, _), _) := waiter then expired

def drain (core : Core α up) : BaseIO Unit := do
  core.land
  repeat
    let work ← core.work.modifyGet fun w => (w, #[])
    if work.isEmpty then break
    for w in work do
      match w with
      | .arrive request answer => core.arrive request answer
      | .answer who response => core.answer who response
      | .gate a => core.received a
      | .lost id => core.lost id

def ready (core : Core α up) (socket : UInt32) (flags : UInt64) : BaseIO Unit := do
  if socket == core.feed then return ← core.fed
  if socket == core.wake then
    repeat
      let got ← Loop.receive core.wake
      if got == Loop.failed || got == Loop.ended then break
    return
  match ← take core.slots socket with
  | .http line => core.httpReady socket line flags
  | .store =>
    put core.slots socket .store
    core.behind.ready socket flags
  | .free => pure ()

/-- The server stops: every request in flight answered `503`, and every connection told, which
then writes what it owes and closes. -/
def halt (core : Core α up) : BaseIO Unit := do
  core.stopped.set true
  let (waiting, calls) := Offload.drop (← core.calls.get)
  core.calls.set calls
  for ((_, _, stopped), _) in waiting do stopped
  let waiters ← core.waiting.modifyGet (·.drain)
  core.pending.set {}
  core.reads.set {}
  core.deadlines.set {}
  for (_, waiter) in waiters do waiter busy
  core.publish
  core.behind.stop
  for socket in (← core.active.get).toList do
    match ← take core.slots socket with
    | .http line =>
      let line ← if line.switched then core.protoStep socket line .stop
        else core.react socket (← core.protoOnce socket line .stop) .stop
      core.settle socket (← core.pump socket line)
    | .store => put core.slots socket .store
    | .free => pure ()
  for (id, p) in (← core.protos.get).toList do
    if p.gone then core.protoAlone id .stop

/-- Tell each connection whose deadline has passed, end those whose client does not take what
is written or sends no end, and tell the gate each request whose deadline has passed. -/
def tick (core : Core α up) : BaseIO Unit := do
  let now ← core.now_ms.get
  if (← core.shared.phase.get) != 0 && !(← core.stopped.get) then core.halt
  core.expireCalls
  for socket in (← core.active.get).toList do
    match ← take core.slots socket with
    | .http line =>
      if line.lingerUntil_ms.any (· ≤ now) then core.leave socket line.proto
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
  let due := (← core.deadlines.get).fold (init := [])
    fun due id at_ms => if at_ms ≤ now then id :: due else due
  for id in due do core.expire id
  unless ← core.stopped.get do core.behind.tick

def clock (core : Core α up) : BaseIO Unit := do
  core.now_ms.set (← IO.monoMsNow)
  let wall ← Log.wallMs
  core.wall_ms.set wall
  if (← core.date.get).1 != wall / 1000 then
    core.date.set (wall / 1000, Conn.httpDate (wall / 1000 * 1000))

/-- Wait for the core's sockets and do what each one's readiness asks, until the server has
stopped, the acceptor gives no more and the core's last connection has closed. -/
def run (core : Core α up) : BaseIO Unit := do
  let mut events := ByteArray.emptyWithCapacity 2048
  let mut tickAt := 0
  let mut busy := false
  repeat
    let again ← core.again.modifyGet fun a => (a, #[])
    let now ← core.now_ms.get
    let wakeAt := ((← core.behind.wakeAt).getD tickAt)
    let wait := if again.isEmpty && !busy then min (wakeAt - now) (tickAt - now) else 0
    events ← Loop.wait core.loop events wait.toUInt32
    core.clock
    for socket in again do
      core.ready socket 1
      core.drain
    for i in [0:events.size / 8] do
      let event := Loop.event events i.toUSize
      core.ready (event >>> 8).toUInt32 (event &&& 7)
      core.drain
    busy ← core.behind.turn
    core.drain
    let now ← core.now_ms.get
    if tickAt ≤ now || (← core.behind.wakeAt).any (· ≤ now) then
      core.tick
      core.drain
      tickAt := now + core.config.tick_ms
    if (← core.stopped.get) && (← core.feedEnded.get) && (← core.held.get) == 0
        then break

end Core

/-- The cores of a server on loops: `ServerConfig.cores`, or when that is `0` as many as the
process has CPUs. -/
def count (config : ServerConfig) : BaseIO Nat := do
  if config.cores != 0 then return config.cores
  return (← Loop.cpus).toNat

/-- The id the requests of core `index` start from: a request's core is its id's quotient by
it (`coreOf`). -/
def idSpan : Nat := 2 ^ 48

def coreOf (id : ReqId) : Nat := id / idSpan

/-- A core, made on its thread: its loop, which waits for its feed and its wake pipe, and what
stands behind its gate, which `make` makes. -/
def start {α : Type} [DecidableEq α] (index cores : Nat) (config : ServerConfig) (dispatch : Dispatch α)
    (upgrade : Option Upgrade) (make : Place → IO (Behind α)) (shared : Shared) (root : Ops)
    (feed : UInt32) (left : IO.Ref Nat) (arrive : Option (Request → IO (Except Response Request)))
    (wake waker : UInt32) (holders : IO.Ref Nat) : IO (Core α (upgrade.getD .none)) := do
  discard <| Loop.pin index.toUInt32
  let loop ← Loop.new
  if loop == Loop.failed then throw (IO.userError s!"lanes: core {index} has no loop")
  try
    unless ← Loop.add loop feed do throw (IO.userError s!"lanes: core {index} has no feed")
    unless ← Loop.add loop wake do throw (IO.userError s!"lanes: core {index} has no wake pipe")
    let slots ← IO.mkRef #[]
    let work ← IO.mkRef #[]
    let now_ms ← IO.mkRef (← IO.monoMsNow)
    let wall_ms ← IO.mkRef (← Log.wallMs)
    let stopped ← IO.mkRef false
    let calls ← IO.mkRef {}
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
      lost := fun id => work.modify (·.push (.lost id))
      now_ms := now_ms.get, wall_ms := wall_ms.get
      offload := Core.offloadWith shared config.offload_max config.gate.requestTimeout_ms stopped
        now_ms calls landed wake waker holders }
    let core : Core α (upgrade.getD .none) := {
      index, config, dispatch, loop, feed, shared, left, slots, work, now_ms, wall_ms
      active := ← IO.mkRef {}, protos := ← IO.mkRef {}
      conn := config.conn (upgrade.map (·.wants))
      gate := { config.gate with maxPending := max 1 (config.gate.maxPending / cores) }
      readGate := { config.reads with maxPending := max 1 (config.reads.maxPending / cores) }
      ops := ← root.part, behind := ← make place
      waiting := ← IO.mkRef (Waiting.start (index * idSpan)), pending := ← IO.mkRef {}, reads := ← IO.mkRef {}
      deadlines := ← IO.mkRef {}, held := ← IO.mkRef 0, feedEnded := ← IO.mkRef false
      uses := ← IO.mkRef 0, again := ← IO.mkRef #[], date := ← IO.mkRef (0, none)
      stopped, arriving := arrive, calls, landed, wake, waker, holders }
    core.clock
    return core
  catch e =>
    Loop.close loop
    throw e

/-- One core's whole life. `started` is told once the core waits for its feed, or why it does
not. -/
def thread {α : Type} [DecidableEq α] (index cores : Nat) (config : ServerConfig) (dispatch : Dispatch α)
    (up : Option Upgrade) (make : Place → IO (Behind α)) (shared : Shared) (root : Ops) (feed : UInt32)
    (left : IO.Ref Nat) (arrive : Option (Request → IO (Except Response Request)))
    (wake waker : UInt32) (holders : IO.Ref Nat) (started : IO.Promise (Option IO.Error)) :
    BaseIO Unit := do
  match ← (start index cores config dispatch up make shared root feed left arrive wake waker holders).toBaseIO with
  | .ok core =>
    started.resolve none
    core.run
    Loop.close core.loop
  | .error e => started.resolve (some e)
  Core.release holders wake waker
  Loop.close feed

/-- An offload thread: it takes each job in turn and runs its work, or skips it after the stop
or past its deadline, as `Offload.runs` says, until the jobs are closed. -/
def worker (shared : Shared) : BaseIO Unit := do
  repeat
    let some job ← shared.jobs.sync.recv | break
    let waits := (← IO.monoMsNow) < job.due_ms
    if Offload.runs ((← shared.phase.get) != 0) waits then job.run else job.skip

/-- Close the jobs once every core has ended: each offload thread skips what is left, as the
server has stopped, and ends once the work it runs ends, which the stop does not wait for. -/
def close (shared : Shared) : BaseIO Unit :=
  discard <| shared.jobs.close.toBaseIO

end Cores

/-- The thread that accepts for `cores` cores. -/
structure Acceptor (cores : Nat) where
  loop : UInt32
  listener : UInt32
  connections_max : Nat
  tick_ms : Nat
  feeds : Vector Cores.Feed cores
  phase : IO.Ref Nat
  ops : Ops
  /-- When a failed accept was last logged. -/
  logged_ms : IO.Ref (Option Nat)
  log : Log.Logger := {}
  /-- Connections accepted in one wake, at most. -/
  accepts_max : Nat := 256

namespace Acceptor

variable {cores : Nat}

def unacceptedLog_ms : Nat := 10000

def accept (a : Acceptor cores) : BaseIO Accepted := do
  let socket ← Loop.accept a.listener
  return if socket == Loop.failed then .none
    else if socket == Loop.unaccepted then .failed
    else .socket socket

def enter (a : Acceptor cores) (socket : UInt32) : BaseIO Unit := do
  let held ← a.feeds.mapM (·.held)
  match decide a.connections_max held.toList with
  | .refuse =>
    a.ops.refused
    Loop.close socket
  | .hand core =>
    let feed := a.feeds[(core.cast (by simp) : Fin cores)]
    let dealt := offered (← feed.dealt.get)
    feed.dealt.set dealt
    let settled := settle dealt (← Loop.give feed.pipe socket)
    if settled.refuse then
      feed.dealt.set settled.dealt
      a.ops.refused
      Loop.close socket

/-- Accept what waits, at most `accepts_max` connections: whether more may wait. -/
def wake (a : Acceptor cores) : BaseIO Bool := do
  for _ in [0:a.accepts_max] do
    match next (← a.accept) with
    | .place socket => a.enter socket
    | .sleep => return false
    | .report =>
      a.ops.unaccepted
      let now_ms ← IO.monoMsNow
      if logs unacceptedLog_ms (← a.logged_ms.get) now_ms then
        a.logged_ms.set (some now_ms)
        a.log.log .error "the system could not give the server a connection"
      return false
  return true

/-- Accept at each wake, at most `tick_ms` apart, until the server stops, which is looked at
before each wake's `accepts_max` connections. Then no connection is taken, and each core finds
the end of its feed behind what it was given. -/
def run (a : Acceptor cores) : BaseIO Unit := do
  let mut events := ByteArray.emptyWithCapacity 2048
  let mut more := false
  repeat
    events ← Loop.wait a.loop events (if more then 0 else a.tick_ms.toUInt32)
    if (← a.phase.get) != 0 then break
    more ← a.wake
  Loop.close a.listener
  for feed in a.feeds do Loop.close feed.pipe
  Loop.close a.loop

end Acceptor

/-- Serve on loops, a core each, what `setup` puts behind each core's gate. `setup` is given
each core's wake, before any core starts, and makes what stands behind a core's gate on that
core's thread. Returns once every core has started and the port is listened on, and throws if a
core could not start. -/
def serveDispatch {α : Type} [DecidableEq α] (dispatch : Cores.Dispatch α)
    (setup : Array (BaseIO Unit) → IO (Cores.Place → IO (Cores.Behind α)))
    (config : ServerConfig := {}) (upgrade : Option Upgrade := none) : IO Running := do
  let some (.v4 address) := Ip.parse config.host
    | throw (IO.userError s!"lanes: {config.host} is not an IPv4 address")
  let identity ← config.tls.mapM fun tls => do IO.mkRef (← Tls.Identity.load tls.cert tls.key)
  Loop.files
  let cores ← Cores.count config
  let pipes ← (Vector.range (2 * cores)).mapM fun _ => Loop.pipe
  let closePipes : BaseIO Unit := do
    for pipe in pipes do
      unless pipe == Loop.broken do
        Loop.close pipe.toUInt32
        Loop.close (pipe >>> 32).toUInt32
  if pipes.any (· == Loop.broken) then
    closePipes
    throw (IO.userError "lanes: no pipe for a core")
  let wakes := (Array.range cores).map fun c =>
    let pipe : UInt64 := pipes.toArray[cores + c]!
    (pipe.toUInt32, (pipe >>> 32).toUInt32)
  -- Each wake pipe is held by its core and by the server, and temporarily acquired during any
  -- external wake call so a concurrent close on startup failure or shutdown cannot reuse its FD.
  let holders ← wakes.mapM fun _ => IO.mkRef 2
  let wakeFns := (wakes.zip holders).map fun ((wake, waker), held) => do
    if ← held.modifyGet fun n => if n > 0 then (true, n + 1) else (false, 0) then
      discard <| Loop.give waker 0
      Cores.Core.release held wake waker
  let releaseOnSetupError : BaseIO Unit := do
    for c in [0:cores] do
      let pipe : UInt64 := pipes.toArray[c]!
      Loop.close pipe.toUInt32
      Loop.close (pipe >>> 32).toUInt32
    for (wake, waker) in wakes, held in holders do
      Cores.Core.release held wake waker
      Cores.Core.release held wake waker
  let (make, root, acceptorOps) ← try
      let make ← setup wakeFns
      let root ← Ops.new config.ops
      let acceptorOps ← root.part
      pure (make, root, acceptorOps)
    catch e =>
      releaseOnSetupError
      throw e
  let ends : Vector (Cores.Feed × UInt32) cores ← (Vector.range cores).mapM fun c =>
    let pipe : UInt64 := pipes.toArray[c]!
    return ({ pipe := (pipe >>> 32).toUInt32, dealt := ← IO.mkRef 0, left := ← IO.mkRef 0 },
      pipe.toUInt32)
  let feeds := ends.map (·.1)
  let shared : Cores.Shared := {
    phase := ← IO.mkRef 0
    feeds := feeds.toArray, identity
    inflight := ← (Array.range cores).mapM fun _ => IO.mkRef 0, offloaded := ← IO.mkRef 0
    jobs := ← Std.CloseableChannel.new (some (max 1 config.offload_max)) }
  for _ in [0:if config.offloadThreads == 0 then cores else config.offloadThreads] do
    discard <| BaseIO.asTask (prio := .dedicated) (Cores.worker shared)
  let mut threads := #[]
  let mut failure := none
  let mut starts := #[]
  let letGo ← IO.mkRef false
  let release : BaseIO Unit := do
    if ← letGo.modifyGet fun done => (!done, true) then
      for (wake, waker) in wakes, held in holders do Cores.Core.release held wake waker
  for (counts, feed) in ends, index in [0:cores], held in holders do
    let started ← IO.Promise.new
    starts := starts.push started
    threads := threads.push
      (← BaseIO.asTask (prio := .dedicated)
        (Cores.thread index cores config dispatch upgrade make shared root feed counts.left config.arrive
          (wakes[index]!).1 (wakes[index]!).2 held started))
  for started in starts do
    if let some (some e) ← IO.wait started.result? then failure := failure <|> some e
  let loop ← Loop.new
  let listener ← Loop.listen address.val.toUInt32 config.port 1024
  if failure.isNone then
    if listener == Loop.failed then
      failure := some (IO.userError s!"lanes: cannot listen on {config.host}:{config.port}")
    else if loop == Loop.failed || !(← Loop.add loop listener) then
      failure := some (IO.userError "lanes: the acceptor has no loop")
  let acceptor : Acceptor cores := {
    loop, listener, feeds, phase := shared.phase, connections_max := config.connections_max
    tick_ms := config.tick_ms, ops := acceptorOps, logged_ms := ← IO.mkRef none }
  if let some e := failure then
    shared.phase.set 1
    acceptor.run
    for thread in threads do IO.wait thread
    release
    Cores.close shared
    throw e
  let port ← Loop.port listener
  let accepting ← BaseIO.asTask (prio := .dedicated) acceptor.run
  let wait : Std.Async.Async Unit := do
    for thread in threads.push accepting do Std.Async.await thread
    release
    Cores.close shared
  let stop : Std.Async.Async Unit := do
    shared.phase.set 1
    wait
  let inFlight := Cores.Shared.sum shared.inflight
  let reloadTls : IO Unit := do
    if let (some tls, some identity) := (config.tls, identity) then
      identity.set (← Tls.Identity.load tls.cert tls.key)
  return {
    listening := port, cores, drain := root.drain, inFlight, stop, wait
    connections := shared.held, offloading := shared.offloaded.get, reloadTls
    awaitStop := fun drain_ms listening => onHangup (identity.map fun _ => reloadTls) do
      if (← awaitStopSignal wait listening).isSome then return
      let mut phase := Shutdown.Phase.serving
      let mut event := Shutdown.Event.signal (← IO.monoMsNow)
      repeat
        let (next, actions) := Shutdown.step drain_ms phase event
        phase := next
        for a in actions do
          match a with
          | .drain => root.drain
          | .stop => stop
        if phase == .stopping then break
        Std.Async.sleep 10
        event := .tick (← IO.monoMsNow) (← inFlight) }

/-- Serve on loops using a `Bridge` (adapter over `serveDispatch`). -/
def serveWith {σ : Signature} (bridge : Bridge σ)
    (setup : Array (BaseIO Unit) → IO (Cores.Place → IO (Cores.Behind σ.In)))
    (config : ServerConfig := {}) (upgrade : Option Upgrade := none) : IO Running :=
  serveDispatch bridge.dispatch setup config upgrade

/-- An application, as `serve` serves it: what stands behind each core's gate, such as a typed
router (`App.router`, `App.routerWebsocket`), a store program (`App.store`), a WebSocket handler
(`App.websocket`), or a pure request handler (`App.respond`). -/
structure App where
  /-- Serve on loops. -/
  run : ServerConfig → IO Running

/-- Serve `app` on loops, a core each, and say on standard error where (`Ops.startNotice`).
Returns once every core has started and the port is listened on, and throws if a core could not
start. -/
def serve (app : App) (config : ServerConfig := {}) : IO Running := do
  let running ← app.run config
  IO.eprintln (Ops.startNotice running.cores running.offloaded)
  return running

/-- Serve an application whose logic is a handler on loops, each core running the relay's calls on
the store `backend` makes for it: a driver of one's own, as tests give. `bridge` reads and writes
the relay's inputs and outputs. -/
def Cores.serveRelay {Q A : Type} [DecidableEq Q] [DecidableEq A] (bridge : Bridge (Relay.sig Q A))
    (backend : Cores.Backend Q A) (config : ServerConfig) (watching : Option (Cores.Watching Q A) := none) :
    IO Running :=
  serveWith bridge (fun _ => return fun place => do
    let waits ← IO.mkRef {}
    let driver ← backend (place.seat bridge waits)
    if watching.isSome && driver.watch.isNone then
      throw (.userError "live routes need a store whose driver on a loop watches (`Cores.Driver.watch`)")
    return Cores.Behind.relay bridge place driver waits watching) config

/-- An application whose logic is a handler, each core running the relay's calls on the store
`backend` makes for it (`Cores.serveRelay`). -/
def App.backend {Q A : Type} [DecidableEq Q] [DecidableEq A] (bridge : Bridge (Relay.sig Q A))
    (backend : Cores.Backend Q A) : App where
  run := Cores.serveRelay bridge backend

/-- A pure request handler served directly on loops, with no store. -/
def App.respond (handle : Request → Response) (prepare : Request → Request := id) : App where
  run config :=
    serveDispatch (α := Empty) { prepare, decode := fun _ r => .error (handle r) }
      (fun _ => return fun _ => return {
        forward := fun e => Empty.elim e
        ready := fun _ _ => pure ()
        turn := pure false
        tick := pure ()
        wakeAt := pure none
        stop := pure () })
      config

end Lanes.Http
