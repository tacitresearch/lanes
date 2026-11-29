/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Lib.Net.IO.Loop
public import Lanes.Web.Http.Direct
public import Lanes.Web.IO.Server

/-!
The HTTP server on a loop a core (issue #415): an application whose logic is a handler, served
with no task between a request's bytes and its answer's.

`serveCores` starts threads, each on a CPU of its own. A thread has a listening socket of its
own on the shared port, the connections it accepted, the gate's state for their requests, and a
store it runs calls on (`Cores.Store`), which holds what the store needs on that thread: for
PostgreSQL, its connections (`Lanes/Services/Postgres/IO/Core.lean`). One loop waits for all of
the thread's sockets (`Lanes/Lib/Net/IO/Loop.lean`). Nothing a request touches leaves its
thread, so no count of a reference to it is atomic and its state is updated in place.

The loop decides nothing (rule 3.9). What a connection's bytes mean, the order of its responses,
its deadlines and when it closes are `Conn.step`'s. Which request waits, which is refused and
which times out are the gate's, on a set of the requests waiting (`Gate.Pending.admit`,
`Gate.Pending.receive`, `Gate.Pending.expire`). What an admitted request
does and what a reply of the store becomes are `Direct.admitted`'s and `Direct.replied`'s, as
`Lanes/Web/Http/DirectSound.lean` models them: a core is one such path, with a gate of its own.
The operators' requests are `Ops.front`'s. Each core has an equal share of `connections_max` and
of the gate's `maxPending`.

What the threads share is read and written at a core's ticks or by its operators' requests,
never by another request: whether the server stops, each core's connections and requests in
flight, and the operators' counts (`Ops.part`).

It serves plain TCP and requests that do not stream. TLS, protocol switches, streams and
`arrive` are `Lanes/Web/IO/Server.lean`'s.
-/

public section

namespace Lanes.Http

open Lanes.Db

/-- How a server is served: on loops, a core each, or on tasks, with why. -/
inductive Served where
  | loops (cores : Nat)
  | tasks (why : String)
  deriving DecidableEq, Repr

/-- A server that is running, on loops or on tasks. -/
structure Running where
  private mk ::
  private listening : UInt16
  served : Served
  /-- Readiness answers `503` from now on, while the server goes on serving. -/
  drain : BaseIO Unit
  /-- The requests taken and not yet answered. -/
  inFlight : BaseIO Nat
  /-- Stop accepting connections; requests in flight are answered `503`. Returns once every
  connection has written what it owes and closed. -/
  stop : Std.Async.Async Unit
  /-- Returns when the server has shut down, and throws if it ended on an error. -/
  wait : Std.Async.Async Unit
  private awaitStop : Nat → IO Unit → Std.Async.Async Unit

namespace Running

/-- The port the server listens on: the one picked when `ServerConfig.port` is `0`. -/
def port (r : Running) : Option UInt16 := some r.listening

/-- Wait as `wait` does, and on SIGTERM or SIGINT stop without dropping the requests in flight,
as `Http.Shutdown.step` decides. `listening` runs once the signals are caught. -/
def stopOnSignal (r : Running) (drain_ms : Nat) (listening : IO Unit := pure ()) :
    Std.Async.Async Unit :=
  r.awaitStop drain_ms listening

/-- A server on tasks, as running, with why it is on tasks. -/
def ofServer {τ : Signature} {system : System τ} [Hashable τ.Id] (server : Server system)
    (why : String) : Running where
  listening := server.port.getD 0
  served := .tasks why
  drain := server.drain
  inFlight := server.inFlight
  stop := server.stop
  wait := server.wait
  awaitStop := fun drain_ms listening => server.stopOnSignal drain_ms listening

end Running

namespace Cores

/-- What a store is given of the core it runs on. -/
structure Seat (A : Type) where
  index : Nat
  cores : Nat
  /-- From now on the core tells the store, through `Store.ready`, when `socket` is readable or
  writable. `false` if the loop did not take it. -/
  watch : UInt32 → BaseIO Bool
  /-- The core forgets `socket` and closes it. -/
  close : UInt32 → BaseIO Unit
  /-- A call's reply, which the core gives the relay and the gate after what it is doing. -/
  reply : Reply A → BaseIO Unit
  /-- The monotonic clock and the wall clock, as the core read them before this turn. -/
  now_ms : BaseIO Nat
  wall_ms : BaseIO Nat

/-- A store one core runs calls on. It is made on the core's thread and used by no other. -/
structure Store (Q : Type) where
  /-- Start a call. Its reply is given to `Seat.reply`, now or later. -/
  call : Call Q → BaseIO Unit
  /-- A socket the store had the core watch is readable (1) or writable (2). -/
  ready : UInt32 → UInt64 → BaseIO Unit
  /-- Called at each tick of the core. -/
  tick : BaseIO Unit
  /-- When the store next has something to do without a socket being ready, if it knows. -/
  wakeAt : BaseIO (Option Nat)
  /-- The server stops: the store lets go of what it holds. -/
  stop : BaseIO Unit

/-- How each core gets its store: called on the core's thread. -/
abbrev Backend (Q A : Type) := Seat A → IO (Store Q)

/-- What the cores of one server share. -/
structure Shared where
  /-- 0 while serving, 1 once the server stops. -/
  phase : IO.Ref Nat
  connections : Array (IO.Ref Nat)
  inflight : Array (IO.Ref Nat)

def Shared.sum (refs : Array (IO.Ref Nat)) : BaseIO Nat :=
  refs.foldlM (fun n r => return n + (← r.get)) 0

/-- A request of a connection: the connection's socket, which use of that socket it is, the
request's number on it, and what its client accepts. -/
structure Who where
  socket : UInt32
  use : Nat
  seq : Nat
  acceptEncoding : Option String

structure Line where
  conn : Conn
  use : Nat
  /-- How the connection's requests enter: past the operators' front, for its peer. -/
  front : Request → (Response → BaseIO Unit) → BaseIO Unit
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

inductive Slot where
  | free
  | http (line : Line)
  | store

instance : Inhabited Slot := ⟨.free⟩

inductive Work (A : Type) where
  | arrive (request : Request) (answer : Response → BaseIO Unit)
  | answer (who : Who) (response : Response)
  | gate (answer : ReqId × Response)
  | reply (reply : Reply A)

/-- What one core has. Each reference but `shared`'s is made on the core's thread and never
leaves it. -/
structure Core (Q A : Type) [DecidableEq Q] [DecidableEq A] where
  index : Nat
  config : ServerConfig
  conn : Conn.Config
  gate : GateConfig
  connections_max : Nat
  bridge : Bridge (Relay.sig Q A)
  loop : UInt32
  listener : UInt32
  shared : Shared
  ops : Ops
  store : Store Q
  /-- By socket. -/
  slots : IO.Ref (Array Slot)
  waiting : IO.Ref (Waiting (Response → BaseIO Unit))
  pending : IO.Ref Gate.Pending
  deadlines : IO.Ref (Std.HashMap ReqId Nat)
  count : IO.Ref Conn.Count
  uses : IO.Ref Nat
  work : IO.Ref (Array (Work A))
  /-- Sockets left readable by a turn that had read enough of them. -/
  again : IO.Ref (Array UInt32)
  now_ms : IO.Ref Nat
  wall_ms : IO.Ref Nat
  date : IO.Ref (Nat × Option String)
  stopped : IO.Ref Bool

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

variable {Q A : Type} [DecidableEq Q] [DecidableEq A]

def todo (core : Core Q A) (work : Work A) : BaseIO Unit :=
  core.work.modify (·.push work)

/-! ## A connection of a client -/

def broke (core : Core Q A) (line : Line) : BaseIO Line := do
  let ⟨conn, use, front, _, _, _, _, hungUp, ended, _, _⟩ := line
  let (conn, _) := Conn.step core.conn (← core.now_ms.get) conn .broken
  return { conn, use, front, readable := hungUp && !ended, hungUp, ended, closing := true }

/-- Tell the connection `event` and do what it answers: its requests go to its front, and its
bytes are written. -/
def react (core : Core Q A) (socket : UInt32) (line : Line) (event : Conn.Event) : BaseIO Line := do
  let ⟨conn, use, front, out, sent, waiting_ms, readable, hungUp, ended, closing, lingerUntil_ms⟩ := line
  let (_, date) ← core.date.get
  let before := conn.refused
  let now ← core.now_ms.get
  let (conn, actions) := Conn.step core.conn now { conn with date } event
  if before.isNone then
    if let some status := conn.refused then core.ops.refusal status
  let mut bytes := ByteArray.empty
  let mut closing := closing
  for action in actions do
    match action with
    | .submit seq request =>
      let accept := if core.config.compression.isSome then request.header? "accept-encoding" else none
      let who : Who := ⟨socket, use, seq, accept⟩
      front request fun response => core.todo (.answer who response)
    | .interim _ b | .write _ b | .part _ b => bytes := if bytes.isEmpty then b else bytes ++ b
    | .close | .begin .. | .piece .. | .pull .. | .switch .. => closing := true
  if bytes.isEmpty then
    return { conn, use, front, out, sent, waiting_ms, readable, hungUp, ended, closing, lingerUntil_ms }
  match ← push socket out sent bytes with
  | some (out, sent) =>
    let waiting_ms := if out.size ≤ sent then 0 else if waiting_ms == 0 then now else waiting_ms
    return { conn, use, front, out, sent, waiting_ms, readable, hungUp, ended, closing, lingerUntil_ms }
  | none => core.broke { conn, use, front, hungUp, ended }

/-- Read while the connection wants bytes, the socket has some and takes what is written. A
connection that lingers reads and drops. -/
def pump (core : Core Q A) (socket : UInt32) (line : Line) : BaseIO Line := do
  let mut line := line
  let mut rounds := 0
  while line.readable && (line.lingerUntil_ms.isSome
      || (!line.closing && line.out.size ≤ line.sent && line.conn.wantsInput core.conn)) do
    if rounds == 16 then
      core.again.modify (·.push socket)
      break
    rounds := rounds + 1
    let want := if line.lingerUntil_ms.isSome then 65536 else min (line.conn.room core.conn) 65536
    match ← Loop.read socket want.toUSize with
    | .bytes b =>
      if b.size < want && !line.hungUp then line := { line with readable := false }
      unless line.lingerUntil_ms.isSome do line ← core.react socket line (.received b)
    | .again => line := { line with readable := false }
    | .ended =>
      line := { line with readable := false, ended := true }
      unless line.lingerUntil_ms.isSome do line ← core.react socket line .ended
    | .broken =>
      line := { line with readable := false, ended := true }
      unless line.lingerUntil_ms.isSome do line ← core.react socket line .broken
  return line

def leave (core : Core Q A) (socket : UInt32) : BaseIO Unit := do
  Loop.close socket
  core.count.modify (·.leave)

/-- Keep the connection, or end it once what it wrote is sent: the socket closes when the client
has sent its end, or `linger_ms` later. -/
def settle (core : Core Q A) (socket : UInt32) (line : Line) : BaseIO Unit := do
  if !line.closing || line.sent < line.out.size then return ← put core.slots socket (.http line)
  if line.ended then return ← core.leave socket
  match line.lingerUntil_ms with
  | some _ => put core.slots socket (.http line)
  | none =>
    Loop.shutdown socket
    let until_ms := (← core.now_ms.get) + core.config.linger_ms
    let line ← core.pump socket { line with lingerUntil_ms := some until_ms }
    if line.ended then core.leave socket else put core.slots socket (.http line)

def httpReady (core : Core Q A) (socket : UInt32) (line : Line) (flags : UInt64) : BaseIO Unit := do
  let mut line := line
  if flags &&& 2 != 0 && line.sent < line.out.size then
    match ← flush socket line.out line.sent with
    | some (out, sent) =>
      line := { line with out, sent, waiting_ms := if out.size ≤ sent then 0 else line.waiting_ms }
    | none => line ← core.broke line
  if flags &&& 1 != 0 then line := { line with readable := true }
  if flags &&& 4 != 0 then line := { line with hungUp := true }
  core.settle socket (← core.pump socket line)

def answer (core : Core Q A) (who : Who) (response : Response) : BaseIO Unit := do
  match ← take core.slots who.socket with
  | .http line =>
    if line.use != who.use then return ← put core.slots who.socket (.http line)
    let response := match core.config.compression with
      | some c => c.respond who.acceptEncoding response
      | none => response
    let line ← core.react who.socket line (.answered who.seq response)
    core.settle who.socket (← core.pump who.socket line)
  | .store => put core.slots who.socket .store
  | .free => pure ()

def probe (core : Core Q A) : BaseIO Ops.Probe := do
  return { recovered := true, stopping := (← core.shared.phase.get) != 0
           connections := ← Shared.sum core.shared.connections
           inflight := ← Shared.sum core.shared.inflight, inbox := 0 }

def accepted (core : Core Q A) : BaseIO Unit := do
  let submit : Request → (Response → BaseIO Unit) → BaseIO Unit :=
    fun request answer => core.todo (.arrive request answer)
  repeat
    let socket ← Loop.accept core.listener
    if socket == Loop.noFiles then core.ops.refused
    if socket == Loop.failed || socket == Loop.noFiles then break
    let admitted ← core.count.modifyGet (·.admit core.connections_max)
    if !admitted then
      core.ops.refused
      Loop.close socket
    else if !(← Loop.add core.loop socket) then
      core.leave socket
    else
      let peer ← if core.config.ops.active then peerOf <$> Loop.peer socket else pure none
      let use ← core.uses.modifyGet fun n => (n, n + 1)
      let line : Line :=
        { conn := { since_ms := ← core.now_ms.get }, use, front := core.ops.front core.probe peer submit }
      core.settle socket (← core.pump socket line)

/-! ## The gate and the relay -/

def publish (core : Core Q A) : BaseIO Unit := do
  if h : core.index < core.shared.inflight.size then
    core.shared.inflight[core.index].set (← core.waiting.get).waiters.size

def perform (core : Core Q A) (acts : List (Gate.Act (Relay.sig Q A))) : BaseIO Unit := do
  for act in acts do
    match act with
    | .respond id response =>
      if let some waiter ← core.waiting.modifyGet (·.answer id) then waiter response
    | .forward x =>
      match Direct.admitted core.bridge x with
      | .answer a => core.todo (.gate a)
      | .call c => core.store.call c
      | .nothing => pure ()
    | .arm id =>
      let due := (← core.now_ms.get) + core.gate.requestTimeout_ms
      core.deadlines.modify (·.insert id due)
    | .disarm id => core.deadlines.modify (·.erase id)
  core.publish

def arrive (core : Core Q A) (request : Request) (answer : Response → BaseIO Unit) :
    BaseIO Unit := do
  let request := core.bridge.prepare request
  let id ← core.waiting.modifyGet (·.wait answer)
  let acts ← core.pending.modifyGet fun pending =>
    let (pending, acts) :=
      Gate.Pending.admit core.gate Gate.acts pending id (core.bridge.decode id request)
    (acts, pending)
  core.perform acts

def received (core : Core Q A) (answer : ReqId × Response) : BaseIO Unit := do
  let acts ← core.pending.modifyGet fun pending =>
    let (pending, acts) := Gate.Pending.receive Gate.acts pending answer
    (acts, pending)
  core.perform acts

def expire (core : Core Q A) (id : ReqId) : BaseIO Unit := do
  let acts ← core.pending.modifyGet fun pending =>
    let (pending, acts) := Gate.Pending.expire Gate.acts pending id
    (acts, pending)
  core.perform (.disarm id :: acts)

/-! ## The loop -/

def drain (core : Core Q A) : BaseIO Unit := do
  repeat
    let work ← core.work.modifyGet fun w => (w, #[])
    if work.isEmpty then break
    for w in work do
      match w with
      | .arrive request answer => core.arrive request answer
      | .answer who response => core.answer who response
      | .gate a => core.received a
      | .reply r =>
        if let some a := Direct.replied core.bridge r then core.received a

def ready (core : Core Q A) (socket : UInt32) (flags : UInt64) : BaseIO Unit := do
  if socket == core.listener then
    unless ← core.stopped.get do core.accepted
    return
  match ← take core.slots socket with
  | .http line => core.httpReady socket line flags
  | .store =>
    put core.slots socket .store
    core.store.ready socket flags
  | .free => pure ()

/-- The server stops: no connection more, every request in flight answered `503`, and every
connection told, which then writes what it owes and closes. -/
def halt (core : Core Q A) : BaseIO Unit := do
  core.stopped.set true
  Loop.close core.listener
  core.count.modify fun n => { n with stopping := true }
  let waiters ← core.waiting.modifyGet (·.drain)
  core.pending.set {}
  core.deadlines.set {}
  for (_, waiter) in waiters do waiter busy
  core.publish
  core.store.stop
  for socket in [0:(← core.slots.get).size] do
    let socket := socket.toUInt32
    match ← take core.slots socket with
    | .http line =>
      let line ← core.react socket line .stop
      core.settle socket (← core.pump socket line)
    | .store => put core.slots socket .store
    | .free => pure ()

/-- Tell each connection whose deadline has passed, end those whose client does not take what
is written or sends no end, and tell the gate each request whose deadline has passed. -/
def tick (core : Core Q A) : BaseIO Unit := do
  let now ← core.now_ms.get
  if (← core.shared.phase.get) != 0 && !(← core.stopped.get) then core.halt
  for socket in [0:(← core.slots.get).size] do
    let socket := socket.toUInt32
    match ← take core.slots socket with
    | .http line =>
      if line.lingerUntil_ms.any (· ≤ now) then core.leave socket
      else if line.waiting_ms != 0 && line.waiting_ms + core.config.write_ms ≤ now then
        core.settle socket (← core.broke line)
      else if (Conn.earlier (line.conn.deadline core.conn) (line.conn.wakeAt core.conn)).any (· ≤ now)
          && line.lingerUntil_ms.isNone then
        let line ← core.react socket line .tick
        core.settle socket (← core.pump socket line)
      else put core.slots socket (.http line)
    | .store => put core.slots socket .store
    | .free => pure ()
  let due := (← core.deadlines.get).fold (init := [])
    fun due id at_ms => if at_ms ≤ now then id :: due else due
  for id in due do core.expire id
  unless ← core.stopped.get do core.store.tick
  if h : core.index < core.shared.connections.size then
    core.shared.connections[core.index].set (← core.count.get).count

def clock (core : Core Q A) : BaseIO Unit := do
  core.now_ms.set (← IO.monoMsNow)
  let wall ← Log.wallMs
  core.wall_ms.set wall
  if (← core.date.get).1 != wall / 1000 then
    core.date.set (wall / 1000, Conn.httpDate (wall / 1000 * 1000))

/-- Wait for the core's sockets and do what each one's readiness asks, until the server has
stopped and the core's last connection has closed. -/
def run (core : Core Q A) : BaseIO Unit := do
  let mut events := ByteArray.emptyWithCapacity 2048
  let mut tickAt := 0
  repeat
    let again ← core.again.modifyGet fun a => (a, #[])
    let now ← core.now_ms.get
    let wakeAt := ((← core.store.wakeAt).getD tickAt)
    let wait := if again.isEmpty then min (wakeAt - now) (tickAt - now) else 0
    events ← Loop.wait core.loop events wait.toUInt32
    core.clock
    for socket in again do
      core.ready socket 1
      core.drain
    for i in [0:events.size / 8] do
      let event := Loop.event events i.toUSize
      core.ready (event >>> 8).toUInt32 (event &&& 7)
      core.drain
    let now ← core.now_ms.get
    if tickAt ≤ now || (← core.store.wakeAt).any (· ≤ now) then
      core.tick
      core.drain
      tickAt := now + core.config.tick_ms
    if (← core.stopped.get) && (← core.count.get).count == 0 then break

end Core

/-- The cores of a server on loops: `ServerConfig.cores`, or when that is `0` as many as the
process has CPUs where the kernel spreads connections over the listening sockets of a port, as
Linux does, and one elsewhere, where every connection would come to one core. -/
def count (config : ServerConfig) : BaseIO Nat := do
  if config.cores != 0 then return config.cores
  if (System.Platform.target.splitOn "linux").length > 1 then return (← Loop.cpus).toNat
  return 1

/-- One core's life, from its start. -/
def serveOn {Q A : Type} [DecidableEq Q] [DecidableEq A] (index cores : Nat)
    (config : ServerConfig) (bridge : Bridge (Relay.sig Q A)) (backend : Backend Q A)
    (shared : Shared) (root : Ops) (listener : UInt32) : IO Unit := do
  discard <| Loop.pin index.toUInt32
  let loop ← Loop.new
  if loop == Loop.failed || !(← Loop.add loop listener) then
    throw (IO.userError s!"lanes: core {index} has no loop")
  let slots ← IO.mkRef #[]
  let work ← IO.mkRef #[]
  let now_ms ← IO.mkRef (← IO.monoMsNow)
  let wall_ms ← IO.mkRef (← Log.wallMs)
  let seat : Seat A := {
    index, cores
    watch := fun socket => do
      if ← Loop.add loop socket then
        put slots socket .store
        return true
      else return false
    close := fun socket => do
      put slots socket .free
      Loop.close socket
    reply := fun reply => work.modify (·.push (.reply reply))
    now_ms := now_ms.get, wall_ms := wall_ms.get }
  let core : Core Q A := {
    index, config, bridge, loop, listener, shared, slots, work, now_ms, wall_ms
    conn := config.conn none
    gate := { config.gate with maxPending := max 1 (config.gate.maxPending / cores) }
    connections_max := max 1 (config.connections_max / cores)
    ops := ← root.part, store := ← backend seat
    waiting := ← IO.mkRef (Waiting.start (index * 2 ^ 48)), pending := ← IO.mkRef {}
    deadlines := ← IO.mkRef {}, count := ← IO.mkRef {}, uses := ← IO.mkRef 0
    again := ← IO.mkRef #[], date := ← IO.mkRef (0, none), stopped := ← IO.mkRef false }
  core.clock
  core.run
  Loop.close loop

/-- One core's whole life: its loop, its store and its connections. A core that cannot start
closes its listening socket, so that no connection waits where nobody accepts, and stops the
server. -/
def thread {Q A : Type} [DecidableEq Q] [DecidableEq A] (index cores : Nat)
    (config : ServerConfig) (bridge : Bridge (Relay.sig Q A)) (backend : Backend Q A)
    (shared : Shared) (root : Ops) (listener : UInt32) : IO Unit := do
  try serveOn index cores config bridge backend shared root listener
  catch e =>
    shared.phase.set 1
    Loop.close listener
    throw e

end Cores

/-- Serve an application whose logic is a handler on loops, a core each: `bridge` reads and
writes the relay's inputs and outputs, and each core runs the relay's calls on the store
`backend` makes for it. Returns once every core listens. -/
def serveCores {Q A : Type} [DecidableEq Q] [DecidableEq A] (bridge : Bridge (Relay.sig Q A))
    (backend : Cores.Backend Q A) (config : ServerConfig := {}) : IO Running := do
  let some (.v4 address) := Ip.parse config.host
    | throw (IO.userError s!"lanes: {config.host} is not an IPv4 address")
  Loop.files
  let cores ← Cores.count config
  let first ← Loop.listen address.val.toUInt32 config.port 1024
  if first == Loop.failed then
    throw (IO.userError s!"lanes: cannot listen on {config.host}:{config.port}")
  let port ← Loop.port first
  let mut listeners := #[first]
  for _ in [1:cores] do
    let next ← Loop.listen address.val.toUInt32 port 1024
    if next == Loop.failed then
      throw (IO.userError s!"lanes: cannot listen on {config.host}:{port} again")
    listeners := listeners.push next
  let shared : Cores.Shared := {
    phase := ← IO.mkRef 0
    connections := ← (Array.range cores).mapM fun _ => IO.mkRef 0
    inflight := ← (Array.range cores).mapM fun _ => IO.mkRef 0 }
  let root ← Ops.new config.ops
  let threads ← listeners.mapIdxM fun index listener =>
    IO.asTask (prio := .dedicated) (Cores.thread index cores config bridge backend shared root listener)
  let wait : Std.Async.Async Unit := do
    for thread in threads do
      if let .error e ← Std.Async.await thread then throw e
  let stop : Std.Async.Async Unit := do
    shared.phase.set 1
    wait
  let inFlight := Cores.Shared.sum shared.inflight
  return {
    listening := port, served := .loops cores, drain := root.drain, inFlight, stop, wait
    awaitStop := fun drain_ms listening => do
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

end Lanes.Http
