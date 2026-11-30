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
public import Lanes.Web.IO.Server

/-!
The HTTP server on a loop a core (issue #415): an application whose logic is a handler, served
with no task between a request's bytes and its answer's.

`serveCores` starts threads, each on a CPU of its own, and one more that accepts. A core's
thread has the connections it was given, the gate's state for their requests, and a
store it runs calls on (`Cores.Driver`), which holds what the store needs on that thread: for
PostgreSQL, its connections (`Lanes/Services/Postgres/IO/Core.lean`). One loop waits for all of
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
refused, are `Acceptor.decide`'s and `Acceptor.Handed.kept`'s: the core that holds the fewest, while
the cores hold fewer than `connections_max` between them. The connection reaches its core as
its socket's number, through a pipe the core's loop waits for.

What the threads share is read and written at a core's ticks or by its operators' requests,
never by another request: whether the server stops, the connections given to each core and
closed by it, each core's requests in flight, and the operators' counts (`Ops.part`).

It serves requests in the clear or over TLS: a connection's session is made on its core's
thread. Work in IO a core runs off its thread (`Core.offload`), a request's `arrive` among it,
waits in one queue for one of `offloadThreads` threads the cores share, at most `offload_max`
calls across the cores, and what it gave comes back to the core through a pipe of the core's
(`Offload`). A request that streams, its pieces and its pulls enter the core's gate
as `Streaming.ask` says, and a stream asks for its next part once the socket has taken what it
wrote (`Streaming.sentDue`). Protocol switches are `Lanes/Web/IO/Server.lean`'s.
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
  /-- The connections each core holds, as the acceptor counts them; none on tasks. -/
  connections : BaseIO (Array Nat)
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
  connections := pure #[]
  reloadTls := server.reloadTls
  stop := server.stop
  wait := server.wait
  awaitStop := fun drain_ms listening => server.stopOnSignal drain_ms listening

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
  /-- The monotonic clock and the wall clock, as the core read them before this turn. -/
  now_ms : BaseIO Nat
  wall_ms : BaseIO Nat

/-- A store one core runs calls on. It is made on the core's thread and used by no other. -/
structure Driver (Q : Type) where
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
abbrev Backend (Q A : Type) := Seat A → IO (Driver Q)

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
  -- Read before `dealt`, so that the core is not counted to have closed more than it was given.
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

/-- A request of a connection: the connection's socket, which use of that socket it is, the
request's number on it, which answer it waits for, and what its client accepts. -/
structure Who where
  socket : UInt32
  use : Nat
  seq : Nat
  kind : Streaming.Kind
  acceptEncoding : Option String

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
  bridge : Bridge (Relay.sig Q A)
  loop : UInt32
  /-- The reading end of the pipe the acceptor gives this core its connections through. -/
  feed : UInt32
  shared : Shared
  left : IO.Ref Nat
  ops : Ops
  store : Driver Q
  /-- By socket. -/
  slots : IO.Ref (Array Slot)
  waiting : IO.Ref (Waiting (Response → BaseIO Unit))
  pending : IO.Ref Gate.Pending
  deadlines : IO.Ref (Std.HashMap ReqId Nat)
  held : IO.Ref Nat
  /-- The acceptor gives no more: it closed its end of `feed`, and every socket was read. -/
  feedEnded : IO.Ref Bool
  uses : IO.Ref Nat
  work : IO.Ref (Array (Work A))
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

variable {Q A : Type} [DecidableEq Q] [DecidableEq A]

def todo (core : Core Q A) (work : Work A) : BaseIO Unit :=
  core.work.modify (·.push work)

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

/-- Hand `request` to the gate, with what waits for its answer: the id it entered with. -/
def enter (core : Core Q A) (request : Request) (answer : Response → BaseIO Unit) :
    BaseIO ReqId := do
  let request := core.bridge.prepare request
  let id ← core.waiting.modifyGet (·.wait answer)
  let acts ← core.pending.modifyGet fun pending =>
    let (pending, acts) :=
      Gate.Pending.admit core.gate Gate.acts pending id (core.bridge.decode id request)
    (acts, pending)
  core.perform acts
  return id

/-! ## A connection of a client -/

def broke (core : Core Q A) (line : Line) : BaseIO Line := do
  let ⟨conn, use, front, tls, farewell, _, _, _, _, hungUp, ended, _, _, _⟩ := line
  let (conn, _) := Conn.step core.conn (← core.now_ms.get) conn .broken
  return { conn, use, front, tls, farewell, readable := hungUp && !ended, hungUp, ended, closing := true }

/-- Tell the connection `event` and do what `Streaming.ask` says of each action it answers: its
requests go to its front, a stream's head and its pieces and pulls to the gate, and its bytes
are written. -/
def step (core : Core Q A) (socket : UInt32) (line : Line) (event : Conn.Event) : BaseIO Line := do
  let ⟨conn, use, front, tls, farewell, out, sent, waiting_ms, readable, hungUp, ended, closing, lingerUntil_ms, heads⟩ := line
  let (_, date) ← core.date.get
  let before := conn.refused
  let now ← core.now_ms.get
  let (conn, actions) := Conn.step core.conn now { conn with date } event
  if before.isNone then
    if let some status := conn.refused then core.ops.refusal status
  let mut bytes := ByteArray.empty
  let mut closing := closing
  let mut heads := heads
  for action in actions do
    match Streaming.ask heads action with
    | .front seq request =>
      let accept := if core.config.compression.isSome then request.header? "accept-encoding" else none
      let who : Who := ⟨socket, use, seq, .whole, accept⟩
      front { request with arrived_ms := ← core.wall_ms.get } fun response =>
        core.todo (.answer who response)
    | .enter seq kind request =>
      let who : Who := ⟨socket, use, seq, kind, none⟩
      let id ← core.enter { request with arrived_ms := ← core.wall_ms.get } fun response =>
        core.todo (.answer who response)
      heads := heads.after conn.written id (.enter seq kind request)
    | .write b => bytes := if bytes.isEmpty then b else bytes ++ b
    | .close => closing := true
  if bytes.isEmpty then
    return { conn, use, front, tls, farewell, out, sent, waiting_ms, readable, hungUp, ended, closing, lingerUntil_ms, heads }
  let some sealed ← Channel.encrypt tls bytes
    | return ← core.broke { conn, use, front, tls, farewell, hungUp, ended }
  match ← push socket out sent sealed with
  | some (out, sent) =>
    let waiting_ms := if out.size ≤ sent then 0 else if waiting_ms == 0 then now else waiting_ms
    return { conn, use, front, tls, farewell, out, sent, waiting_ms, readable, hungUp, ended, closing, lingerUntil_ms, heads }
  | none => core.broke { conn, use, front, tls, farewell, hungUp, ended }

/-- `step`, then `sent` while `Streaming.sentDue` says: a stream asks for its next part only once
the socket has taken what it wrote. -/
def react (core : Core Q A) (socket : UInt32) (line : Line) (event : Conn.Event) : BaseIO Line := do
  let mut line ← core.step socket line event
  for _ in [0:Streaming.sentRounds] do
    if Streaming.sentDue line.conn.unsent line.out.size line.sent then
      line ← core.step socket line .sent
  return line

/-- Write what the session has to send of its own: its handshake, an alert, its end. -/
def emit (core : Core Q A) (socket : UInt32) (line : Line) (bytes : ByteArray) : BaseIO Line := do
  if bytes.isEmpty then return line
  match ← push socket line.out line.sent bytes with
  | some (out, sent) =>
    let now ← core.now_ms.get
    let waiting_ms := if out.size ≤ sent then 0 else if line.waiting_ms == 0 then now else line.waiting_ms
    return { line with out, sent, waiting_ms }
  | none => core.broke line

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
    let lingers := line.lingerUntil_ms.isSome
    let got ← Channel.read socket (if lingers then none else line.tls) want.toUSize
    unless lingers do line ← core.emit socket line (← Channel.pending line.tls)
    match got with
    | .bytes b =>
      if Channel.drained (line.tls.isSome && !lingers) line.hungUp want b.size then
        line := { line with readable := false }
      unless lingers || b.isEmpty do line ← core.react socket line (.received b)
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
  core.held.modify (· - 1)
  core.left.modify (· + 1)

/-- What `Channel.settle` decides for the connection. -/
def settling (line : Line) : Channel.Settle :=
  Channel.settle line.closing (line.sent < line.out.size) line.ended line.tls.isSome line.farewell
    line.lingerUntil_ms.isSome

/-- Keep the connection, or end it once what it wrote is sent, over TLS with the session's end:
the socket closes when the client has sent its end, or `linger_ms` later. -/
def settle (core : Core Q A) (socket : UInt32) (line : Line) : BaseIO Unit := do
  let line : Line ← match settling line with
    | .farewell => core.emit socket { line with farewell := true } (← Channel.farewell line.tls)
    | .keep | .leave | .linger | .wait => pure line
  match settling line with
  | .keep | .wait | .farewell => put core.slots socket (.http line)
  | .leave => core.leave socket
  | .linger =>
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
  if Streaming.sentDue line.conn.unsent line.out.size line.sent then
    line ← core.react socket line .sent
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
    let line ← core.react who.socket line (who.kind.event who.seq response)
    core.settle who.socket (← core.pump who.socket line)
  | .store => put core.slots who.socket .store
  | .free => pure ()

def probe (core : Core Q A) : BaseIO Ops.Probe := do
  return { recovered := true, stopping := (← core.shared.phase.get) != 0
           connections := (← core.shared.held).sum
           inflight := ← Shared.sum core.shared.inflight, inbox := 0 }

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
def offload {β : Type} (core : Core Q A) (work : IO β) (tell : Offload.Told β → BaseIO Unit) :
    BaseIO Unit := do
  let stopped ← core.stopped.get
  let max := core.config.offload_max
  let taken ← core.shared.offloaded.modifyGet fun n =>
    match Offload.take stopped max n with
    | some n => (true, n)
    | none => (false, n)
  unless taken do return ← tell .refused
  let due_ms := (← core.now_ms.get) + core.gate.requestTimeout_ms
  let outcome ← IO.mkRef (Offload.Outcome.failed : Offload.Outcome β)
  let landedTell : BaseIO Unit := do tell (← outcome.get).told
  let (id, calls) := Offload.start ((landedTell, tell .expired, tell .stopped), due_ms)
    (← core.calls.get)
  core.calls.set calls
  core.holders.modify (· + 1)
  let landed := core.landed
  let offloaded := core.shared.offloaded
  let holders := core.holders
  let wake := core.wake
  let waker := core.waker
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
  unless ← core.shared.jobs.trySend job do job.skip

/-- A request whose `arrive` is work in IO enters, is answered or refused as `Offload.classify`
says of what its work was told. -/
def submit (core : Core Q A) (request : Request) (answer : Response → BaseIO Unit) :
    BaseIO Unit :=
  match core.arriving with
  | none => core.todo (.arrive request answer)
  | some work =>
    core.offload (work request) fun told =>
      match Offload.classify told with
      | .enter request => core.todo (.arrive request answer)
      | .answer response => answer response
      | .fail => answer unprepared
      | .expire => answer timedOut
      | .refuse => answer busy

/-- Take the connections the acceptor gave. One that comes once the server stops is closed. -/
def fed (core : Core Q A) : BaseIO Unit := do
  let submit : Request → (Response → BaseIO Unit) → BaseIO Unit := core.submit
  repeat
    let socket ← Loop.receive core.feed
    if socket == Loop.ended then core.feedEnded.set true
    if socket == Loop.failed || socket == Loop.ended then break
    core.held.modify (· + 1)
    if (← core.stopped.get) || !(← Loop.add core.loop socket) then
      core.leave socket
    else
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

def arrive (core : Core Q A) (request : Request) (answer : Response → BaseIO Unit) :
    BaseIO Unit :=
  discard <| core.enter request answer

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

/-- Tell each call's waiter, if it still waits, what its work gave. -/
def land (core : Core Q A) : BaseIO Unit := do
  let landed ← core.landed.modifyGet fun l => (l, #[])
  for id in landed do
    let (waiter, calls) := Offload.finish id (← core.calls.get)
    core.calls.set calls
    if let some ((told, _, _), _) := waiter then told

/-- Tell each call's waiter whose deadline has passed; its call's result is dropped when it
comes. -/
def expireCalls (core : Core Q A) : BaseIO Unit := do
  for id in Offload.overdue (← core.now_ms.get) (← core.calls.get) do
    let (waiter, calls) := Offload.finish id (← core.calls.get)
    core.calls.set calls
    if let some ((_, expired, _), _) := waiter then expired

def drain (core : Core Q A) : BaseIO Unit := do
  core.land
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
    core.store.ready socket flags
  | .free => pure ()

/-- The server stops: every request in flight answered `503`, and every connection told, which
then writes what it owes and closes. -/
def halt (core : Core Q A) : BaseIO Unit := do
  core.stopped.set true
  let (waiting, calls) := Offload.drop (← core.calls.get)
  core.calls.set calls
  for ((_, _, stopped), _) in waiting do stopped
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
  core.expireCalls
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

def clock (core : Core Q A) : BaseIO Unit := do
  core.now_ms.set (← IO.monoMsNow)
  let wall ← Log.wallMs
  core.wall_ms.set wall
  if (← core.date.get).1 != wall / 1000 then
    core.date.set (wall / 1000, Conn.httpDate (wall / 1000 * 1000))

/-- Wait for the core's sockets and do what each one's readiness asks, until the server has
stopped, the acceptor gives no more and the core's last connection has closed. -/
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
    if (← core.stopped.get) && (← core.feedEnded.get) && (← core.held.get) == 0
        then break

end Core

/-- The cores of a server on loops: `ServerConfig.cores`, or when that is `0` as many as the
process has CPUs. -/
def count (config : ServerConfig) : BaseIO Nat := do
  if config.cores != 0 then return config.cores
  return (← Loop.cpus).toNat

/-- A core, made on its thread: its loop, which waits for its feed, and its store. -/
def start {Q A : Type} [DecidableEq Q] [DecidableEq A] (index cores : Nat)
    (config : ServerConfig) (bridge : Bridge (Relay.sig Q A)) (backend : Backend Q A)
    (shared : Shared) (root : Ops) (feed : UInt32) (left : IO.Ref Nat)
    (arrive : Option (Request → IO (Except Response Request))) : IO (Core Q A) := do
  discard <| Loop.pin index.toUInt32
  let loop ← Loop.new
  if loop == Loop.failed then throw (IO.userError s!"lanes: core {index} has no loop")
  let ends ← if arrive.isSome then Loop.pipe else pure Loop.broken
  let (wake, waker) := if ends == Loop.broken then (Loop.failed, Loop.failed)
    else (ends.toUInt32, (ends >>> 32).toUInt32)
  try
    unless ← Loop.add loop feed do throw (IO.userError s!"lanes: core {index} has no feed")
    if arrive.isSome then
      unless wake != Loop.failed && (← Loop.add loop wake) do
        throw (IO.userError s!"lanes: core {index} has no pipe for its calls")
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
      index, config, bridge, loop, feed, shared, left, slots, work, now_ms, wall_ms
      conn := config.conn none
      gate := { config.gate with maxPending := max 1 (config.gate.maxPending / cores) }
      ops := ← root.part, store := ← backend seat
      waiting := ← IO.mkRef (Waiting.start (index * 2 ^ 48)), pending := ← IO.mkRef {}
      deadlines := ← IO.mkRef {}, held := ← IO.mkRef 0, feedEnded := ← IO.mkRef false
      uses := ← IO.mkRef 0, again := ← IO.mkRef #[], date := ← IO.mkRef (0, none)
      stopped := ← IO.mkRef false
      arriving := arrive, calls := ← IO.mkRef {}, landed := ← IO.mkRef #[], wake, waker
      holders := ← IO.mkRef 1 }
    core.clock
    return core
  catch e =>
    Loop.close loop
    if wake != Loop.failed then
      Loop.close wake
      Loop.close waker
    throw e

/-- One core's whole life. `started` is told once the core waits for its feed, or why it does
not. -/
def thread {Q A : Type} [DecidableEq Q] [DecidableEq A] (index cores : Nat)
    (config : ServerConfig) (bridge : Bridge (Relay.sig Q A)) (backend : Backend Q A)
    (shared : Shared) (root : Ops) (feed : UInt32) (left : IO.Ref Nat)
    (arrive : Option (Request → IO (Except Response Request)))
    (started : IO.Promise (Option IO.Error)) : BaseIO Unit := do
  match ← (start index cores config bridge backend shared root feed left arrive).toBaseIO with
  | .ok core =>
    started.resolve none
    core.run
    Loop.close core.loop
    if core.wake != Loop.failed then Core.release core.holders core.wake core.waker
  | .error e => started.resolve (some e)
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

namespace Acceptor

def handed : Loop.Give → Handed
  | .taken => .taken
  | .full => .full
  | .broken => .broken

/-- Accept every connection that waits, and give each to the core `decide` names. -/
def accepted {cores : Nat} (a : Acceptor cores) : BaseIO Unit := do
  repeat
    let socket ← Loop.accept a.listener
    if socket == Loop.failed then break
    let held ← a.feeds.mapM (·.held)
    match decide a.connections_max held.toList with
    | .refuse =>
      a.ops.refused
      Loop.close socket
    | .hand core =>
      let feed := a.feeds[(core.cast (by simp) : Fin cores)]
      -- Counted before the pipe has it, so that its core closes no connection the count lacks.
      feed.dealt.modify (· + 1)
      unless (handed (← Loop.give feed.pipe socket)).kept do
        feed.dealt.modify (· - 1)
        a.ops.refused
        Loop.close socket

/-- Accept at each wake, at most `tick_ms` apart, until the server stops: a connection that
could not be taken is tried again. Then no connection is taken, and each core finds the end of
its feed behind what it was given. -/
def run {cores : Nat} (a : Acceptor cores) : BaseIO Unit := do
  let mut events := ByteArray.emptyWithCapacity 2048
  repeat
    events ← Loop.wait a.loop events a.tick_ms.toUInt32
    if (← a.phase.get) != 0 then break
    a.accepted
  Loop.close a.listener
  for feed in a.feeds do Loop.close feed.pipe
  Loop.close a.loop

end Acceptor

/-- Serve an application whose logic is a handler on loops, a core each: `bridge` reads and
writes the relay's inputs and outputs, and each core runs the relay's calls on the store
`backend` makes for it. Returns once every core has started and the port is listened on, and
throws if a core could not start. -/
def serveCores {Q A : Type} [DecidableEq Q] [DecidableEq A] (bridge : Bridge (Relay.sig Q A))
    (backend : Cores.Backend Q A) (config : ServerConfig := {})
    (arrive : Option (Request → IO (Except Response Request)) := none) : IO Running := do
  let some (.v4 address) := Ip.parse config.host
    | throw (IO.userError s!"lanes: {config.host} is not an IPv4 address")
  let identity ← config.tls.mapM fun tls => do IO.mkRef (← Tls.Identity.load tls.cert tls.key)
  Loop.files
  let cores ← Cores.count config
  let pipes ← (Vector.range cores).mapM fun _ => Loop.pipe
  if pipes.any (· == Loop.broken) then
    for pipe in pipes do
      unless pipe == Loop.broken do
        Loop.close pipe.toUInt32
        Loop.close (pipe >>> 32).toUInt32
    throw (IO.userError "lanes: no pipe for a core")
  let ends : Vector (Cores.Feed × UInt32) cores ← pipes.mapM fun (pipe : UInt64) =>
    return ({ pipe := (pipe >>> 32).toUInt32, dealt := ← IO.mkRef 0, left := ← IO.mkRef 0 },
      pipe.toUInt32)
  let feeds := ends.map (·.1)
  let shared : Cores.Shared := {
    phase := ← IO.mkRef 0
    feeds := feeds.toArray, identity
    inflight := ← (Array.range cores).mapM fun _ => IO.mkRef 0, offloaded := ← IO.mkRef 0
    jobs := ← Std.CloseableChannel.new (some (max 1 config.offload_max)) }
  if arrive.isSome then
    for _ in [0:if config.offloadThreads == 0 then cores else config.offloadThreads] do
      discard <| BaseIO.asTask (prio := .dedicated) (Cores.worker shared)
  let root ← Ops.new config.ops
  let mut threads := #[]
  let mut failure := none
  let mut starts := #[]
  for (counts, feed) in ends, index in [0:cores] do
    let started ← IO.Promise.new
    starts := starts.push started
    threads := threads.push
      (← BaseIO.asTask (prio := .dedicated)
        (Cores.thread index cores config bridge backend shared root feed counts.left arrive started))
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
    tick_ms := config.tick_ms, ops := ← root.part }
  if let some e := failure then
    shared.phase.set 1
    acceptor.run
    for thread in threads do IO.wait thread
    Cores.close shared
    throw e
  let port ← Loop.port listener
  let accepting ← BaseIO.asTask (prio := .dedicated) acceptor.run
  let wait : Std.Async.Async Unit := do
    for thread in threads.push accepting do Std.Async.await thread
    Cores.close shared
  let stop : Std.Async.Async Unit := do
    shared.phase.set 1
    wait
  let inFlight := Cores.Shared.sum shared.inflight
  let reloadTls : IO Unit := do
    if let (some tls, some identity) := (config.tls, identity) then
      identity.set (← Tls.Identity.load tls.cert tls.key)
  return {
    listening := port, served := .loops cores, drain := root.drain, inFlight, stop, wait
    connections := shared.held, reloadTls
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

end Lanes.Http
