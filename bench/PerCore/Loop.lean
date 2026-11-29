/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lanes
import Lanes.Services.Postgres
import PerCore.Sys
import PerCore.Attempt

/-!
An experiment (issue #403): an application whose logic is a handler, served by a loop a core.

`serve` starts threads, each on a core of its own. A thread listens on a socket of its own on the
shared port, opens its own connections to PostgreSQL, and runs one loop over the readiness of all
its sockets (`PerCore.Sys`). Nothing a request touches leaves its thread: no task, no promise,
no lock, and every reference here is made and used on one thread.

The loop decides nothing. What the bytes of a connection mean is `Http.Conn.step`'s, which
request waits and which is answered `Gate.admit`'s and `Gate.receive`'s, what an admitted request
does `Direct.admitted`'s and `Direct.replied`'s, what goes to PostgreSQL and what its bytes mean
`Postgres.Conn.step`'s, how an attempt goes on `Stage.next`'s, and whether to try again
`Retry.next`'s.

What `serve` is given is read by every thread. A value made while the program runs would be
counted by all of them at once, so `app` is a constant and `config` is a function each thread
calls for a configuration of its own.
-/

namespace PerCore

open Lanes Lanes.Http Lanes.Db Lanes.Postgres

structure Config where
  ipv4 : UInt32 := 0x7F000001
  port : UInt16
  conn : Http.Conn.Config := {}
  gate : GateConfig := {}
  /-- Connections a thread has open at once. -/
  connections_max : Nat := 4096
  tick_ms : Nat := 25
  pgIpv4 : UInt32 := 0x7F000001
  pgPort : UInt16 := 5432
  pg : Postgres.Conn.Config
  /-- Connections to PostgreSQL a thread opens. -/
  pgConns : Nat := 0
  pgTimeout_ms : Nat := 10000
  attempts_max : Nat := 5
  backoff_ms : Nat := 10
  backoffMax_ms : Nat := 200
  /-- Say on stderr, at a thread's first answer, who counts the references to what it holds. -/
  check : Bool := false

structure App (Q A : Type) [DecidableEq Q] [DecidableEq A] where
  bridge : Bridge (Relay.sig Q A)
  /-- A handler that asks for no ids. -/
  handler : Handler Q A

/-- A request of a connection: the connection's socket, which use of that socket it is, and the
request's number on it. -/
structure Who where
  socket : UInt32
  use : Nat
  seq : Nat

structure Line where
  conn : Http.Conn
  use : Nat
  /-- What the socket has not taken, from `sent` on. -/
  out : ByteArray := .empty
  sent : Nat := 0
  /-- The socket may have bytes: no read has yet found it empty. -/
  readable : Bool := true
  closing : Bool := false

structure Job (A : Type) where
  id : ReqId
  txn : Txn A
  /-- Attempts that have ended. -/
  n : Nat := 0

structure Pg (A : Type) where
  socket : UInt32
  conn : Postgres.Conn
  opened : Bool := false
  dead : Bool := false
  /-- In the thread's list of connections with no attempt. -/
  idle : Bool := false
  next : Nat := 0
  /-- The attempt on the connection, where it is, and the number of the request it waits for. -/
  running : Option (Job A × Stage A × Nat) := none
  since_ms : Nat := 0
  out : ByteArray := .empty
  sent : Nat := 0

instance {A : Type} : Inhabited (Pg A) := ⟨{ socket := Sys.failed, conn := {}, dead := true }⟩

inductive Slot where
  | free
  | http (line : Line)
  | pg (index : Nat)
  deriving Inhabited

inductive Work (Q A : Type) where
  | arrive (who : Who) (request : Http.Request)
  | answer (who : Who) (response : Response)
  | reply (answer : ReqId × Response)
  | start (job : Job A)
  | ended (job : Job A) (attempt : Attempt A)

/-- What one thread has. Each reference is made on the thread and never leaves it. -/
structure Core (Q A : Type) [DecidableEq Q] [DecidableEq A] where
  config : Config
  app : App Q A
  loop : UInt32
  listener : UInt32
  /-- By socket. -/
  slots : IO.Ref (Array Slot)
  pgs : IO.Ref (Array (Pg A))
  idle : IO.Ref (Array Nat)
  /-- The attempts waiting for a connection to PostgreSQL. -/
  queued : IO.Ref (Std.Queue (Job A))
  /-- The attempts waiting to be made again, each with when. -/
  retries : IO.Ref (Array (Nat × Job A))
  waiting : IO.Ref (Http.Waiting Who)
  pending : IO.Ref (List ReqId)
  deadlines : IO.Ref (Std.HashMap ReqId Nat)
  count : IO.Ref Http.Conn.Count
  uses : IO.Ref Nat
  work : IO.Ref (Array (Work Q A))
  /-- Sockets left readable by a turn that had read enough of them. -/
  again : IO.Ref (Array UInt32)
  now_ms : IO.Ref Nat
  checked : IO.Ref Bool
  wall_ms : IO.Ref Nat
  date : IO.Ref (Nat × Option String)

variable {Q A : Type} [DecidableEq Q] [DecidableEq A]

/-- Write `bytes` after what waits. What the socket does not take waits; `none` if it is broken. -/
def push (socket : UInt32) (out : ByteArray) (sent : Nat) (bytes : ByteArray) :
    BaseIO (Option (ByteArray × Nat)) := do
  if sent < out.size then return some (out ++ bytes, sent)
  let n ← Sys.write socket bytes 0
  if n == Sys.broken then return none
  return if n.toNat == bytes.size then some (.empty, 0) else some (bytes, n.toNat)

def flush (socket : UInt32) (out : ByteArray) (sent : Nat) : BaseIO (Option (ByteArray × Nat)) := do
  if out.size ≤ sent then return some (.empty, 0)
  let n ← Sys.write socket out sent.toUSize
  if n == Sys.broken then return none
  let sent := sent + n.toNat
  return if sent == out.size then some (.empty, 0) else some (out, sent)

def random (bytes : USize) : BaseIO Nat := do
  match ← (randomBytes bytes).toBaseIO with
  | .ok b => return b.foldl (fun n byte => 256 * n + byte.toNat) 0
  | .error _ => return 0

namespace Core

def take (core : Core Q A) (socket : UInt32) : BaseIO Slot :=
  core.slots.modifyGet fun slots =>
    if socket.toNat < slots.size then slots.swapAt! socket.toNat .free else (.free, slots)

def put (core : Core Q A) (socket : UInt32) (slot : Slot) : BaseIO Unit :=
  core.slots.modify fun slots =>
    let slots := if socket.toNat < slots.size then slots
      else slots ++ Array.replicate (socket.toNat + 1 - slots.size) Slot.free
    slots.set! socket.toNat slot

def todo (core : Core Q A) (work : Work Q A) : BaseIO Unit :=
  core.work.modify (·.push work)

/-! ## A connection of a client -/

def broke (core : Core Q A) (line : Line) : BaseIO Line := do
  let ⟨conn, use, _, _, _, _⟩ := line
  let (conn, _) := Http.Conn.step core.config.conn (← core.now_ms.get) conn .broken
  return { conn, use, readable := false, closing := true }

/-- Tell the connection `event` and do what it answers: its requests are left as work, and its
bytes are written. -/
def react (core : Core Q A) (socket : UInt32) (line : Line) (event : Http.Conn.Event) : BaseIO Line := do
  let ⟨conn, use, out, sent, readable, closing⟩ := line
  let (_, date) ← core.date.get
  let (conn, actions) := Http.Conn.step core.config.conn (← core.now_ms.get) { conn with date } event
  let mut bytes := ByteArray.empty
  let mut closing := closing
  for action in actions do
    match action with
    | .submit seq request => core.todo (.arrive ⟨socket, use, seq⟩ request)
    | .interim _ b | .write _ b | .part _ b => bytes := if bytes.isEmpty then b else bytes ++ b
    | .close | .begin .. | .piece .. | .pull .. | .switch .. => closing := true
  if bytes.isEmpty then return { conn, use, out, sent, readable, closing }
  match ← push socket out sent bytes with
  | some (out, sent) => return { conn, use, out, sent, readable, closing }
  | none => core.broke { conn, use }

/-- Read while the connection wants bytes, the socket has some and takes what is written. -/
def pump (core : Core Q A) (socket : UInt32) (line : Line) : BaseIO Line := do
  let mut line := line
  let mut rounds := 0
  while line.readable && !line.closing && line.out.size ≤ line.sent
      && line.conn.wantsInput core.config.conn do
    if rounds == 16 then
      core.again.modify (·.push socket)
      break
    rounds := rounds + 1
    let want := min (line.conn.room core.config.conn) 65536
    match ← Sys.read socket want.toUSize with
    | .bytes b =>
      if b.size < want then line := { line with readable := false }
      line ← core.react socket line (.received b)
    | .again => line := { line with readable := false }
    | .ended => line ← core.react socket { line with readable := false } .ended
    | .broken => line ← core.react socket { line with readable := false } .broken
  return line

/-- Keep the connection, or close it once what it wrote is sent. -/
def settle (core : Core Q A) (socket : UInt32) (line : Line) : BaseIO Unit := do
  if line.closing && line.out.size ≤ line.sent then
    Sys.close socket
    core.count.modify (·.leave)
  else core.put socket (.http line)

def httpReady (core : Core Q A) (socket : UInt32) (line : Line) (flags : UInt64) : BaseIO Unit := do
  let mut line := line
  if flags &&& 2 != 0 && line.sent < line.out.size then
    match ← flush socket line.out line.sent with
    | some (out, sent) => line := { line with out, sent }
    | none => line ← core.broke line
  if flags &&& 1 != 0 then line := { line with readable := true }
  core.settle socket (← core.pump socket line)

/-- Who counts the references to what a request touches (`Sys.owner`). -/
unsafe def owners (core : Core Q A) (line : Line) (response : Response) : List (String × UInt8) :=
  [("app", Sys.owner (unsafeCast core.app)), ("bridge", Sys.owner (unsafeCast core.app.bridge)),
   ("handler", Sys.owner (unsafeCast core.app.handler)), ("config", Sys.owner (unsafeCast core.config)),
   ("slots", Sys.owner (unsafeCast core.slots)), ("connection", Sys.owner (unsafeCast line.conn)),
   ("buffer", Sys.owner (unsafeCast line.conn.buffer)), ("response", Sys.owner (unsafeCast response))]

@[implemented_by owners]
opaque ownersOf (core : Core Q A) (line : Line) (response : Response) : List (String × UInt8)

def answer (core : Core Q A) (who : Who) (response : Response) : BaseIO Unit := do
  match ← core.take who.socket with
  | .http line =>
    if line.use != who.use then return ← core.put who.socket (.http line)
    if core.config.check && !(← core.checked.get) then
      core.checked.set true
      discard <| (IO.eprintln s!"percore: socket {who.socket}: {ownersOf core line response}").toBaseIO
    let line ← core.react who.socket line (.answered who.seq response)
    core.settle who.socket (← core.pump who.socket line)
  | .pg index => core.put who.socket (.pg index)
  | .free => pure ()

def accepted (core : Core Q A) : BaseIO Unit := do
  repeat
    let socket ← Sys.accept core.listener
    if socket == Sys.failed then break
    let admitted ← core.count.modifyGet (·.admit core.config.connections_max)
    if !admitted then
      Sys.close socket
    else if !(← Sys.add core.loop socket) then
      Sys.close socket
      core.count.modify (·.leave)
    else
      let use ← core.uses.modifyGet fun n => (n, n + 1)
      let line : Line := { conn := { since_ms := ← core.now_ms.get }, use }
      core.settle socket (← core.pump socket line)

/-! ## The gate and the relay -/

def perform (core : Core Q A) (acts : List (Gate.Act (Relay.sig Q A))) : BaseIO Unit := do
  for act in acts do
    match act with
    | .respond id response =>
      if let some who ← core.waiting.modifyGet (·.answer id) then
        core.todo (.answer who response)
    | .forward x =>
      match Direct.admitted core.app.bridge x with
      | .answer a => core.todo (.reply a)
      | .call c =>
        let moment : Moment := { now_ms := ← core.wall_ms.get, seed := (← random 8).toUInt64 }
        let ctx := Ids.context moment 0 core.app.handler.ids
        core.todo (.start { id := c.id, txn := core.app.handler.txnAt ctx c.request })
      | .nothing => pure ()
    | .arm id =>
      let due := (← core.now_ms.get) + core.config.gate.requestTimeout_ms
      core.deadlines.modify (·.insert id due)
    | .disarm id => core.deadlines.modify (·.erase id)

def arrive (core : Core Q A) (who : Who) (request : Http.Request) : BaseIO Unit := do
  let request := core.app.bridge.prepare request
  let id ← core.waiting.modifyGet (·.wait who)
  let acts ← core.pending.modifyGet fun pending =>
    let (pending, acts) :=
      Gate.admit core.config.gate Gate.acts pending id (core.app.bridge.decode id request)
    (acts, pending)
  core.perform acts

def received (core : Core Q A) (answer : ReqId × Response) : BaseIO Unit := do
  let acts ← core.pending.modifyGet fun pending =>
    let (pending, acts) := Gate.receive Gate.acts pending answer
    (acts, pending)
  core.perform acts

def expire (core : Core Q A) (id : ReqId) : BaseIO Unit := do
  let acts ← core.pending.modifyGet fun pending =>
    let (pending, acts) :=
      Gate.step core.app.bridge core.config.gate Gate.acts pending (.expire id)
    (acts, pending)
  core.perform (.disarm id :: acts)

/-- An attempt has ended: the call's result goes to the gate, or the call waits to try again. -/
def ended (core : Core Q A) (job : Job A) (attempt : Attempt A) : BaseIO Unit := do
  match Retry.next core.config.attempts_max job.n attempt with
  | some result =>
    if let some a := Direct.replied core.app.bridge { id := job.id, result } then core.received a
  | none =>
    let wait := Retry.backoff_ms core.config.backoff_ms core.config.backoffMax_ms job.n (← random 4)
    core.retries.modify (·.push ((← core.now_ms.get) + wait, { job with n := job.n + 1 }))

/-! ## A connection to PostgreSQL -/

def takePg (core : Core Q A) (index : Nat) : BaseIO (Pg A) :=
  core.pgs.modifyGet fun pgs => pgs.swapAt! index default

def pgDrop (core : Core Q A) (pg : Pg A) : BaseIO (Pg A) := do
  if pg.dead then return pg
  core.put pg.socket .free
  Sys.close pg.socket
  return { pg with dead := true, out := .empty, sent := 0 }

/-- Do what the connection answered, and what the attempt on it answers to each reply. -/
def pgRun (core : Core Q A) (pg : Pg A) (actions : List Postgres.Conn.Action) : BaseIO (Pg A) := do
  let mut pg := pg
  let mut todo := actions
  repeat
    match todo with
    | [] => break
    | action :: rest =>
      todo := rest
      match action with
      | .send bytes | .query _ bytes =>
        unless pg.dead do
          match ← push pg.socket pg.out pg.sent bytes with
          | some (out, sent) => pg := { pg with out, sent }
          | none =>
            let conn := pg.conn
            pg := { pg with conn := {} }
            let (conn, more) := Postgres.Conn.step core.config.pg conn .broken
            pg := { pg with conn }
            todo := more
      | .opened => pg := { pg with opened := true }
      | .reply id reply =>
        if let some (job, stage, awaited) := pg.running then
          if id == awaited then
            match stage.next reply with
            | .send request stage =>
              let id := pg.next
              let conn := pg.conn
              pg := { pg with conn := {}, running := none }
              let (conn, more) := Postgres.Conn.step core.config.pg conn (.submit id request)
              pg := { pg with conn, next := id + 1, running := some (job, stage, id)
                              since_ms := ← core.now_ms.get }
              todo := more ++ todo
            | .done attempt =>
              pg := { pg with running := none }
              core.todo (.ended job attempt)
      | .close _ | .startTls => pg ← core.pgDrop pg
  return pg

def pgTell (core : Core Q A) (pg : Pg A) (event : Postgres.Conn.Event) : BaseIO (Pg A) := do
  let conn := pg.conn
  let pg := { pg with conn := {} }
  let (conn, actions) := Postgres.Conn.step core.config.pg conn event
  core.pgRun { pg with conn } actions

/-- Put the connection back. One with no attempt on it takes the attempt that waited longest. -/
def pgSettle (core : Core Q A) (index : Nat) (pg : Pg A) : BaseIO Unit := do
  let mut pg := pg
  if !pg.dead && pg.opened && pg.running.isNone && !pg.idle then
    if pg.conn.reusable then
      pg := { pg with idle := true }
      core.idle.modify (·.push index)
      let job ← core.queued.modifyGet fun q =>
        match q.dequeue? with
        | some (job, q) => (some job, q)
        | none => (none, q)
      if let some job := job then core.todo (.start job)
    else pg ← core.pgDrop pg
  core.pgs.modify (·.set! index pg)

def pgOpen (core : Core Q A) (index : Nat) : BaseIO (Pg A) := do
  let socket ← Sys.connect core.config.pgIpv4 core.config.pgPort
  if socket == Sys.failed then return default
  if !(← Sys.add core.loop socket) then
    Sys.close socket
    return default
  core.put socket (.pg index)
  let (conn, actions) := Postgres.Conn.start core.config.pg
  core.pgRun { socket, conn } actions

def pgReady (core : Core Q A) (index : Nat) (flags : UInt64) : BaseIO Unit := do
  let mut pg ← core.takePg index
  if flags &&& 2 != 0 && pg.sent < pg.out.size && !pg.dead then
    match ← flush pg.socket pg.out pg.sent with
    | some (out, sent) => pg := { pg with out, sent }
    | none => pg ← core.pgTell pg .broken
  if flags &&& 1 != 0 then
    repeat
      if pg.dead then break
      let want := min (pg.conn.room core.config.pg) 65536
      match ← Sys.read pg.socket want.toUSize with
      | .bytes b =>
        let short := b.size < want
        pg ← core.pgTell pg (.received b)
        if short then break
      | .again => break
      | .ended => pg ← core.pgTell pg .ended
      | .broken => pg ← core.pgTell pg .broken
  core.pgSettle index pg

/-- Begin an attempt: on a connection with none, or it waits for one. -/
def start (core : Core Q A) (job : Job A) : BaseIO Unit := do
  match Sql.start job.txn with
  | .done attempt => core.todo (.ended job attempt)
  | .first o k =>
    match ← core.idle.modifyGet fun idle => (idle.back?, idle.pop) with
    | none => core.queued.modify (·.enqueue job)
    | some index =>
      let pg ← core.takePg index
      let id := pg.next
      let conn := pg.conn
      let pg := { pg with conn := {}, idle := false }
      let request := Postgres.Request.beginThen (Sql.isolation false) (Sql.statement o)
      let (conn, actions) := Postgres.Conn.step core.config.pg conn (.submit id request)
      let pg := { pg with conn, next := id + 1, running := some (job, .op o k, id)
                          since_ms := ← core.now_ms.get }
      core.pgSettle index (← core.pgRun pg actions)

/-! ## The loop -/

def drain (core : Core Q A) : BaseIO Unit := do
  repeat
    let work ← core.work.modifyGet fun w => (w, #[])
    if work.isEmpty then break
    for w in work do
      match w with
      | .arrive who request => core.arrive who request
      | .answer who response => core.answer who response
      | .reply a => core.received a
      | .start job => core.start job
      | .ended job attempt => core.ended job attempt

def ready (core : Core Q A) (socket : UInt32) (flags : UInt64) : BaseIO Unit := do
  if socket == core.listener then return ← core.accepted
  match ← core.take socket with
  | .http line => core.httpReady socket line flags
  | .pg index =>
    core.put socket (.pg index)
    core.pgReady index flags
  | .free => pure ()

/-- Tell each connection whose deadline has passed, the gate each request whose deadline has,
and each connection to PostgreSQL whose request is late that it broke; open again those that
closed. -/
def tick (core : Core Q A) : BaseIO Unit := do
  let now ← core.now_ms.get
  let sockets := (← core.slots.get).size
  for socket in [0:sockets] do
    let socket := socket.toUInt32
    match ← core.take socket with
    | .http line =>
      let due := Http.Conn.earlier (line.conn.deadline core.config.conn) (line.conn.wakeAt core.config.conn)
      if due.any (· ≤ now) then
        let line ← core.react socket line .tick
        core.settle socket (← core.pump socket line)
      else core.put socket (.http line)
    | .pg index => core.put socket (.pg index)
    | .free => pure ()
  let due := (← core.deadlines.get).fold (init := [])
    fun due id at_ms => if at_ms ≤ now then id :: due else due
  for id in due do core.expire id
  for index in [0:core.config.pgConns] do
    let pg ← core.takePg index
    if pg.dead && !pg.idle then core.pgSettle index (← core.pgOpen index)
    else if !pg.dead && pg.running.isSome && pg.since_ms + core.config.pgTimeout_ms ≤ now then
      core.pgSettle index (← core.pgTell pg .broken)
    else core.pgs.modify (·.set! index pg)

def clock (core : Core Q A) : BaseIO Unit := do
  core.now_ms.set (← IO.monoMsNow)
  let wall ← Log.wallMs
  core.wall_ms.set wall
  if (← core.date.get).1 != wall / 1000 then
    core.date.set (wall / 1000, Http.Conn.httpDate (wall / 1000 * 1000))

def run (core : Core Q A) : BaseIO Unit := do
  let mut events := ByteArray.emptyWithCapacity 2048
  let mut tickAt := 0
  repeat
    let again ← core.again.modifyGet fun a => (a, #[])
    let now ← core.now_ms.get
    let retryAt := (← core.retries.get).foldl (fun t r => min t r.1) (now + core.config.tick_ms)
    let wait := if again.isEmpty then min (retryAt - now) (tickAt - now) else 0
    events ← Sys.wait core.loop events wait.toUInt32
    core.clock
    for socket in again do
      core.ready socket 1
      core.drain
    for i in [0:events.size / 8] do
      let event := Sys.event events i.toUSize
      core.ready (event >>> 8).toUInt32 (event &&& 3)
      core.drain
    let now ← core.now_ms.get
    unless (← core.retries.get).isEmpty do
      let due ← core.retries.modifyGet fun retries => retries.partition (·.1 ≤ now)
      for (_, job) in due do core.todo (.start job)
      core.drain
    if tickAt ≤ now then
      core.tick
      core.drain
      tickAt := now + core.config.tick_ms

end Core

/-- One thread's whole life: its sockets, its connections to PostgreSQL, its loop. -/
def thread (index : Nat) (config : Nat → Config) (app : App Q A) : IO Unit := do
  discard <| Sys.pin index.toUInt32
  let config := config index
  let loop ← Sys.newLoop
  let listener ← Sys.listen config.ipv4 config.port 1024
  if loop == Sys.failed || listener == Sys.failed || !(← Sys.add loop listener) then
    throw (IO.userError s!"percore: thread {index} cannot listen on port {config.port}")
  let core : Core Q A := {
    config, app, loop, listener
    slots := ← IO.mkRef #[], pgs := ← IO.mkRef (Array.replicate config.pgConns default)
    idle := ← IO.mkRef #[], queued := ← IO.mkRef .empty, retries := ← IO.mkRef #[]
    waiting := ← IO.mkRef (Http.Waiting.start (index * 2 ^ 48)), pending := ← IO.mkRef []
    deadlines := ← IO.mkRef {}, count := ← IO.mkRef {}, uses := ← IO.mkRef 0
    work := ← IO.mkRef #[], again := ← IO.mkRef #[], now_ms := ← IO.mkRef 0, checked := ← IO.mkRef false
    wall_ms := ← IO.mkRef 0, date := ← IO.mkRef (0, none) }
  core.clock
  for i in [0:config.pgConns] do
    let pg ← core.pgOpen i
    if pg.dead then throw (IO.userError s!"percore: thread {index} cannot connect to PostgreSQL")
    core.pgSettle i pg
  core.run

/-- Serve `app` on `threads` threads, thread `i` with `config i`, until one of them fails. -/
def serve (threads : Nat) (config : Nat → Config) (app : App Q A) : IO Unit := do
  let tasks ← (List.range threads).mapM fun i =>
    IO.asTask (prio := .dedicated) (thread i config app)
  for task in tasks do
    if let .error e ← IO.wait task then throw e

end PerCore
