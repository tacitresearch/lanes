/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Services.Postgres.IO.Db
public import Lanes.Web.IO.Cores
public import Lanes.Lib.Net.Dial

/-!
The typed store's driver on a core's loop (issue #415): what `Driver.call` does on tasks
(`Lanes/Services/Postgres/IO/Db.lean`), done by the thread that read the request, with no task.

A core has connections to PostgreSQL of its own, and a call's attempt runs on one of them. The
core's loop tells this driver when a connection's socket is ready (`Http.Cores.Driver`), and the
driver tells the pure machines and does what they answer. It decides nothing:

- Which call gets which connection, when one is opened and closed, who waits and who is refused
  are `Lanes.Pool.step`'s, as for the pool on tasks. A core's pool is an equal share of the
  store's (`Pool.Config.max`, `waiting_max`), at least one of each.
- What a connection's bytes mean and what is sent are `Postgres.Conn.step`'s.
- What an attempt sends after each reply is `Stage.next`'s, and how it begins `Stage.begin`'s.
- Whether a call tries again and how long it waits first are `Retry.next`'s and
  `Retry.backoff_ms`'s.
- Which ids a call is given is `Ids.Supply`'s, of blocks of the store's `Source`. A core keeps its own supply, of at most as many
  blocks as it has connections. A fetch of a block that fails is an attempt that was dropped:
  the call tries again or fails as `Retry.next` says.

An attempt ends only as `Stage.next` says, so one whose `COMMIT` was sent and whose reply did
not come is `unknown`: nothing here turns a failure into `dropped`.

Deadlines are looked at each tick of the core: a connection that does not open, a request
without its reply (`Client.Config.timeout_ms`, which breaks the connection), and a call without
a connection (`Driver.checkout_ms`).

It connects to one host, in the clear or with TLS as `Conn.step` asks. The certificates to trust
are read once a core, and the socket's bytes go where `Dial.route` says. A host given as a name is
looked up once as the core starts, then again every `Client.Config.resolve_ms` on a thread of its
own, never the core's, and a lookup that finds none keeps the address found before
(`Dial.resolved`). More hosts and a kind of
server to look for are `Lanes/Services/Postgres/IO/Client.lean`'s, which the driver on tasks then
uses (`Postgres.Database`'s `loops` says which).
-/

public section

namespace Lanes.Postgres.Typed

open Lanes.Db Lanes.Http

namespace Core

/-- What an attempt answers: a call's answer, and a live query's version and spans. -/
abbrev Answer (A : Type) := A × Option (Version × List Span)

/-- A live query's result, from what its attempts answered. -/
def watched {A : Type} : Result (Answer A) → Result (A × Version × List Span)
  | .committed (a, some (v, spans)) => .committed (a, v, spans)
  | .committed (_, none) => .failed (.aborted "a live query answered no version")
  | .failed why => .failed why
  | .unknown => .unknown

def answered {A : Type} : Result (Answer A) → Result A
  | .committed (a, _) => .committed a
  | .failed why => .failed why
  | .unknown => .unknown

/-- A call, how each of its attempts begins, and whether it is a live query's
(`Cores.Driver.watch`), between attempts. -/
structure Job (Q A : Type) where
  call : Call Q
  begin : Stage.Next (Answer A)
  live : Bool := false
  /-- Attempts that have ended. -/
  n : Nat := 0

/-- What a call waits for a connection to do. -/
inductive Want (Q A : Type) where
  /-- Fetch a block of ids, for a call that found none held, after `n` fetches that failed. -/
  | ids (call : Call Q) (n : Nat)
  | attempt (job : Job Q A) (request : Request) (stage : Stage (Answer A))
  | prune

/-- What a connection is doing, and the number of the request it waits for. -/
inductive Use (Q A : Type) where
  | idle
  | ids (call : Call Q) (n awaited : Nat)
  | attempt (job : Job Q A) (stage : Stage (Answer A)) (awaited : Nat)
  | prune (awaited : Nat)

structure Line (Q A : Type) where
  socket : UInt32
  cfg : Conn.Config
  conn : Postgres.Conn
  /-- The connection's TLS, and its session once one is made. -/
  phase : Dial.Phase := .clear
  session : Option Tls.Session := none
  /-- The socket has become writable once: it is connected. -/
  connected : Bool := false
  opened : Bool := false
  closed : Bool := false
  next : Nat := 0
  use : Use Q A := .idle
  /-- When the connection began to open, or sent the request it waits for. -/
  since_ms : Nat
  out : ByteArray := .empty
  sent : Nat := 0

inductive Todo (Q A : Type) where
  | pool (event : Lanes.Pool.Event)
  | start (call : Call Q) (first : Nat)
  /-- Draw the call's ids, after `n` fetches of a block that failed. -/
  | draw (call : Call Q) (n : Nat)
  /-- A fetch of a block of ids failed: no connection, or no answer. -/
  | undrawn (call : Call Q) (n : Nat)
  | attempt (job : Job Q A)
  | ended (job : Job Q A) (attempt : Attempt (Answer A))
  | result (call : Call Q) (result : Result (Answer A)) (live : Bool)

end Core

/-- Where a store's connections on a loop go: an address of 4 bytes or 16, or a name, looked up
off the loop. -/
inductive Target where
  | address (bytes : ByteArray)
  | name (name : String)

open Core in
/-- What one core has of a store. Every reference is made on the core's thread but `address`,
which the core's lookups write. -/
structure Core (Q A : Type) where
  store : Driver Q A
  seat : Cores.Seat A
  /-- Where a new connection goes; none before a name was found. -/
  address : IO.Ref (Option ByteArray)
  /-- The certificates the server's must chain to, read once; none in the clear. -/
  trusted : Option Tls.Trusted
  /-- The core's lookups of a name end once this is set. -/
  done : IO.Ref Bool
  policy : Lanes.Pool.Config
  counts : Option Counts
  pool : IO.Ref Lanes.Pool.State
  /-- By the pool's number for the connection. -/
  lines : IO.Ref (Std.HashMap Nat (Line Q A))
  sockets : IO.Ref (Std.HashMap UInt32 Nat)
  /-- The connections that are opening, which the pool has no number for yet. -/
  opening : IO.Ref (List Nat)
  /-- Who waits for a connection, with what for and until when. -/
  clients : IO.Ref (Std.HashMap Nat (Want Q A × Nat))
  fresh : IO.Ref Nat
  /-- What waits to be tried again, each with when: an attempt, or a draw of ids. -/
  retries : IO.Ref (Array (Nat × Todo Q A))
  supply : IO.Ref Ids.Supply
  todo : IO.Ref (Array (Todo Q A))
  announcedWrites : IO.Ref Nat
  pruning : IO.Ref Bool

namespace Core

variable {Q A : Type}

def push (core : Core Q A) (todo : Todo Q A) : BaseIO Unit :=
  core.todo.modify (·.push todo)

def number (core : Core Q A) : BaseIO Nat :=
  core.fresh.modifyGet fun n => (n, n + 1)

def count (core : Core Q A) (q : Q) (f : Tally → Tally) : BaseIO Unit := do
  if let some c := core.counts then c.count (core.store.kind q) f

def random (bytes : USize) : BaseIO (Option Nat) := do
  match ← (Random.randomNat bytes).toBaseIO with
  | .ok n => return some n
  | .error _ => return none

/-! ## A connection -/

def takeLine (core : Core Q A) (id : Nat) : BaseIO (Option (Line Q A)) :=
  core.lines.modifyGet fun lines => (lines[id]?, lines.erase id)

def putLine (core : Core Q A) (id : Nat) (line : Line Q A) : BaseIO Unit :=
  core.lines.modify (·.insert id line)

/-- Close the socket, once. -/
def shut (core : Core Q A) (line : Line Q A) : BaseIO (Line Q A) := do
  if line.closed then return line
  core.sockets.modify (·.erase line.socket)
  core.seat.close line.socket
  return { line with closed := true, out := .empty, sent := 0 }

/-- Write bytes as they are, to a socket that is connected. -/
def writeRaw (line : Line Q A) (bytes : ByteArray) : BaseIO (Option (Line Q A)) := do
  if line.closed || bytes.isEmpty then return some line
  let out := line.out
  let line := { line with out := .empty }
  if !line.connected then return some { line with out := out ++ bytes }
  match ← Cores.push line.socket out line.sent bytes with
  | some (out, sent) => return some { line with out, sent }
  | none => return none

/-- Write what the connection sends: through the session once it is up. -/
def write (line : Line Q A) (bytes : ByteArray) : BaseIO (Option (Line Q A)) := do
  match line.phase with
  | .up =>
    let some sealed ← Channel.encrypt line.session bytes | return none
    writeRaw line sealed
  | .clear | .shaking | .failed => writeRaw line bytes

/-- A session with the server, made from certificates read once, which reads no file. -/
def session (core : Core Q A) : BaseIO (Except String Tls.Session) := do
  let cfg := core.store.pool.cfg
  let some trusted := core.trusted | return .error "no certificates to trust were read"
  let name := cfg.serverName.getD cfg.host
  let chainOnly := match cfg.sslmode with
    | .verifyFull => false
    | .disable | .verifyCa => true
  match ← (Tls.Session.startTrusted trusted name ["postgresql"] chainOnly).toBaseIO with
  | .ok s => return .ok s
  | .error e => return .error (toString e)

/-- A step of the handshake, with what the session has to send written: the new phase, and
what the connection is told of it. -/
def shake (line : Line Q A) (session : Tls.Session) : BaseIO (Line Q A × Option Conn.Event) := do
  let step ← session.handshake.toBaseIO
  let some line ← writeRaw line (← Channel.pending (some session))
    | return ({ line with phase := .failed }, some (.insecure "the server closed the connection"))
  let phase := Dial.shaken (Dial.Shake.of step)
  let line := { line with phase }
  match phase, step with
  | .up, _ =>
    match ← (do return (← session.peer, ← session.alpn)).toBaseIO with
    | .ok (peer, alpn) => return (line, some (.secured (Certificate.endPoint peer) alpn))
    | .error e => return ({ line with phase := .failed }, some (.insecure (toString e)))
  | .failed, .error e => return (line, some (.insecure (toString e)))
  | .failed, .ok _ => return (line, some (.insecure "the handshake failed"))
  | .shaking, _ | .clear, _ => return (line, none)

/-- Do what the connection answered, and what the attempt on it answers to each reply. -/
def run (core : Core Q A) (id : Nat) (line : Line Q A) (actions : List Conn.Action) :
    BaseIO (Line Q A) := do
  let mut line := line
  let mut todo := actions
  repeat
    match todo with
    | [] => break
    | action :: rest =>
      todo := rest
      match action with
      | .send bytes | .query _ bytes =>
        match ← write line bytes with
        | some l => line := l
        | none =>
          let conn := line.conn
          line := { line with conn := {} }
          let (conn, more) := Conn.step line.cfg conn .broken
          line := { line with conn }
          todo := more ++ todo
      | .opened =>
        line := { line with opened := true }
        core.opening.modify (·.erase id)
        core.push (.pool (.opened id))
      | .reply replied reply =>
        match line.use with
        | .idle => pure ()
        | .ids call n awaited =>
          if replied == awaited then
            line := { line with use := .idle }
            core.push (.pool (.checkin id line.conn.reusable))
            match core.store.source.map (·.sequence), reply with
            | some q, .rows r =>
              match Sql.Sequence.fetched r with
              | some first =>
                let used := if core.store.ordered call.request then max 1 core.store.handler.ids else core.store.handler.ids
                core.supply.modify (·.refill core.policy.max first q.block used)
                core.push (.start call first)
              | none => core.push (.undrawn call n)
            | none, _
            | some _, .error _
            | some _, .committed
            | some _, .rolledBack
            | some _, .tooLarge
            | some _, .refused _
            | some _, .stale _
            | some _, .unknown => core.push (.undrawn call n)
        | .attempt job stage awaited =>
          if replied == awaited then
            match stage.next reply with
            | .send request stage =>
              let number := line.next
              let conn := line.conn
              line := { line with conn := {}, use := .idle }
              let (conn, more) := Conn.step line.cfg conn (.submit number request)
              line := { line with conn, next := number + 1, use := .attempt job stage number
                                  since_ms := ← core.seat.now_ms }
              todo := more ++ todo
            | .done attempt =>
              line := { line with use := .idle }
              core.push (.pool (.checkin id line.conn.reusable))
              core.push (.ended job attempt)
        | .prune awaited =>
          if replied == awaited then
            line := { line with use := .idle }
            core.pruning.set false
            core.push (.pool (.checkin id line.conn.reusable))
      | .notified .. => pure ()
      | .startTls =>
        let made ← core.session
        line := { line with phase := Dial.begin made.toOption.isSome, session := made.toOption }
        let mut told : Option Conn.Event := none
        match made with
        | .ok session =>
          let (l, t) ← shake line session
          line := l
          told := t
        | .error why => told := some (.insecure why)
        if let some event := told then
          let conn := line.conn
          line := { line with conn := {} }
          let (conn, more) := Conn.step line.cfg conn event
          line := { line with conn }
          todo := more ++ todo
      | .close _ =>
        if line.use matches .prune _ then
          line := { line with use := .idle }
          core.pruning.set false
        line ← core.shut line
        if line.opened then core.push (.pool (.checkin id false))
        else if (← core.opening.modifyGet fun l => (l.contains id, l.erase id)) then
          core.push (.pool .failed)
  return line

def tell (core : Core Q A) (id : Nat) (line : Line Q A) (event : Conn.Event) :
    BaseIO (Line Q A) := do
  let conn := line.conn
  let line := { line with conn := {} }
  let (conn, actions) := Conn.step line.cfg conn event
  core.run id { line with conn } actions

/-- Keep the connection, unless it has closed and the pool does not hold it. -/
def keep (core : Core Q A) (id : Nat) (line : Line Q A) : BaseIO Unit := do
  unless line.closed && !line.opened do core.putLine id line

/-- Open a connection: the pool is told `opened` when the server is ready for requests, or
`failed`. -/
def open_ (core : Core Q A) : BaseIO Unit := do
  let some address ← core.address.get | return ← core.push (.pool .failed)
  let socket ← Loop.connect address core.store.pool.cfg.port
  if socket == Loop.failed then return ← core.push (.pool .failed)
  if !(← core.seat.watch socket) then
    Loop.close socket
    return ← core.push (.pool .failed)
  let .ok nonceBytes ← (randomBytes 18).toBaseIO
    | do core.seat.close socket; return ← core.push (.pool .failed)
  let id ← core.number
  let nonce := Base64.encode .std nonceBytes
  let cfg := { core.store.pool.cfg.conn with nonce, encryption := core.store.pool.cfg.encryption }
  let (conn, actions) := Conn.start cfg
  core.sockets.modify (·.insert socket id)
  core.opening.modify (id :: ·)
  let line ← core.run id { socket, cfg, conn, since_ms := ← core.seat.now_ms } actions
  core.keep id line

/-- The pool closes a connection: the server is told, and the socket closes. -/
def drop (core : Core Q A) (id : Nat) : BaseIO Unit := do
  if let some line ← core.takeLine id then
    let line ← core.tell id { line with opened := false } .stop
    discard <| core.shut line

/-- Send `request` on a connection the pool gave. `false` if the connection is not there. -/
def submit (core : Core Q A) (id : Nat) (request : Request) (use : Nat → Use Q A) : BaseIO Bool := do
  let some line ← core.takeLine id | return false
  let number := line.next
  let conn := line.conn
  let line := { line with conn := {} }
  let (conn, actions) := Conn.step line.cfg conn (.submit number request)
  let line := { line with conn, next := number + 1, use := use number, since_ms := ← core.seat.now_ms }
  core.keep id (← core.run id line actions)
  return true

def ready (core : Core Q A) (socket : UInt32) (flags : UInt64) : BaseIO Unit := do
  let some id := (← core.sockets.get)[socket]? | return
  let some line ← core.takeLine id | return
  let mut line := line
  if flags &&& 2 != 0 && !line.closed then
    let out := line.out
    line := { line with connected := true, out := .empty }
    match ← Cores.flush line.socket out line.sent with
    | some (out, sent) => line := { line with out, sent }
    | none => line ← core.tell id line .broken
  if flags &&& 1 != 0 then
    repeat
      if line.closed then break
      match Dial.route line.phase, line.session with
      | .handshake, some session =>
        match ← Loop.read line.socket 65536 with
        | .bytes raw =>
          match ← (session.feed raw).toBaseIO with
          | .ok () =>
            let (l, told) ← shake line session
            line := l
            if let some event := told then line ← core.tell id line event
          | .error e => line ← core.tell id { line with phase := .failed } (.insecure (toString e))
        | .again => break
        | .ended => line ← core.tell id line .ended
        | .broken => line ← core.tell id line .broken
      | .conn, _ | .session, _ =>
        let tls := if Dial.route line.phase == .session then line.session else none
        let want := min (line.conn.room line.cfg) 65536
        let got ← Channel.read line.socket tls want.toUSize
        match ← writeRaw line (← Channel.pending tls) with
        | some l => line := l
        | none =>
          line ← core.tell id line .broken
          break
        match got with
        | .bytes b =>
          unless b.isEmpty do line ← core.tell id line (.received b)
          if Channel.drained tls.isSome (flags &&& 4 != 0) want b.size then break
        | .again => break
        | .ended => line ← core.tell id line .ended
        | .broken => line ← core.tell id line .broken
      | .drop, _ | .handshake, none => break
  core.keep id line

/-! ## A call -/

/-- Wait for a connection of the pool, until `checkout_ms` from now. -/
def checkout (core : Core Q A) (want : Want Q A) : BaseIO Unit := do
  let client ← core.number
  core.clients.modify (·.insert client (want, (← core.seat.now_ms) + core.store.checkout_ms))
  core.push (.pool (.checkout client))

def refused (core : Core Q A) : Want Q A → BaseIO Unit
  | .ids call n => core.push (.undrawn call n)
  | .attempt job _ _ => core.push (.ended job .dropped)
  | .prune => core.pruning.set false

/-- Tell the pool `event` and do what it answers. -/
def pooled (core : Core Q A) (event : Lanes.Pool.Event) : BaseIO Unit := do
  let actions ← core.pool.modifyGet fun state =>
    let (state, actions) := Lanes.Pool.step core.policy state event
    (actions, state)
  for action in actions do
    match action with
    | .connect => core.open_
    | .give client conn =>
      match ← core.clients.modifyGet fun m => (m[client]?, m.erase client) with
      | some (want, _) =>
        let sent ← match want, core.store.source.map (·.sequence) with
          | .ids call n, some q => core.submit conn (.statement q.next) (.ids call n)
          | .ids _ _, none => pure false
          | .attempt job request stage, some _
          | .attempt job request stage, none => core.submit conn request (.attempt job stage)
          | .prune, some _
          | .prune, none => core.submit conn (.statement (Live.pruneExcess core.store.announced_max)) .prune
        unless sent do
          core.push (.pool (.checkin conn false))
          core.refused want
      | none => core.push (.pool (.checkin conn true))
    | .refuse client _ =>
      if let some (want, _) ← core.clients.modifyGet fun m => (m[client]?, m.erase client) then
        core.refused want
    | .close conn => core.drop conn

/-- A call with its ids: its context and its transaction, then its first attempt. -/
def start (core : Core Q A) (call : Call Q) (first : Nat) : BaseIO Unit := do
  let some seed ← random 8
    | return ← core.push (.result call (.failed .unavailable) false)
  let ctx := core.store.buildContext call.request (← core.seat.wall_ms) seed.toUInt64 first
  let txn := (·, none) <$> core.store.handler.txnAt ctx call.request
  core.push (.attempt { call, begin := core.store.begin call.request txn })

def attempt (core : Core Q A) (job : Job Q A) : BaseIO Unit := do
  match job.begin with
  | .done attempt => core.push (.ended job attempt)
  | .send request stage => core.checkout (.attempt job request stage)

/-- An attempt has ended: the call's result, or the call waits to try again. -/
def ended (core : Core Q A) (job : Job Q A) (attempt : Attempt (Answer A)) : BaseIO Unit := do
  core.count job.call.request (·.attempted attempt)
  match Retry.next core.store.attempts_max job.n attempt with
  | some result => core.push (.result job.call result job.live)
  | none =>
    let wait := Retry.backoff_ms core.store.backoff_ms core.store.backoffMax_ms job.n ((← random 4).getD 0)
    core.retries.modify (·.push ((← core.seat.now_ms) + wait, .attempt { job with n := job.n + 1 }))

/-- The call's ids, of those the core holds, or of a block it fetches. -/
def draw (core : Core Q A) (call : Call Q) (n : Nat) : BaseIO Unit := do
  let held ← if core.store.ordered call.request then pure none
    else core.supply.modifyGet (·.take core.policy.max core.store.handler.ids)
  match held with
  | some first => core.push (.start call first)
  | none => core.checkout (.ids call n)

/-- A fetch of a block failed, as an attempt without a connection does: the call tries again or
fails by the same rule (`Retry.next` of `dropped`), after the same wait. -/
def undrawn (core : Core Q A) (call : Call Q) (n : Nat) : BaseIO Unit := do
  match Retry.next core.store.attempts_max n (.dropped : Attempt (Answer A)) with
  | some result => core.push (.result call result false)
  | none =>
    let wait := Retry.backoff_ms core.store.backoff_ms core.store.backoffMax_ms n ((← random 4).getD 0)
    core.retries.modify (·.push ((← core.seat.now_ms) + wait, .draw call (n + 1)))

def drain (core : Core Q A) : BaseIO Unit := do
  repeat
    let todo ← core.todo.modifyGet fun t => (t, #[])
    if todo.isEmpty then break
    for item in todo do
      match item with
      | .pool event => core.pooled event
      | .start call first => core.start call first
      | .draw call n => core.draw call n
      | .undrawn call n => core.undrawn call n
      | .attempt job => core.attempt job
      | .ended job attempt => core.ended job attempt
      | .result call result live =>
        if live then
          let r := liveChecked core.store.liveTables (watched result)
          core.count call.request (·.ended r)
          core.seat.watched { id := call.id, result := r }
        else
          core.count call.request (·.ended result)
          core.seat.reply { id := call.id, result := answered result }
          if !core.store.liveTables.isEmpty && (core.store.queries call.request).isNone then
            if result matches .committed _ then
              let n ← core.announcedWrites.modifyGet fun k => (k + 1, k + 1)
              if Live.shouldPrune n then
                let start ← core.pruning.modifyGet fun busy => if busy then (false, true) else (true, true)
                if start then core.checkout .prune

/-- Begin a call: with the ids it is given, once it has them. -/
def call (core : Core Q A) (call : Call Q) : BaseIO Unit := do
  core.count call.request (·.called)
  let ordered := core.store.ordered call.request
  core.push (if core.store.source.isNone then (if ordered then .result call (.failed .unavailable) false else .start call 0)
    else if core.store.handler.ids = 0 && !ordered then .start call 0
    else .draw call 0)
  core.drain

/-- Begin a live query: its one attempt at a time, each reading its snapshot with `BEGIN`. -/
def watch (core : Core Q A) (call : Call Q) : BaseIO Unit := do
  core.count call.request (·.called)
  match core.store.watchTxn call.request with
  | .error why => core.push (.result call (.failed (.aborted why)) true)
  | .ok t =>
    let begin := Driver.liveBegin fun snapshot =>
      (fun (a, v, spans) => (a, some (v, spans))) <$> t snapshot
    core.push (.attempt { call, begin, live := true })
  core.drain

def tick (core : Core Q A) : BaseIO Unit := do
  let now ← core.seat.now_ms
  unless (← core.retries.get).isEmpty do
    let due ← core.retries.modifyGet fun retries => retries.partition (·.1 ≤ now)
    for (_, todo) in due do core.push todo
  let late := (← core.clients.get).fold (init := [])
    fun late client (_, until_ms) => if until_ms ≤ now then client :: late else late
  for client in late do core.push (.pool (.expire client))
  let cfg := core.store.pool.cfg
  let slow := (← core.lines.get).fold (init := []) fun slow id line =>
    let allowed := if line.opened then cfg.timeout_ms else cfg.connectTimeout_ms.getD cfg.timeout_ms
    let waits := !line.opened || !(line.use matches .idle)
    if !line.closed && waits && line.since_ms + allowed ≤ now then id :: slow else slow
  for id in slow do
    if let some line ← core.takeLine id then
      core.keep id (← core.tell id line .broken)
  core.drain

private def finishStopped (core : Core Q A) (replied : IO.Ref (Std.HashSet Nat))
    (call : Call Q) (live : Bool) (res : Result (Answer A)) : BaseIO Unit := do
  let first ← replied.modifyGet fun s =>
    if s.contains call.id then (false, s) else (true, s.insert call.id)
  unless first do return
  if live then
    let r := liveChecked core.store.liveTables (watched res)
    core.count call.request (·.ended r)
    core.seat.watched { id := call.id, result := r }
  else
    core.count call.request (·.ended res)
    core.seat.reply { id := call.id, result := answered res }

private def finishTodo (core : Core Q A) (replied : IO.Ref (Std.HashSet Nat)) : Todo Q A → BaseIO Unit
  | .pool _ => pure ()
  | .start call _ | .draw call _ | .undrawn call _ =>
    core.finishStopped replied call false (.failed .unavailable)
  | .attempt job | .ended job _ =>
    core.finishStopped replied job.call job.live (.failed .unavailable)
  | .result call res live =>
    core.finishStopped replied call live res

def stop (core : Core Q A) : BaseIO Unit := do
  let replied ← IO.mkRef ({} : Std.HashSet Nat)
  let lines := (← core.lines.get).toList
  for (_, line) in lines do
    match line.use with
    | .idle => pure ()
    | .ids call _ _ => core.finishStopped replied call false (.failed .unavailable)
    | .attempt job stage _ =>
      let res : Result (Answer A) := match stage with
        | .commit _ => .unknown
        | .op .. | .text .. | .announce _ | .rollback _ => .failed .unavailable
      core.finishStopped replied job.call job.live res
    | .prune _ => core.pruning.set false
  for (_, (want, _)) in (← core.clients.get).toList do
    match want with
    | .ids call _ => core.finishStopped replied call false (.failed .unavailable)
    | .attempt job _ _ => core.finishStopped replied job.call job.live (.failed .unavailable)
    | .prune => core.pruning.set false
  for (_, item) in ← core.retries.get do core.finishTodo replied item
  for item in ← core.todo.get do core.finishTodo replied item
  for (id, _) in lines do core.drop id
  core.todo.set #[]
  core.retries.set #[]
  core.clients.set {}
  core.opening.set []
  core.pool.set {}

end Core

/-- The address DNS gives `name` now, of 4 bytes or 16, as `Address.preferred` picks it; none
if the lookup fails or finds none. It blocks, so it runs off the loop. -/
def lookup (name : String) : BaseIO (Option ByteArray) :=
  Net.resolveBytes name

/-- After every `every_ms`, at least 100, run `look` on a thread of its own, into `address` as
`Dial.resolved` says, until `done` is set. -/
def lookups (look : BaseIO (Option ByteArray)) (every_ms : Nat) (address : IO.Ref (Option ByteArray))
    (done : IO.Ref Bool) : BaseIO Unit := do
  discard <| IO.asTask (prio := .dedicated) do
    repeat
      let mut waited := 0
      while waited < max 100 every_ms && !(← done.get) do
        IO.sleep 100
        waited := waited + 100
      if ← done.get then break
      let found ← look
      address.modify (Dial.resolved · found)

/-- Where a core connects: an address, or a name looked up by `look` once now and then again
by `lookups` until `done` is set. -/
def resolving (look : String → BaseIO (Option ByteArray)) (target : Target) (every_ms : Nat)
    (done : IO.Ref Bool) : BaseIO (IO.Ref (Option ByteArray)) := do
  match target with
  | .address bytes => IO.mkRef (some bytes)
  | .name name =>
    let address ← IO.mkRef (← look name)
    lookups (look name) every_ms address done
    pure address

/-- Acquire a shared DNS resolver on `pool` for `name`, starting one background thread per host
across all cores. -/
private def acquireResolver (pool : Pool) (name : String) (every_ms : Nat) :
    BaseIO SharedResolver := do
  let existing ← pool.resolvers.modifyGet fun (next, m) =>
    match m[name]? with
    | some (r, refs) => (some r, (next, m.insert name (r, refs + 1)))
    | none => (none, (next, m))
  if let some r := existing then
    return r
  let initial ← lookup name
  let addrRef ← IO.mkRef initial
  let doneRef ← IO.mkRef false
  let (chosen, started) ← pool.resolvers.modifyGet fun (next, m) =>
    match m[name]? with
    | some (r, refs) => ((r, false), (next, m.insert name (r, refs + 1)))
    | none =>
      let fresh : SharedResolver := { id := next, address := addrRef, done := doneRef }
      ((fresh, true), (next + 1, m.insert name (fresh, 1)))
  if started then
    lookups (lookup name) every_ms chosen.address chosen.done
  return chosen

private def releaseResolver (pool : Pool) (name : String) (r : SharedResolver) : BaseIO Unit := do
  let last ← pool.resolvers.modifyGet fun (next, m) =>
    match m[name]? with
    | some (cur, refs) =>
      if cur.id == r.id then
        if refs ≤ 1 then (true, (next, m.erase name))
        else (false, (next, m.insert name (cur, refs - 1)))
      else (false, (next, m))
    | none => (false, (next, m))
  if last then
    r.done.set true

/-- Cancel an in-flight call (`reqId`) on Gate `504` timeout: drop queued retries and expire any
pool waiter waiting for a connection on behalf of `reqId` (#323). -/
def Core.cancel {Q A : Type} (core : Core Q A) (reqId : ReqId) : BaseIO Unit := do
  core.retries.modify fun retries => retries.filter fun (_, item) =>
    match item with
    | .start c _ | .draw c _ | .undrawn c _ | .result c _ _ => c.id != reqId
    | .attempt job | .ended job _ => job.call.id != reqId
    | .pool _ => true
  let waiting := (← core.clients.get).fold (init := ([] : List Nat)) fun acc client (want, _) =>
    let matchesReq := match want with
      | .ids c _ => c.id == reqId
      | .attempt job _ _ => job.call.id == reqId
      | .prune => false
    if matchesReq then client :: acc else acc
  for client in waiting do
    core.push (.pool (.expire client))
  unless waiting.isEmpty do core.drain

/-- The store on a core's loop, its connections to `target`: what `Http.Cores.serveDispatch` gives each
core. With TLS the certificates to trust are read here, once, and a name is looked up off the
loop, every `Client.Config.resolve_ms`, sharing one resolver thread across all cores. -/
def Driver.backend {Q A : Type} (st : Driver Q A) (target : Target) : Cores.Backend Q A :=
  fun seat => do
    let policy : Lanes.Pool.Config := {
      max := max 1 (st.pool.policy.max / seat.cores)
      waiting_max := max 1 (st.pool.policy.waiting_max / seat.cores) }
    let cfg := st.pool.cfg
    let trusted ← if cfg.sslmode == .disable then pure none else some <$> Tls.Trusted.load cfg.trust
    let (address, done, release) ← match target with
      | .address bytes => pure (← IO.mkRef (some bytes), ← IO.mkRef false, pure ())
      | .name name =>
        let r ← acquireResolver st.pool name cfg.resolve_ms
        pure (r.address, r.done, releaseResolver st.pool name r)
    let core : Core Q A := {
      store := st, seat, address, trusted, done, policy
      counts := ← st.counts.mapM (·.part)
      pool := ← IO.mkRef {}, lines := ← IO.mkRef {}, sockets := ← IO.mkRef {}
      opening := ← IO.mkRef [], clients := ← IO.mkRef {}, fresh := ← IO.mkRef 0
      retries := ← IO.mkRef #[], supply := ← IO.mkRef {}, todo := ← IO.mkRef #[]
      announcedWrites := ← IO.mkRef 0, pruning := ← IO.mkRef false }
    return {
      call := core.call
      watch := some core.watch
      cancel := core.cancel
      ready := fun socket flags => do
        core.ready socket flags
        core.drain
      tick := core.tick
      wakeAt := do
        let retries ← core.retries.get
        return retries.foldl (fun earliest retry => some (min (earliest.getD retry.1) retry.1)) none
      stop := do
        release
        core.stop }

end Lanes.Postgres.Typed
