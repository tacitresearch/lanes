/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Std.Async
public import Std.Sync.Mutex
public import Lanes.Db.CallFlow
public import Lanes.Lib.Crypto.Certificate
public import Lanes.Lib.Crypto.Random
public import Lanes.Lib.Net.Dial
public import Lanes.Lib.Net.IO.Channel
public import Lanes.Lib.Net.IO.Hint
public import Lanes.Lib.Net.IO.Loop
public import Lanes.Lib.Net.IO.Resolve
public import Lanes.Lib.Net.IO.Tls
public import Lanes.Lib.Pool
public import Lanes.Services.Postgres.Probe
public import Lanes.Services.Postgres.Settings
public import Lanes.Web.IO.Cores

/-!
Unified `Loop`-backed PostgreSQL transport, connection budget, DNS resolver pool, HA multi-host
dialing (`targetSessionAttrs`), out-of-band `CancelRequest`, and the single shared refcounted
background `Loop` thread (`BgLoop`) with an `IO.Promise` bridge for `Async` callers (`Session`,
`Pool`, `Listen`, migrations, and `Db.Worker`).
-/

public section

namespace Lanes.Postgres

open Std Std.Async Lanes.Db Lanes.Http

/-- Clamp a millisecond duration for `Loop.wait` (`epoll_wait`/`kevent`/`wepoll` signed 32-bit ms). -/
def clampWaitMs (ms : Nat) : UInt32 :=
  (min ms 2147483647).toUInt32

/-- Read-round cap per socket readiness wakeup (matches `Http.Cores.pump`) so large query results
never starve HTTP connections sharing the same `Loop`. -/
def readRoundsMax : Nat := 16

/-! ## Environment & configuration (using C `stat(2)` via `Tls.fileMode`, zero subprocesses) -/

/-- The process's environment and files. A file whose mode `stat(2)` cannot give is treated as
world-readable so a password file is refused rather than read unchecked. -/
def Env.io : Env IO where
  var name := IO.getEnv name
  file path := do
    match ← (IO.FS.readFile path).toBaseIO with
    | .ok s => return some s
    | .error _ => return none
  mode path := do
    let info? ← match ← (System.FilePath.metadata path).toBaseIO with
      | .ok i => pure (some i)
      | .error _ => pure none
    let some info := info? | return none
    if System.Platform.isWindows then return some (if info.type == .file then 0o100600 else 0o777)
    if let some m ← Tls.fileMode path then return some m
    return some (if info.type == .file then 0o100777 else 0o777)

def Client.fromEnv (conninfo : String := "") : IO Client.Config := do
  match ← (Settings.read Env.io conninfo).run with
  | .ok s => return .ofSettings s
  | .error why => throw (IO.userError s!"lanes: PostgreSQL: {why}")

def Client.named (conninfo : String := "") : IO Bool := do
  match ← (Settings.named Env.io conninfo).run with
  | .ok named => return named
  | .error why => throw (IO.userError s!"lanes: PostgreSQL: {why}")

/-! ## Shared process-wide connection budget (`Pool.Config.max`) -/

private structure BudgetState where
  openCount : Nat := 0
  wantShed : Nat := 0
  waiters : Array (BaseIO Unit) := #[]

/-- Process-wide connection cap shared by all HTTP core loops and `BgLoop` so total open+opening
PostgreSQL connections never exceed `Pool.Config.max`, while idle cores shed connections on demand
for busy cores (borrowing without 2-conn/core starvation). -/
structure Budget where
  cap : Nat
  private mu : Std.Mutex BudgetState

namespace Budget

def new (cap : Nat) : BaseIO Budget :=
  return { cap := max 1 cap, mu := ← Std.Mutex.new {} }

/-- Reserve one connection slot if below `cap`; otherwise record shedding demand and return `false`. -/
def tryAcquire (b : Budget) (wake : Option (BaseIO Unit) := none) : BaseIO Bool :=
  b.mu.atomically do
    let st ← get
    if st.openCount < b.cap then
      set { st with openCount := st.openCount + 1 }
      return true
    else
      let waiters := match wake with
        | some w => if st.waiters.size < 128 then st.waiters.push w else st.waiters
        | none => st.waiters
      set { st with wantShed := st.wantShed + 1, waiters }
      return false

/-- Release one connection slot and wake any starved core/pool waiting for a slot. -/
def release (b : Budget) : BaseIO Unit := do
  let toWake ← b.mu.atomically do
    let st ← get
    let openCount := st.openCount - 1
    let ws := if openCount < b.cap then st.waiters else #[]
    let waiters := if openCount < b.cap then #[] else st.waiters
    set { st with openCount, waiters }
    return ws
  for w in toWake do w

/-- Claim one pending shed request if another core/pool is waiting for a connection slot. -/
def takeShed (b : Budget) : BaseIO Bool :=
  b.mu.atomically do
    let st ← get
    if st.wantShed > 0 then
      set { st with wantShed := st.wantShed - 1 }
      return true
    else return false

/-- Current number of open + opening connections accounted to this budget. -/
def opened (b : Budget) : BaseIO Nat :=
  b.mu.atomically do return (← get).openCount

end Budget

/-! ## Shared DNS resolvers with clean thread joins -/

structure SharedResolver where
  id : Nat
  address : IO.Ref (Option ByteArray)
  done : IO.Ref Bool
  task : Task (Except IO.Error Unit)

abbrev ResolverTable := IO.Ref (Nat × Std.HashMap String (SharedResolver × Nat))

def lookupHost (name : String) : BaseIO (Option ByteArray) :=
  Net.resolveBytes name

/-- Periodically refresh `address` off-loop until `done` is set, returning the task handle so
callers can join the thread cleanly on stop. -/
def spawnLookups (look : BaseIO (Option ByteArray)) (every_ms : Nat)
    (address : IO.Ref (Option ByteArray)) (done : IO.Ref Bool) :
    BaseIO (Task (Except IO.Error Unit)) :=
  IO.asTask (prio := .dedicated) do
    let interval := max 100 every_ms
    repeat
      let mut waited := 0
      while waited < interval && !(← done.get) do
        IO.sleep 20
        waited := waited + 20
      if ← done.get then break
      let found ← look
      address.modify (Dial.resolved · found)

def acquireResolver (table : ResolverTable) (name : String) (every_ms : Nat) :
    BaseIO SharedResolver := do
  let existing ← table.modifyGet fun (next, m) =>
    match m[name]? with
    | some (r, refs) => (some r, (next, m.insert name (r, refs + 1)))
    | none => (none, (next, m))
  if let some r := existing then return r
  let initial ← lookupHost name
  let addrRef ← IO.mkRef initial
  let doneRef ← IO.mkRef false
  let task ← spawnLookups (lookupHost name) every_ms addrRef doneRef
  let (chosen, duplicate) ← table.modifyGet fun (next, m) =>
    match m[name]? with
    | some (r, refs) => ((r, true), (next, m.insert name (r, refs + 1)))
    | none =>
      let fresh : SharedResolver := { id := next, address := addrRef, done := doneRef, task }
      ((fresh, false), (next + 1, m.insert name (fresh, 1)))
  if duplicate then
    doneRef.set true
    discard <| IO.wait task
  return chosen

def releaseResolver (table : ResolverTable) (name : String) (r : SharedResolver) : BaseIO Unit := do
  let last ← table.modifyGet fun (next, m) =>
    match m[name]? with
    | some (cur, refs) =>
      if cur.id == r.id then
        if refs ≤ 1 then (true, (next, m.erase name))
        else (false, (next, m.insert name (cur, refs - 1)))
      else (false, (next, m))
    | none => (false, (next, m))
  if last then
    r.done.set true
    discard <| IO.wait r.task

/-- Literal address bytes for an IPv4/IPv6 host, or `none` for a DNS hostname. -/
def literalAddress? (host : String) : Option ByteArray :=
  match Address.of host with
  | .ip (.v4 n) => some ⟨((Digits.split 256 4 n.val).map Nat.toUInt8).toArray⟩
  | .ip (.v6 n) => some ⟨((Digits.split 256 16 n.val).map Nat.toUInt8).toArray⟩
  | .name _ => none

/-- Resolved address book for all hosts in a `Client.Config` (literal IPs + shared resolvers). -/
structure HostBook where
  private entries : Std.HashMap String (IO.Ref (Option ByteArray))
  private releaseAll : BaseIO Unit

namespace HostBook

def acquire (table : ResolverTable) (cfg : Client.Config) : BaseIO HostBook := do
  let mut entries : Std.HashMap String (IO.Ref (Option ByteArray)) := {}
  let mut acquired : List (String × SharedResolver) := []
  for t in cfg.targets do
    unless entries.contains t.host do
      match literalAddress? t.host with
      | some bytes =>
        entries := entries.insert t.host (← IO.mkRef (some bytes))
      | none =>
        let r ← acquireResolver table t.host cfg.resolve_ms
        entries := entries.insert t.host r.address
        acquired := (t.host, r) :: acquired
  let releaseAll : BaseIO Unit := do
    for (name, r) in acquired do releaseResolver table name r
  return { entries, releaseAll }

def resolve (hb : HostBook) (host : String) : BaseIO (Option ByteArray) := do
  match hb.entries[host]? with
  | some ref => ref.get
  | none =>
    match literalAddress? host with
    | some b => return some b
    | none => return none

def release (hb : HostBook) : BaseIO Unit := hb.releaseAll

end HostBook

/-! ## Non-blocking `Wire`: HA dialing, TLS, `CancelRequest`, 16-round read cap -/

namespace Wire

/-- An out-of-band non-blocking TCP `CancelRequest` socket on the same `Loop`. -/
structure Cancel where
  socket : UInt32
  bytes : ByteArray
  sent : Nat := 0
  connected : Bool := false
  since_ms : Nat

/-- Start a non-blocking out-of-band `CancelRequest` connection on the loop. -/
def startCancel (watch : UInt32 → BaseIO Bool) (addr : ByteArray) (port : UInt16)
    (bytes : ByteArray) (now_ms : Nat) : BaseIO (Option Cancel) := do
  let socket ← Loop.connect addr port
  if socket == Loop.failed then return none
  if !(← watch socket) then
    Loop.close socket
    return none
  return some { socket, bytes, since_ms := now_ms }

/-- Advance a `CancelRequest` socket; returns `none` once written and closed. -/
def Cancel.step (close : UInt32 → BaseIO Unit) (c : Cancel) (flags : UInt64) :
    BaseIO (Option Cancel) := do
  if flags &&& 4 != 0 then
    close c.socket
    return none
  if flags &&& 2 != 0 then
    match ← Cores.flush c.socket c.bytes c.sent with
    | some (out, sent) =>
      if sent ≥ out.size then
        close c.socket
        return none
      return some { c with connected := true, bytes := out, sent }
    | none =>
      close c.socket
      return none
  return some c

/-- One non-blocking PostgreSQL connection on a `Loop`, carrying its HA failover `dialRest`. -/
structure Line where
  socket : UInt32
  peerAddr : ByteArray
  peerPort : UInt16
  target : Target
  want : TargetSessionAttrs
  dialRest : List (TargetSessionAttrs × Target)
  cfg : Conn.Config
  conn : Conn
  phase : Dial.Phase := .clear
  session : Option Tls.Session := none
  connected : Bool := false
  /-- `true` once authenticated AND (if `want != .any`) `ServerState` probe passed. -/
  opened : Bool := false
  /-- Request id of the in-flight `ServerState.query` probe, if any. -/
  probing : Option Nat := none
  closed : Bool := false
  next : Nat := 0
  since_ms : Nat
  out : ByteArray := .empty
  sent : Nat := 0
  budgetHeld : Bool := false
  lastClosing : Option Closing := none

/-- High-level outcomes emitted by `Wire.run` to its owner (`Core`, `BgLoop`, or `Listen`). -/
inductive Signal where
  | opened
  | reply (id : Nat) (reply : Reply)
  | notified (channel payload : String)
  | failed (why : Option Closing)
  | closed (why : Closing)
  /-- Socket was swapped during HA failover: `(oldSocket, newSocket)`. -/
  | redialed (oldSocket newSocket : UInt32)

def shutSocket (close : UInt32 → BaseIO Unit) (line : Line) : BaseIO Line := do
  if line.closed then return line
  close line.socket
  return { line with closed := true, out := .empty, sent := 0 }

def writeRaw (line : Line) (bytes : ByteArray) : BaseIO (Option Line) := do
  if line.closed || bytes.isEmpty then return some line
  let out := line.out
  let line := { line with out := .empty }
  if !line.connected then return some { line with out := out ++ bytes }
  match ← Cores.push line.socket out line.sent bytes with
  | some (out, sent) => return some { line with out, sent }
  | none => return none

def write (line : Line) (bytes : ByteArray) : BaseIO (Option Line) := do
  match line.phase with
  | .up =>
    let some sealed ← Channel.encrypt line.session bytes | return none
    writeRaw line sealed
  | .clear | .shaking | .failed => writeRaw line bytes

def startTlsSession (clientCfg : Client.Config) (trusted : Option Tls.Trusted) (targetHost : String) :
    BaseIO (Except String Tls.Session) := do
  let some trust := trusted | return .error "no certificates to trust were read"
  let name := clientCfg.serverName.getD targetHost
  let chainOnly := match clientCfg.sslmode with
    | .verifyFull => false
    | .disable | .verifyCa => true
  match ← (Tls.Session.startTrusted trust name ["postgresql"] chainOnly).toBaseIO with
  | .ok s => return .ok s
  | .error e => return .error (toString e)

def shake (line : Line) (session : Tls.Session) : BaseIO (Line × Option Conn.Event) := do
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

/-- Begin dialing the first reachable target in `plan`; returns `none` if no target can start. -/
def dialPlan (watch : UInt32 → BaseIO Bool) (close : UInt32 → BaseIO Unit) (now_ms : Nat)
    (clientCfg : Client.Config) (hosts : HostBook) (plan : List (TargetSessionAttrs × Target))
    (budgetHeld : Bool := false) (lastClosing : Option Closing := none) :
    BaseIO (Option (Line × List Conn.Action)) := do
  let mut rest := plan
  repeat
    match rest with
    | [] => return none
    | (want, target) :: tail =>
      rest := tail
      let some addr ← hosts.resolve target.host | continue
      let socket ← Loop.connect addr target.port
      if socket == Loop.failed then continue
      if !(← watch socket) then
        Loop.close socket
        continue
      let .ok nonceBytes ← (randomBytes 18).toBaseIO
        | do close socket; continue
      let nonce := Base64.encode .std nonceBytes
      let connCfg := { clientCfg.conn with nonce, encryption := clientCfg.encryption,
                                           password := target.password }
      let (conn, actions) := Conn.start connCfg
      let line : Line := {
        socket, peerAddr := addr, peerPort := target.port, target, want, dialRest := tail,
        cfg := connCfg, conn, since_ms := now_ms, budgetHeld, lastClosing }
      return some (line, actions)
  return none

/-- Execute `actions` on `line`, handling TLS handshake, `ServerState` HA probing, and HA failover
to `line.dialRest` when an opening connection fails or does not match `want`. -/
def run (watch : UInt32 → BaseIO Bool) (close : UInt32 → BaseIO Unit) (now_ms : BaseIO Nat)
    (clientCfg : Client.Config) (trusted : Option Tls.Trusted) (hosts : HostBook)
    (line : Line) (actions : List Conn.Action) : BaseIO (Line × Array Signal) := do
  let mut line := line
  let mut todo := actions
  let mut signals : Array Signal := #[]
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
        if line.want == .any then
          line := { line with opened := true }
          signals := signals.push .opened
        else
          let reqId := line.next
          let conn := line.conn
          line := { line with conn := {} }
          let (conn, more) := Conn.step line.cfg conn (.submit reqId (.statement { sql := ServerState.query }))
          line := { line with conn, next := reqId + 1, probing := some reqId, since_ms := ← now_ms }
          todo := more ++ todo
      | .reply replied reply =>
        match line.probing with
        | some probeId =>
          if replied == probeId then
            line := { line with probing := none }
            if (ServerState.ofReply reply).any line.want.accepts then
              line := { line with opened := true }
              signals := signals.push .opened
            else
              let oldSock := line.socket
              let conn := line.conn
              line := { line with conn := {} }
              let (conn, stopActs) := Conn.step line.cfg conn .stop
              for a in stopActs do
                match a with
                | .send b =>
                  match ← write line b with
                  | some l => line := l
                  | none => pure ()
                | .query .. | .startTls | .opened | .reply .. | .notified .. | .close _ => pure ()
              line ← shutSocket close { line with conn }
              match ← dialPlan watch close (← now_ms) clientCfg hosts line.dialRest line.budgetHeld none with
              | some (nextLine, nextActs) =>
                signals := signals.push (.redialed oldSock nextLine.socket)
                line := nextLine
                todo := nextActs
              | none =>
                signals := signals.push (.failed none)
          else
            signals := signals.push (.reply replied reply)
        | none =>
          signals := signals.push (.reply replied reply)
      | .notified ch payload =>
        signals := signals.push (.notified ch payload)
      | .startTls =>
        let made ← startTlsSession clientCfg trusted line.target.host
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
      | .close why =>
        let oldSock := line.socket
        let wasOpened := line.opened
        let dialRest := line.dialRest
        let held := line.budgetHeld
        line ← shutSocket close line
        if wasOpened then
          signals := signals.push (.closed why)
        else if !dialRest.isEmpty then
          match ← dialPlan watch close (← now_ms) clientCfg hosts dialRest held (some why) with
          | some (nextLine, nextActs) =>
            signals := signals.push (.redialed oldSock nextLine.socket)
            line := nextLine
            todo := nextActs
          | none =>
            signals := signals.push (.failed (some why))
        else
          signals := signals.push (.failed (some why))
  return (line, signals)

def tell (watch : UInt32 → BaseIO Bool) (close : UInt32 → BaseIO Unit) (now_ms : BaseIO Nat)
    (clientCfg : Client.Config) (trusted : Option Tls.Trusted) (hosts : HostBook)
    (line : Line) (event : Conn.Event) : BaseIO (Line × Array Signal) := do
  let conn := line.conn
  let line := { line with conn := {} }
  let (conn, actions) := Conn.step line.cfg conn event
  run watch close now_ms clientCfg trusted hosts { line with conn } actions

def submit (watch : UInt32 → BaseIO Bool) (close : UInt32 → BaseIO Unit) (now_ms : BaseIO Nat)
    (clientCfg : Client.Config) (trusted : Option Tls.Trusted) (hosts : HostBook)
    (line : Line) (request : Request) : BaseIO (Line × Nat × Array Signal) := do
  let number := line.next
  let conn := line.conn
  let line := { line with conn := {} }
  let (conn, actions) := Conn.step line.cfg conn (.submit number request)
  let line := { line with conn, next := number + 1, since_ms := ← now_ms }
  let (line, sigs) ← run watch close now_ms clientCfg trusted hosts line actions
  return (line, number, sigs)

/-- Process socket readiness on `line` with a `readRoundsMax` (16-round) cap matching `Cores.pump`.
Returns `(line, signals, hitCap)` where `hitCap = true` means more bytes may remain unread. -/
def ready (watch : UInt32 → BaseIO Bool) (close : UInt32 → BaseIO Unit) (now_ms : BaseIO Nat)
    (clientCfg : Client.Config) (trusted : Option Tls.Trusted) (hosts : HostBook)
    (line : Line) (flags : UInt64) : BaseIO (Line × Array Signal × Bool) := do
  let mut line := line
  let mut signals : Array Signal := #[]
  let mut hitCap := false
  if flags &&& 2 != 0 && !line.closed then
    let out := line.out
    line := { line with connected := true, out := .empty }
    match ← Cores.flush line.socket out line.sent with
    | some (out, sent) => line := { line with out, sent }
    | none =>
      let (l, sigs) ← tell watch close now_ms clientCfg trusted hosts line .broken
      line := l
      signals := signals ++ sigs
  if flags &&& 1 != 0 then
    let mut rounds := 0
    repeat
      if line.closed then break
      if rounds == readRoundsMax then
        hitCap := true
        break
      rounds := rounds + 1
      match Dial.route line.phase, line.session with
      | .handshake, some session =>
        match ← Loop.read line.socket 65536 with
        | .bytes raw =>
          match ← (session.feed raw).toBaseIO with
          | .ok () =>
            let (l, told) ← shake line session
            line := l
            if let some event := told then
              let (l2, sigs) ← tell watch close now_ms clientCfg trusted hosts line event
              line := l2
              signals := signals ++ sigs
          | .error e =>
            let (l, sigs) ← tell watch close now_ms clientCfg trusted hosts
              { line with phase := .failed } (.insecure (toString e))
            line := l
            signals := signals ++ sigs
        | .again => break
        | .ended =>
          let (l, sigs) ← tell watch close now_ms clientCfg trusted hosts line .ended
          line := l
          signals := signals ++ sigs
        | .broken =>
          let (l, sigs) ← tell watch close now_ms clientCfg trusted hosts line .broken
          line := l
          signals := signals ++ sigs
      | .conn, _ | .session, _ =>
        let tls := if Dial.route line.phase == .session then line.session else none
        let want := min (line.conn.room line.cfg) 65536
        let got ← Channel.read line.socket tls want.toUSize
        match ← writeRaw line (← Channel.pending tls) with
        | some l => line := l
        | none =>
          let (l, sigs) ← tell watch close now_ms clientCfg trusted hosts line .broken
          line := l
          signals := signals ++ sigs
          break
        match got with
        | .bytes b =>
          unless b.isEmpty do
            let (l, sigs) ← tell watch close now_ms clientCfg trusted hosts line (.received b)
            line := l
            signals := signals ++ sigs
          if Channel.drained tls.isSome (flags &&& 4 != 0) want b.size then break
        | .again => break
        | .ended =>
          let (l, sigs) ← tell watch close now_ms clientCfg trusted hosts line .ended
          line := l
          signals := signals ++ sigs
        | .broken =>
          let (l, sigs) ← tell watch close now_ms clientCfg trusted hosts line .broken
          line := l
          signals := signals ++ sigs
      | .drop, _ | .handshake, none => break
  return (line, signals, hitCap)

end Wire

/-! ## Single shared refcounted background `Loop` (`BgLoop`) + `IO.Promise` bridge -/

/-- Configuration for a `LISTEN` channel driven directly on `BgLoop` (no dedicated thread). -/
structure ListenSpec where
  client : Client.Config
  listenSql : String
  retry_ms : Nat
  quiet_ms : Nat
  answer_ms : Nat
  heard : String → BaseIO Unit
  listening : BaseIO Unit
  hinted : Hint
  failure : IO.Ref (Option String)

/-- A `Loop`-backed PostgreSQL session usable from `Async` tasks via the `IO.Promise` bridge. -/
structure Session where
  /-- Snapshot of the connection state updated before each `exec`/`connect` promise resolves. -/
  conn : IO.Ref Conn
  private execFn : Request → Async Reply
  private tellFn : Conn.Event → Async Unit
  private notifyFn : Async (Option (String × String))
  private cancelFn : BaseIO Unit
  private closeFn : Async Unit

namespace Session

def exec (s : Session) (r : Request) : Async Reply := s.execFn r

def tell (s : Session) (e : Conn.Event) : Async Unit := s.tellFn e

/-- Wait for the next asynchronous `NOTIFY (channel, payload)` on this session, or `none` if closed. -/
def nextNotification (s : Session) : Async (Option (String × String)) := s.notifyFn

/-- Fire an out-of-band PostgreSQL `CancelRequest` on the unified `Loop` immediately. -/
def cancel (s : Session) : BaseIO Unit := s.cancelFn

def close (s : Session) : Async Unit := s.closeFn

def reusable (s : Session) : BaseIO Bool := return (← s.conn.get).reusable

def backendKey (s : Session) : BaseIO (Option (Nat × Nat)) := return (← s.conn.get).backendKey

end Session

private inductive BgCmd where
  | connect (cfg : Client.Config) (trusted : Option Tls.Trusted) (hosts : HostBook)
      (res : IO.Promise (Except (Option Closing) Session))
  | exec (sid : Nat) (req : Request) (res : IO.Promise Reply)
  | tell (sid : Nat) (event : Conn.Event) (done : IO.Promise Unit)
  | nextNotify (sid : Nat) (res : IO.Promise (Option (String × String)))
  | cancel (sid : Nat)
  | closeSession (sid : Nat) (done : IO.Promise Unit)
  | registerPool (pid : Nat) (cfg : Client.Config) (policy : Lanes.Pool.Config)
      (budget : Budget) (trusted : Option Tls.Trusted) (hosts : HostBook)
      (stateRef : IO.Ref Lanes.Pool.State)
  | poolCheckout (pid : Nat) (deadline_ms : Nat)
      (res : IO.Promise (Except Lanes.Pool.Refusal (Nat × Session)))
  | poolCheckin (pid connId : Nat)
  | poolWake (pid : Nat)
  | poolClose (pid : Nat) (done : IO.Promise Unit)
  | addListener (lid : Nat) (spec : ListenSpec) (trusted : Option Tls.Trusted) (hosts : HostBook)
  | removeListener (lid : Nat) (done : IO.Promise Unit)
  | shutdown

private inductive BgOwner where
  | session (sid : Nat)
  | poolConn (pid connId : Nat)
  | listener (lid : Nat)
  | cancel (cid : Nat)

private structure BgSession where
  cfg : Client.Config
  trusted : Option Tls.Trusted
  hosts : HostBook
  line : Wire.Line
  connRef : IO.Ref Conn
  connectPromise : Option (IO.Promise (Except (Option Closing) Session)) := none
  inflight : Option (Nat × IO.Promise Reply) := none
  notifications : Array (String × String) := #[]
  notifyWaiter : Option (IO.Promise (Option (String × String))) := none
  poolOwner : Option (Nat × Nat) := none
  standalone : Bool := false

private structure BgPool where
  pid : Nat
  cfg : Client.Config
  policy : Lanes.Pool.Config
  budget : Budget
  trusted : Option Tls.Trusted
  hosts : HostBook
  stateRef : IO.Ref Lanes.Pool.State
  closed : Bool := false
  /-- Pool connId → BgSession sid. -/
  conns : Std.HashMap Nat Nat := {}
  /-- Waiting checkout clientId → (promise, deadline_ms). -/
  waiters : Std.HashMap Nat (IO.Promise (Except Lanes.Pool.Refusal (Nat × Session)) × Nat) := {}
  /-- Connections deferred because global `Budget` was full (waiting for idle shed). -/
  deferredOpens : Nat := 0

private inductive BgListenPhase where
  | idle (retryAt_ms : Nat)
  | connecting (line : Wire.Line)
  | subscribing (line : Wire.Line) (reqId : Nat)
  | active (line : Wire.Line) (probe : Listen.Probe) (probeReq : Option Nat)

private structure BgListener where
  lid : Nat
  spec : ListenSpec
  trusted : Option Tls.Trusted
  hosts : HostBook
  phase : BgListenPhase

private structure BgState where
  loopFd : UInt32
  pipeRead : UInt32
  pipeWrite : UInt32
  nextId : Nat := 1
  sockets : Std.HashMap UInt32 BgOwner := {}
  sessions : Std.HashMap Nat BgSession := {}
  pools : Std.HashMap Nat BgPool := {}
  listeners : Std.HashMap Nat BgListener := {}
  cancels : Std.HashMap Nat Wire.Cancel := {}
  moreReadable : Array (UInt32 × UInt64) := #[]
  stopping : Bool := false

private structure BgGate where
  inbox : Array BgCmd := #[]
  worker : Option (Task (Except IO.Error Unit)) := none

private structure BgRuntime where
  loopFd : UInt32
  pipeRead : UInt32
  pipeWrite : UInt32
  stRef : IO.Ref BgState
  gate : Std.Mutex BgGate

private local instance : Nonempty Reply := ⟨.unknown⟩
private local instance : Nonempty Lanes.Pool.Refusal := ⟨.unavailable⟩
private local instance : Nonempty (Except Lanes.Pool.Refusal (Nat × Session)) := ⟨.error .unavailable⟩

private structure BgManager where
  runtime : Option BgRuntime := none
  refs : Nat := 0
  nextId : Nat := 1
  deriving Inhabited

private initialize bgManager : Std.Mutex BgManager ← Std.Mutex.new {}

private def awaitPromise {α : Type} (p : IO.Promise α) (fallback : α) : Async α := do
  match ← Net.resolved p with
  | some v => return v
  | none => return fallback

private partial def bgLoopMain (rt : BgRuntime) (sendCmd : BgCmd → BaseIO Unit)
    (releaseSelf : BaseIO Unit) : IO Unit := do
  let loopFd := rt.loopFd
  let pipeRead := rt.pipeRead
  let pipeWrite := rt.pipeWrite
  let stRef := rt.stRef
  let watch : UInt32 → BaseIO Bool := fun s => Loop.add loopFd s
  let closeSock : UInt32 → BaseIO Unit := fun s => do
    stRef.modify fun st => { st with sockets := st.sockets.erase s }
    Loop.close s
  let freshId : BaseIO Nat :=
    stRef.modifyGet fun st => (st.nextId, { st with nextId := st.nextId + 1 })
  let fireCancel (line : Wire.Line) : BaseIO Unit := do
    if let some bytes := line.conn.cancelBytes then
      let now ← IO.monoMsNow
      if let some c ← Wire.startCancel watch line.peerAddr line.peerPort bytes now then
        let cid ← freshId
        stRef.modify fun st =>
          { st with cancels := st.cancels.insert cid c
                    sockets := st.sockets.insert c.socket (.cancel cid) }
  let mkSessionHandle (sid : Nat) (connRef : IO.Ref Conn) (standalone : Bool) : BaseIO Session := do
    let closedRef ← IO.mkRef false
    return {
      conn := connRef
      execFn := fun req => do
        let p ← IO.Promise.new
        sendCmd (.exec sid req p)
        awaitPromise p .unknown
      tellFn := fun ev => do
        let done ← IO.Promise.new
        sendCmd (.tell sid ev done)
        awaitPromise done ()
      notifyFn := do
        let p ← IO.Promise.new
        sendCmd (.nextNotify sid p)
        awaitPromise p none
      cancelFn := sendCmd (.cancel sid)
      closeFn := do
        if standalone then
          let first ← closedRef.modifyGet fun c => if c then (false, true) else (true, true)
          if first then
            let done ← IO.Promise.new
            sendCmd (.closeSession sid done)
            awaitPromise done ()
            releaseSelf }
  let releaseBudget (b : Budget) (line : Wire.Line) : BaseIO Wire.Line := do
    if line.budgetHeld then
      b.release
      return { line with budgetHeld := false }
    return line
  let handlePoolSignalsWith (onPoolEvent : Lanes.Pool.Event → BaseIO Unit)
      (pid connId sid : Nat) (line : Wire.Line) (sigs : Array Wire.Signal) : BaseIO Unit := do
    let mut line := line
    let mut died := false
    let mut openedNow := false
    for sig in sigs do
      match sig with
      | .redialed oldSock newSock =>
        stRef.modify fun st =>
          { st with sockets := (st.sockets.erase oldSock).insert newSock (.poolConn pid connId) }
      | .opened =>
        openedNow := true
      | .reply replied r =>
        let prom? ← stRef.modifyGet fun st =>
          match st.sessions[sid]? with
          | some bs =>
            match bs.inflight with
            | some (wantId, prom) =>
              if wantId == replied then
                (some (bs.connRef, prom), { st with sessions := st.sessions.insert sid { bs with line, inflight := none } })
              else (none, st)
            | none => (none, st)
          | none => (none, st)
        if let some (connRef, prom) := prom? then
          connRef.set line.conn
          prom.resolve r
      | .notified .. => pure ()
      | .failed _ =>
        died := true
      | .closed _ =>
        died := true
    if died then
      let cleanup? ← stRef.modifyGet fun st =>
        let bs? := st.sessions[sid]?
        let budget? := st.pools[pid]?.map (·.budget)
        let pools := match st.pools[pid]? with
          | some p => st.pools.insert pid { p with conns := p.conns.erase connId }
          | none => st.pools
        ((bs?, budget?), { st with pools, sessions := st.sessions.erase sid })
      let (bs?, budget?) := cleanup?
      let line' ← Wire.shutSocket closeSock line
      if let some b := budget? then discard <| releaseBudget b line'
      if let some bs := bs? then
        bs.connRef.set line'.conn
        if let some (_, prom) := bs.inflight then prom.resolve .unknown
      if line.opened then onPoolEvent (.checkin connId false)
      else onPoolEvent .failed
    else
      stRef.modify fun st =>
        match st.sessions[sid]? with
        | some bs => { st with sessions := st.sessions.insert sid { bs with line } }
        | none => st
      if openedNow then
        if let some bs := (← stRef.get).sessions[sid]? then bs.connRef.set line.conn
        onPoolEvent (.opened connId)
  let rec poolStep (pid : Nat) (event : Lanes.Pool.Event) : BaseIO Unit := do
    let some pool := (← stRef.get).pools[pid]? | return
    let actions ← pool.stateRef.modifyGet fun s =>
      let (s', acts) := Lanes.Pool.step pool.policy s event
      (acts, s')
    for act in actions do
      match act with
      | .connect =>
        let some pool := (← stRef.get).pools[pid]? | continue
        if pool.closed then
          poolStep pid .failed
        else
          let wake : BaseIO Unit := sendCmd (.poolWake pid)
          if ← pool.budget.tryAcquire (some wake) then
            let now ← IO.monoMsNow
            match ← Wire.dialPlan watch closeSock now pool.cfg pool.hosts pool.cfg.dialPlan true with
            | none =>
              pool.budget.release
              poolStep pid .failed
            | some (line, initActs) =>
              let connId ← freshId
              let sid ← freshId
              let connRef ← IO.mkRef line.conn
              stRef.modify fun st =>
                let pool := match st.pools[pid]? with
                  | some p => { p with conns := p.conns.insert connId sid }
                  | none => pool
                { st with pools := st.pools.insert pid pool
                          sockets := st.sockets.insert line.socket (.poolConn pid connId)
                          sessions := st.sessions.insert sid
                            { cfg := pool.cfg, trusted := pool.trusted, hosts := pool.hosts,
                              line, connRef, poolOwner := some (pid, connId) } }
              let (line', sigs) ← Wire.run watch closeSock IO.monoMsNow pool.cfg pool.trusted pool.hosts line initActs
              handlePoolSignalsWith (poolStep pid) pid connId sid line' sigs
          else
            stRef.modify fun st =>
              match st.pools[pid]? with
              | some p => { st with pools := st.pools.insert pid { p with deferredOpens := p.deferredOpens + 1 } }
              | none => st
      | .give client connId =>
        let waiter? ← stRef.modifyGet fun st =>
          match st.pools[pid]? with
          | some p =>
            match p.waiters[client]? with
            | some (prom, _) =>
              let p' := { p with waiters := p.waiters.erase client }
              (some (prom, p.conns[connId]?), { st with pools := st.pools.insert pid p' })
            | none => (none, st)
          | none => (none, st)
        match waiter? with
        | some (prom, some sid) =>
          match (← stRef.get).sessions[sid]? with
          | some bs =>
            bs.connRef.set bs.line.conn
            let h ← mkSessionHandle sid bs.connRef false
            prom.resolve (.ok (connId, h))
          | none =>
            poolStep pid (.checkin connId false)
            prom.resolve (.error .unavailable)
        | some (prom, none) =>
          poolStep pid (.checkin connId false)
          prom.resolve (.error .unavailable)
        | none =>
          poolStep pid (.checkin connId true)
      | .refuse client why =>
        let waiter? ← stRef.modifyGet fun st =>
          match st.pools[pid]? with
          | some p =>
            match p.waiters[client]? with
            | some (prom, _) =>
              (some prom, { st with pools := st.pools.insert pid { p with waiters := p.waiters.erase client } })
            | none => (none, st)
          | none => (none, st)
        if let some prom := waiter? then prom.resolve (.error why)
      | .close connId =>
        let target? ← stRef.modifyGet fun st =>
          match st.pools[pid]? with
          | some p =>
            match p.conns[connId]? with
            | some sid =>
              let bs? := st.sessions[sid]?
              let p' := { p with conns := p.conns.erase connId }
              (some (p.budget, sid, bs?), { st with pools := st.pools.insert pid p', sessions := st.sessions.erase sid })
            | none => (none, st)
          | none => (none, st)
        if let some (budget, _, some bs) := target? then
          let (line', _) ← Wire.tell watch closeSock IO.monoMsNow bs.cfg bs.trusted bs.hosts bs.line .stop
          let line' ← Wire.shutSocket closeSock line'
          discard <| releaseBudget budget line'
          bs.connRef.set line'.conn
          if let some (_, prom) := bs.inflight then prom.resolve .unknown
  let handlePoolSignals (pid connId sid : Nat) (line : Wire.Line) (sigs : Array Wire.Signal) : BaseIO Unit :=
    handlePoolSignalsWith (poolStep pid) pid connId sid line sigs
  let handleStandaloneSignals (sid : Nat) (line : Wire.Line) (sigs : Array Wire.Signal) : BaseIO Unit := do
    let mut line := line
    let mut ended : Option (Option Closing) := none
    for sig in sigs do
      match sig with
      | .redialed oldSock newSock =>
        stRef.modify fun st =>
          { st with sockets := (st.sockets.erase oldSock).insert newSock (.session sid) }
      | .opened =>
        let prom? ← stRef.modifyGet fun st =>
          match st.sessions[sid]? with
          | some bs =>
            (bs.connectPromise.map (bs.connRef, ·),
             { st with sessions := st.sessions.insert sid { bs with line, connectPromise := none } })
          | none => (none, st)
        if let some (connRef, prom) := prom? then
          connRef.set line.conn
          let h ← mkSessionHandle sid connRef true
          prom.resolve (.ok h)
      | .reply replied r =>
        let prom? ← stRef.modifyGet fun st =>
          match st.sessions[sid]? with
          | some bs =>
            match bs.inflight with
            | some (wantId, prom) =>
              if wantId == replied then
                (some (bs.connRef, prom), { st with sessions := st.sessions.insert sid { bs with line, inflight := none } })
              else (none, st)
            | none => (none, st)
          | none => (none, st)
        if let some (connRef, prom) := prom? then
          connRef.set line.conn
          prom.resolve r
      | .notified channel payload =>
        let waiter? ← stRef.modifyGet fun st =>
          match st.sessions[sid]? with
          | some bs =>
            match bs.notifyWaiter with
            | some p =>
              (some p, { st with sessions := st.sessions.insert sid { bs with notifyWaiter := none } })
            | none =>
              let notes := if bs.notifications.size < 64 then bs.notifications.push (channel, payload) else bs.notifications
              (none, { st with sessions := st.sessions.insert sid { bs with notifications := notes } })
          | none => (none, st)
        if let some p := waiter? then p.resolve (some (channel, payload))
      | .failed why => ended := some why
      | .closed why => ended := some (some why)
    match ended with
    | some why =>
      let bs? ← stRef.modifyGet fun st => (st.sessions[sid]?, { st with sessions := st.sessions.erase sid })
      let line' ← Wire.shutSocket closeSock line
      if let some bs := bs? then
        bs.connRef.set line'.conn
        if let some prom := bs.connectPromise then
          prom.resolve (.error why)
          bs.hosts.release
        if let some (_, prom) := bs.inflight then prom.resolve .unknown
        if let some p := bs.notifyWaiter then p.resolve none
    | none =>
      stRef.modify fun st =>
        match st.sessions[sid]? with
        | some bs => { st with sessions := st.sessions.insert sid { bs with line } }
        | none => st
  let handleListenSignals (lid : Nat) (line : Wire.Line) (sigs : Array Wire.Signal) : BaseIO Unit := do
    let some ls := (← stRef.get).listeners[lid]? | do discard <| Wire.shutSocket closeSock line; return
    let mut line := line
    let mut phase := ls.phase
    let mut lost : Option String := none
    for sig in sigs do
      match sig with
      | .redialed oldSock newSock =>
        stRef.modify fun st =>
          { st with sockets := (st.sockets.erase oldSock).insert newSock (.listener lid) }
      | .opened =>
        let (l', reqId, moreSigs) ← Wire.submit watch closeSock IO.monoMsNow ls.spec.client ls.trusted ls.hosts line
          (.statement { sql := ls.spec.listenSql })
        line := l'
        phase := .subscribing line reqId
        for ms in moreSigs do
          match ms with
          | .notified _ payload => ls.spec.heard payload; ls.spec.hinted.give
          | .closed why => lost := some s!"closed: {repr why}"
          | .failed why => lost := some s!"no session: {repr why}"
          | .redialed .. | .opened | .reply .. => pure ()
      | .reply replied reply =>
        match phase with
        | .subscribing _ reqId =>
          if replied == reqId then
            match reply with
            | .rows _ =>
              ls.spec.failure.set none
              ls.spec.listening
              ls.spec.hinted.give
              phase := .active line (Listen.Probe.quiet (← IO.monoMsNow)) none
            | .error fields =>
              lost := some s!"LISTEN refused: {repr fields}"
            | .batchRows _ | .committed | .rolledBack | .tooLarge | .refused _ | .stale _ | .unknown =>
              lost := some s!"LISTEN failed: {repr reply}"
        | .active _ pr probeReq =>
          let pr' := pr.heard (← IO.monoMsNow)
          let nextReq := if probeReq == some replied then none else probeReq
          phase := .active line pr' nextReq
        | .connecting _ | .idle _ => pure ()
      | .notified _ payload =>
        ls.spec.heard payload
        ls.spec.hinted.give
        match phase with
        | .active _ pr probeReq => phase := .active line (pr.heard (← IO.monoMsNow)) probeReq
        | .connecting _ | .subscribing _ _ | .idle _ => pure ()
      | .failed why =>
        lost := some s!"no session: {repr why}"
      | .closed why =>
        lost := some s!"closed: {repr why}"
    match lost with
    | some msg =>
      ls.spec.failure.set (some msg)
      discard <| Wire.shutSocket closeSock line
      let now ← IO.monoMsNow
      stRef.modify fun st =>
        match st.listeners[lid]? with
        | some cur => { st with listeners := st.listeners.insert lid { cur with phase := .idle (now + cur.spec.retry_ms) } }
        | none => st
    | none =>
      let nextPhase := match phase with
        | .connecting _ => .connecting line
        | .subscribing _ reqId => .subscribing line reqId
        | .active _ pr probeReq => .active line pr probeReq
        | .idle t => .idle t
      stRef.modify fun st =>
        match st.listeners[lid]? with
        | some cur => { st with listeners := st.listeners.insert lid { cur with phase := nextPhase } }
        | none => st
  let startListenerDial (lid : Nat) : BaseIO Unit := do
    let some ls := (← stRef.get).listeners[lid]? | return
    let now ← IO.monoMsNow
    match ← Wire.dialPlan watch closeSock now ls.spec.client ls.hosts ls.spec.client.dialPlan false with
    | none =>
      ls.spec.failure.set (some "no session: none")
      stRef.modify fun st =>
        { st with listeners := st.listeners.insert lid { ls with phase := .idle (now + ls.spec.retry_ms) } }
    | some (line, initActs) =>
      stRef.modify fun st =>
        { st with sockets := st.sockets.insert line.socket (.listener lid)
                  listeners := st.listeners.insert lid { ls with phase := .connecting line } }
      let (line', sigs) ← Wire.run watch closeSock IO.monoMsNow ls.spec.client ls.trusted ls.hosts line initActs
      handleListenSignals lid line' sigs
  let processCmd (cmd : BgCmd) : BaseIO Unit := do
    match cmd with
    | .connect cfg trusted hosts prom =>
      let now ← IO.monoMsNow
      match ← Wire.dialPlan watch closeSock now cfg hosts cfg.dialPlan false with
      | none =>
        prom.resolve (.error none)
        hosts.release
      | some (line, initActs) =>
        let sid ← freshId
        let connRef ← IO.mkRef line.conn
        stRef.modify fun st =>
          { st with sockets := st.sockets.insert line.socket (.session sid)
                    sessions := st.sessions.insert sid
                      { cfg, trusted, hosts, line, connRef, connectPromise := some prom, standalone := true } }
        let (line', sigs) ← Wire.run watch closeSock IO.monoMsNow cfg trusted hosts line initActs
        handleStandaloneSignals sid line' sigs
    | .exec sid req prom =>
      let bs? := (← stRef.get).sessions[sid]?
      match bs? with
      | none => prom.resolve (.refused .notReady)
      | some bs =>
        if bs.line.closed || !bs.line.opened then
          bs.connRef.set bs.line.conn
          prom.resolve (.refused .notReady)
        else
          let (line', reqId, sigs) ← Wire.submit watch closeSock IO.monoMsNow bs.cfg bs.trusted bs.hosts bs.line req
          stRef.modify fun st =>
            match st.sessions[sid]? with
            | some cur => { st with sessions := st.sessions.insert sid { cur with line := line', inflight := some (reqId, prom) } }
            | none => st
          match bs.poolOwner with
          | some (pid, connId) => handlePoolSignals pid connId sid line' sigs
          | none => handleStandaloneSignals sid line' sigs
    | .tell sid ev done =>
      if let some bs := (← stRef.get).sessions[sid]? then
        let (line', sigs) ← Wire.tell watch closeSock IO.monoMsNow bs.cfg bs.trusted bs.hosts bs.line ev
        bs.connRef.set line'.conn
        match bs.poolOwner with
        | some (pid, connId) => handlePoolSignals pid connId sid line' sigs
        | none => handleStandaloneSignals sid line' sigs
      done.resolve ()
    | .nextNotify sid prom =>
      let imm? ← stRef.modifyGet fun st =>
        match st.sessions[sid]? with
        | some bs =>
          if h : 0 < bs.notifications.size then
            let head := bs.notifications[0]
            let rest := bs.notifications.extract 1 bs.notifications.size
            (some (some head), { st with sessions := st.sessions.insert sid { bs with notifications := rest } })
          else if bs.line.closed then
            (some none, st)
          else
            (none, { st with sessions := st.sessions.insert sid { bs with notifyWaiter := some prom } })
        | none => (some none, st)
      if let some v := imm? then prom.resolve v
    | .cancel sid =>
      if let some bs := (← stRef.get).sessions[sid]? then
        fireCancel bs.line
    | .closeSession sid done =>
      let bs? ← stRef.modifyGet fun st => (st.sessions[sid]?, { st with sessions := st.sessions.erase sid })
      if let some bs := bs? then
        let (line', _) ← Wire.tell watch closeSock IO.monoMsNow bs.cfg bs.trusted bs.hosts bs.line .stop
        let line' ← Wire.shutSocket closeSock line'
        bs.connRef.set line'.conn
        if let some (_, prom) := bs.inflight then prom.resolve .unknown
        if let some p := bs.notifyWaiter then p.resolve none
        if bs.standalone then bs.hosts.release
      done.resolve ()
    | .registerPool pid cfg policy budget trusted hosts stateRef =>
      stRef.modify fun st =>
        { st with pools := st.pools.insert pid { pid, cfg, policy, budget, trusted, hosts, stateRef } }
    | .poolCheckout pid deadline_ms prom =>
      let some pool := (← stRef.get).pools[pid]? | do prom.resolve (.error .unavailable); return
      if pool.closed then
        prom.resolve (.error .unavailable)
        return
      let clientId ← freshId
      let due := (← IO.monoMsNow) + deadline_ms
      stRef.modify fun st =>
        match st.pools[pid]? with
        | some p => { st with pools := st.pools.insert pid { p with waiters := p.waiters.insert clientId (prom, due) } }
        | none => st
      poolStep pid (.checkout clientId)
    | .poolCheckin pid connId =>
      let st ← stRef.get
      let some pool := st.pools[pid]? | return
      let reusable ← match pool.conns[connId]?.bind fun sid => st.sessions[sid]? with
        | some bs =>
          if pool.closed then pure false
          else if !bs.line.conn.reusable then pure false
          else if ← pool.budget.takeShed then pure false
          else pure true
        | none => pure false
      poolStep pid (.checkin connId reusable)
    | .poolWake pid =>
      let deferred ← stRef.modifyGet fun st =>
        match st.pools[pid]? with
        | some p =>
          if p.deferredOpens > 0 && !p.closed then
            (p.deferredOpens, { st with pools := st.pools.insert pid { p with deferredOpens := 0 } })
          else (0, st)
        | none => (0, st)
      for _ in [0:deferred] do
        let some pool := (← stRef.get).pools[pid]? | break
        if pool.closed then
          poolStep pid .failed
        else
          let wake : BaseIO Unit := sendCmd (.poolWake pid)
          if ← pool.budget.tryAcquire (some wake) then
            let now ← IO.monoMsNow
            match ← Wire.dialPlan watch closeSock now pool.cfg pool.hosts pool.cfg.dialPlan true with
            | none =>
              pool.budget.release
              poolStep pid .failed
            | some (line, initActs) =>
              let connId ← freshId
              let sid ← freshId
              let connRef ← IO.mkRef line.conn
              stRef.modify fun st =>
                let pool := match st.pools[pid]? with
                  | some p => { p with conns := p.conns.insert connId sid }
                  | none => pool
                { st with pools := st.pools.insert pid pool
                          sockets := st.sockets.insert line.socket (.poolConn pid connId)
                          sessions := st.sessions.insert sid
                            { cfg := pool.cfg, trusted := pool.trusted, hosts := pool.hosts,
                              line, connRef, poolOwner := some (pid, connId) } }
              let (line', sigs) ← Wire.run watch closeSock IO.monoMsNow pool.cfg pool.trusted pool.hosts line initActs
              handlePoolSignals pid connId sid line' sigs
          else
            stRef.modify fun st =>
              match st.pools[pid]? with
              | some p => { st with pools := st.pools.insert pid { p with deferredOpens := p.deferredOpens + 1 } }
              | none => st
    | .poolClose pid done =>
      let pool? ← stRef.modifyGet fun st =>
        match st.pools[pid]? with
        | some p =>
          let p' := { p with closed := true, deferredOpens := 0, waiters := {} }
          (some p, { st with pools := st.pools.insert pid p' })
        | none => (none, st)
      if let some p := pool? then
        for (_, (prom, _)) in p.waiters.toList do prom.resolve (.error .unavailable)
        let idle := (← p.stateRef.modifyGet fun s => (s.idle, { s with idle := [], waiting := [] }))
        for connId in idle do
          if let some sid := p.conns[connId]? then
            let bs? ← stRef.modifyGet fun st =>
              let pools := match st.pools[pid]? with
                | some cur => st.pools.insert pid { cur with conns := cur.conns.erase connId }
                | none => st.pools
              (st.sessions[sid]?, { st with pools, sessions := st.sessions.erase sid })
            if let some bs := bs? then
              let (line', _) ← Wire.tell watch closeSock IO.monoMsNow bs.cfg bs.trusted bs.hosts bs.line .stop
              let line' ← Wire.shutSocket closeSock line'
              discard <| releaseBudget p.budget line'
              bs.connRef.set line'.conn
        -- Close any opening connections as well.
        let remainingConns := ((← stRef.get).pools[pid]?.map (·.conns.toList)).getD []
        for (connId, sid) in remainingConns do
          if let some bs := (← stRef.get).sessions[sid]? then
            if !bs.line.opened then
              stRef.modify fun st =>
                let pools := match st.pools[pid]? with
                  | some cur => st.pools.insert pid { cur with conns := cur.conns.erase connId }
                  | none => st.pools
                { st with pools, sessions := st.sessions.erase sid }
              let line' ← Wire.shutSocket closeSock bs.line
              discard <| releaseBudget p.budget line'
              bs.connRef.set line'.conn
        p.hosts.release
      done.resolve ()
    | .addListener lid spec trusted hosts =>
      stRef.modify fun st =>
        { st with listeners := st.listeners.insert lid { lid, spec, trusted, hosts, phase := .idle 0 } }
      startListenerDial lid
    | .removeListener lid done =>
      let ls? ← stRef.modifyGet fun st => (st.listeners[lid]?, { st with listeners := st.listeners.erase lid })
      if let some ls := ls? then
        match ls.phase with
        | .connecting line | .subscribing line _ | .active line .. =>
          let (line', _) ← Wire.tell watch closeSock IO.monoMsNow ls.spec.client ls.trusted ls.hosts line .stop
          discard <| Wire.shutSocket closeSock line'
        | .idle _ => pure ()
        ls.hosts.release
      done.resolve ()
    | .shutdown =>
      stRef.modify fun st => { st with stopping := true }
  let handleSocket (sock : UInt32) (flags : UInt64) : BaseIO Unit := do
    match (← stRef.get).sockets[sock]? with
    | none => pure ()
    | some (.cancel cid) =>
      if let some c := (← stRef.get).cancels[cid]? then
        match ← c.step closeSock flags with
        | some c' => stRef.modify fun st => { st with cancels := st.cancels.insert cid c' }
        | none => stRef.modify fun st => { st with cancels := st.cancels.erase cid }
    | some (.session sid) =>
      if let some bs := (← stRef.get).sessions[sid]? then
        let (line', sigs, hitCap) ← Wire.ready watch closeSock IO.monoMsNow bs.cfg bs.trusted bs.hosts bs.line flags
        if hitCap && !line'.closed then
          stRef.modify fun st => { st with moreReadable := st.moreReadable.push (line'.socket, flags) }
        handleStandaloneSignals sid line' sigs
    | some (.poolConn pid connId) =>
      let sid? := (← stRef.get).pools[pid]?.bind (·.conns[connId]?)
      if let some sid := sid? then
        if let some bs := (← stRef.get).sessions[sid]? then
          let (line', sigs, hitCap) ← Wire.ready watch closeSock IO.monoMsNow bs.cfg bs.trusted bs.hosts bs.line flags
          if hitCap && !line'.closed then
            stRef.modify fun st => { st with moreReadable := st.moreReadable.push (line'.socket, flags) }
          handlePoolSignals pid connId sid line' sigs
    | some (.listener lid) =>
      if let some ls := (← stRef.get).listeners[lid]? then
        match ls.phase with
        | .connecting line | .subscribing line _ | .active line .. =>
          let (line', sigs, hitCap) ← Wire.ready watch closeSock IO.monoMsNow ls.spec.client ls.trusted ls.hosts line flags
          if hitCap && !line'.closed then
            stRef.modify fun st => { st with moreReadable := st.moreReadable.push (line'.socket, flags) }
          handleListenSignals lid line' sigs
        | .idle _ => pure ()
  let tickAll : BaseIO Unit := do
    let now ← IO.monoMsNow
    -- 1. Cancel socket timeouts (2 s).
    for (cid, c) in (← stRef.get).cancels.toList do
      if c.since_ms + 2000 ≤ now then
        closeSock c.socket
        stRef.modify fun st => { st with cancels := st.cancels.erase cid }
    -- 2. Pool waiter deadlines & idle shedding.
    for (pid, pool) in (← stRef.get).pools.toList do
      let late := pool.waiters.fold (init := []) fun acc cid (_, due) =>
        if due ≤ now then cid :: acc else acc
      for cid in late do poolStep pid (.expire cid)
      let idleConns := (← pool.stateRef.get).idle
      for connId in idleConns do
        if ← pool.budget.takeShed then
          let removed ← pool.stateRef.modifyGet fun s =>
            if s.idle.contains connId then (true, { s with idle := s.idle.erase connId })
            else (false, s)
          if removed then
            if let some sid := pool.conns[connId]? then
              let bs? ← stRef.modifyGet fun st =>
                let pools := match st.pools[pid]? with
                  | some p => st.pools.insert pid { p with conns := p.conns.erase connId }
                  | none => st.pools
                (st.sessions[sid]?, { st with pools, sessions := st.sessions.erase sid })
              if let some bs := bs? then
                let (line', _) ← Wire.tell watch closeSock IO.monoMsNow bs.cfg bs.trusted bs.hosts bs.line .stop
                let line' ← Wire.shutSocket closeSock line'
                discard <| releaseBudget pool.budget line'
                bs.connRef.set line'.conn
    -- 3. Session connect & query deadlines (fire out-of-band `CancelRequest` on query timeout!).
    for (sid, bs) in (← stRef.get).sessions.toList do
      let allowed := if bs.line.opened then bs.cfg.timeout_ms
        else bs.cfg.connectTimeout_ms.getD bs.cfg.timeout_ms
      let waits := !bs.line.opened || bs.inflight.isSome
      if !bs.line.closed && waits && bs.line.since_ms + allowed ≤ now then
        if !bs.line.opened && bs.line.dialRest.isEmpty then
          let line' := { bs.line with conn := { bs.line.conn with phase := .closed, queue := [] } }
          match bs.poolOwner with
          | some (pid, connId) => handlePoolSignals pid connId sid line' #[.failed none]
          | none => handleStandaloneSignals sid line' #[.failed none]
        else
          if bs.inflight.isSome then fireCancel bs.line
          let (line', sigs) ← Wire.tell watch closeSock IO.monoMsNow bs.cfg bs.trusted bs.hosts bs.line .broken
          match bs.poolOwner with
          | some (pid, connId) => handlePoolSignals pid connId sid line' sigs
          | none => handleStandaloneSignals sid line' sigs
    -- 4. Listener reconnects & liveness probes.
    for (lid, ls) in (← stRef.get).listeners.toList do
      match ls.phase with
      | .idle retryAt =>
        if retryAt ≤ now then startListenerDial lid
      | .connecting line =>
        let allowed := ls.spec.client.connectTimeout_ms.getD ls.spec.client.timeout_ms
        if !line.closed && line.since_ms + allowed ≤ now then
          let (line', sigs) ← Wire.tell watch closeSock IO.monoMsNow ls.spec.client ls.trusted ls.hosts line .broken
          handleListenSignals lid line' sigs
      | .subscribing line _ =>
        if !line.closed && line.since_ms + ls.spec.client.timeout_ms ≤ now then
          let (line', sigs) ← Wire.tell watch closeSock IO.monoMsNow ls.spec.client ls.trusted ls.hosts line .broken
          handleListenSignals lid line' sigs
      | .active line pr probeReq =>
        let (pr', decided) := pr.wake ls.spec.quiet_ms ls.spec.answer_ms now
        match decided with
        | .dead =>
          ls.spec.failure.set (some "probe timed out")
          discard <| Wire.shutSocket closeSock line
          stRef.modify fun st =>
            { st with listeners := st.listeners.insert lid { ls with phase := .idle (now + ls.spec.retry_ms) } }
        | .ask =>
          let (line', reqId, sigs) ← Wire.submit watch closeSock IO.monoMsNow ls.spec.client ls.trusted ls.hosts line
            (.statement { sql := "SELECT 1" })
          stRef.modify fun st =>
            { st with listeners := st.listeners.insert lid { ls with phase := .active line' pr' (some reqId) } }
          handleListenSignals lid line' sigs
        | .sleep _ =>
          stRef.modify fun st =>
            { st with listeners := st.listeners.insert lid { ls with phase := .active line pr' probeReq } }
  let nextTimeoutMs : BaseIO UInt32 := do
    let st ← stRef.get
    if !st.moreReadable.isEmpty then return 0
    let now ← IO.monoMsNow
    let mut best : Nat := 100
    let bump := fun (target : Nat) (cur : Nat) =>
      if target ≤ now then 0 else min cur (target - now)
    for (_, pool) in st.pools.toList do
      for (_, (_, due)) in pool.waiters.toList do best := bump due best
    for (_, bs) in st.sessions.toList do
      let allowed := if bs.line.opened then bs.cfg.timeout_ms
        else bs.cfg.connectTimeout_ms.getD bs.cfg.timeout_ms
      if !bs.line.closed && (!bs.line.opened || bs.inflight.isSome) then
        best := bump (bs.line.since_ms + allowed) best
    for (_, ls) in st.listeners.toList do
      match ls.phase with
      | .idle retryAt => best := bump retryAt best
      | .connecting line =>
        best := bump (line.since_ms + ls.spec.client.connectTimeout_ms.getD ls.spec.client.timeout_ms) best
      | .subscribing line _ => best := bump (line.since_ms + ls.spec.client.timeout_ms) best
      | .active _ pr _ =>
        match (pr.wake ls.spec.quiet_ms ls.spec.answer_ms now).2 with
        | .dead | .ask => best := 0
        | .sleep ms => best := min best ms
    return clampWaitMs best
  let canPark (st : BgState) : Bool :=
    st.cancels.isEmpty
      && st.listeners.isEmpty
      && st.moreReadable.isEmpty
      && st.pools.toList.all (fun (_, p) => p.waiters.isEmpty && p.deferredOpens == 0)
      && st.sessions.toList.all (fun (_, bs) =>
        bs.line.opened && bs.inflight.isNone && bs.notifyWaiter.isNone && bs.connectPromise.isNone)
  let mut events := ByteArray.empty
  let mut idleSince : Option Nat := none
  repeat
    let cmds ← rt.gate.atomically do
      let g ← get
      set { g with inbox := #[] }
      return g.inbox
    if !cmds.isEmpty then idleSince := none
    for cmd in cmds do processCmd cmd
    if (← stRef.get).stopping then break
    let extra ← stRef.modifyGet fun st => (st.moreReadable, { st with moreReadable := #[] })
    if !extra.isEmpty then idleSince := none
    for (sock, flags) in extra do handleSocket sock flags
    tickAll
    let stNow ← stRef.get
    if stNow.stopping then break
    if canPark stNow then
      let now ← IO.monoMsNow
      match idleSince with
      | none => idleSince := some now
      | some t0 =>
        if t0 + 150 ≤ now then
          let parked ← rt.gate.atomically do
            let g ← get
            if g.inbox.isEmpty then
              set { g with worker := none }
              return true
            else
              return false
          if parked then return
          idleSince := none
    else
      idleSince := none
    let waitMs ← nextTimeoutMs
    let waitMs := if idleSince.isSome then min waitMs 50 else waitMs
    events ← Loop.wait loopFd events waitMs
    let count := events.size / 8
    for i in [0:count] do
      let ev := Loop.event events i.toUSize
      let sock := (ev >>> 8).toUInt32
      let flags := ev &&& 0xFF
      if sock == pipeRead then
        repeat
          if (← Loop.receive pipeRead) ≥ Loop.ended then break
      else
        idleSince := none
        handleSocket sock flags
  -- Clean shutdown of any remaining sockets.
  let finalSt ← stRef.get
  for (_, c) in finalSt.cancels.toList do Loop.close c.socket
  for (_, bs) in finalSt.sessions.toList do
    discard <| Wire.shutSocket closeSock bs.line
    if let some (_, prom) := bs.inflight then prom.resolve .unknown
    if let some prom := bs.connectPromise then prom.resolve (.error none)
  for (_, ls) in finalSt.listeners.toList do
    match ls.phase with
    | .connecting line | .subscribing line _ | .active line .. =>
      discard <| Wire.shutSocket closeSock line
    | .idle _ => pure ()
  Loop.close pipeRead
  Loop.close pipeWrite
  Loop.close loopFd
  rt.gate.atomically (modify fun g => { g with worker := none })

mutual
private partial def bgSend (rt : BgRuntime) (cmd : BgCmd) : BaseIO Unit := do
  rt.gate.atomically do
    let g ← get
    let inbox := g.inbox.push cmd
    match g.worker with
    | some _ => set { g with inbox }
    | none =>
      let task ← IO.asTask (prio := .dedicated) (bgLoopMain rt (bgSend rt) releaseBgLoop)
      set ({ inbox, worker := some task } : BgGate)
  discard <| Loop.give rt.pipeWrite 1

private partial def releaseBgLoop : BaseIO Unit := do
  let join? ← bgManager.atomically do
    let st ← get
    let refs := st.refs - 1
    if refs == 0 then
      let rt := st.runtime
      set { st with runtime := none, refs := 0 }
      return rt
    else
      set { st with refs }
      return none
  if let some rt := join? then
    let task ← rt.gate.atomically do
      let g ← get
      let inbox := g.inbox.push .shutdown
      match g.worker with
      | some t =>
        set { g with inbox }
        return t
      | none =>
        let t ← IO.asTask (prio := .dedicated) (bgLoopMain rt (bgSend rt) releaseBgLoop)
        set ({ inbox, worker := some t } : BgGate)
        return t
    discard <| Loop.give rt.pipeWrite 1
    discard <| IO.wait task
end

private def acquireBgLoop : IO (BgRuntime × Nat) := do
  bgManager.atomically do
    let st ← get
    let id := st.nextId
    match st.runtime with
    | some rt =>
      set { st with refs := st.refs + 1, nextId := id + 1 }
      return (rt, id)
    | none =>
      let loopFd ← Loop.new
      if loopFd == Loop.failed then throw (IO.userError "lanes: postgres: Loop.new failed")
      let pipePair ← Loop.pipe
      if pipePair == Loop.broken then
        Loop.close loopFd
        throw (IO.userError "lanes: postgres: Loop.pipe failed")
      let pipeRead := (pipePair &&& 0xFFFFFFFF).toUInt32
      let pipeWrite := (pipePair >>> 32).toUInt32
      if !(← Loop.add loopFd pipeRead) then
        Loop.close pipeRead
        Loop.close pipeWrite
        Loop.close loopFd
        throw (IO.userError "lanes: postgres: Loop.add wake pipe failed")
      let stRef ← IO.mkRef ({ loopFd, pipeRead, pipeWrite } : BgState)
      let gate ← Std.Mutex.new ({} : BgGate)
      let rt : BgRuntime := { loopFd, pipeRead, pipeWrite, stRef, gate }
      set ({ runtime := some rt, refs := 1, nextId := id + 1 } : BgManager)
      return (rt, id)

private def loadTrusted (cfg : Client.Config) : IO (Option Tls.Trusted) :=
  if cfg.sslmode == .disable then pure none else some <$> Tls.Trusted.load cfg.trust

/-- Connect to PostgreSQL on the unified `Loop` engine, honoring multi-host failover and
`targetSessionAttrs`, and returning a `Session` bridged via `IO.Promise`. -/
def connect (cfg : Client.Config) : Async (Except (Option Closing) Session) := do
  let trusted ← match ← (loadTrusted cfg).toBaseIO with
    | .ok t => pure t
    | .error e => return .error (some (.tls (toString e)))
  let (rt, _) ← acquireBgLoop
  let resolvers ← IO.mkRef (0, ({} : Std.HashMap String (SharedResolver × Nat)))
  let hosts ← HostBook.acquire resolvers cfg
  let prom ← IO.Promise.new
  bgSend rt (.connect cfg trusted hosts prom)
  match ← awaitPromise prom (.error none) with
  | .ok s => return .ok s
  | .error why =>
    releaseBgLoop
    return .error why

/-! ## Unified PostgreSQL `Pool` (strict process-wide `Budget` + lazy `BgLoop` registration) -/

private structure PoolRuntime where
  rt : BgRuntime
  pid : Nat

structure Pool where
  cfg : Client.Config
  policy : Lanes.Pool.Config
  state : IO.Ref Lanes.Pool.State
  budget : Budget
  resolvers : ResolverTable
  private closed : IO.Ref Bool
  private bg : Std.Mutex (Option PoolRuntime)

namespace Pool

def new (cfg : Client.Config) (policy : Lanes.Pool.Config := {}) : BaseIO Pool :=
  return {
    cfg
    policy
    state := ← IO.mkRef {}
    budget := ← Budget.new policy.max
    resolvers := ← IO.mkRef (0, {})
    closed := ← IO.mkRef false
    bg := ← Std.Mutex.new none
  }

/-- Total open + opening connections across all HTTP cores and `BgLoop` sharing this pool's budget. -/
def openConnections (p : Pool) : BaseIO Nat := p.budget.opened

private def ensureBg (p : Pool) : IO (Option PoolRuntime) := do
  if ← p.closed.get then return none
  let existing ← p.bg.atomically get
  if let some pr := existing then return some pr
  let trusted ← loadTrusted p.cfg
  let hosts ← HostBook.acquire p.resolvers p.cfg
  let (rt, pid) ← acquireBgLoop
  let (chosen, duplicate) ← p.bg.atomically do
    if ← p.closed.get then return (none, true)
    match ← get with
    | some pr => return (some pr, true)
    | none =>
      let fresh : PoolRuntime := { rt, pid }
      set (some fresh)
      return (some fresh, false)
  if duplicate then
    hosts.release
    releaseBgLoop
  else
    bgSend rt (.registerPool pid p.cfg p.policy p.budget trusted hosts p.state)
  return chosen

def checkout (p : Pool) (deadline_ms : Nat) : Async (Except Lanes.Pool.Refusal (Nat × Session)) := do
  if ← p.closed.get then return .error .unavailable
  let pr? ← match ← (p.ensureBg).toBaseIO with
    | .ok pr => pure pr
    | .error _ => return .error .unavailable
  let some pr := pr? | return .error .unavailable
  let prom ← IO.Promise.new
  bgSend pr.rt (.poolCheckout pr.pid deadline_ms prom)
  awaitPromise prom (.error .unavailable)

def checkin (p : Pool) (conn : Nat) (_s : Session) : Async Unit := do
  if let some pr ← p.bg.atomically get then
    bgSend pr.rt (.poolCheckin pr.pid conn)

def withSession {α : Type} (p : Pool) (deadline_ms : Nat) (work : Session → Async α) :
    Async (Except Lanes.Pool.Refusal α) := do
  match ← p.checkout deadline_ms with
  | .error why => return .error why
  | .ok (conn, s) =>
    try
      return .ok (← work s)
    finally
      p.checkin conn s

def close (p : Pool) : Async Unit := do
  p.closed.set true
  let pr? ← p.bg.atomically do
    let cur ← get
    set (none : Option PoolRuntime)
    return cur
  if let some pr := pr? then
    let done ← IO.Promise.new
    bgSend pr.rt (.poolClose pr.pid done)
    awaitPromise done ()
    releaseBgLoop

end Pool

/-! ## `BgLoop` listener registration (used by `Postgres/IO/Listen.lean`, zero dedicated threads) -/

structure BgListenerHandle where
  private rt : BgRuntime
  private lid : Nat
  private stopped : IO.Ref Bool

def startBgListener (spec : ListenSpec) : IO BgListenerHandle := do
  let trusted ← loadTrusted spec.client
  let (rt, lid) ← acquireBgLoop
  let resolvers ← IO.mkRef (0, ({} : Std.HashMap String (SharedResolver × Nat)))
  let hosts ← HostBook.acquire resolvers spec.client
  bgSend rt (.addListener lid spec trusted hosts)
  return { rt, lid, stopped := ← IO.mkRef false }

def BgListenerHandle.stop (h : BgListenerHandle) : Async Unit := do
  let first ← h.stopped.modifyGet fun s => if s then (false, true) else (true, true)
  unless first do return
  let done ← IO.Promise.new
  bgSend h.rt (.removeListener h.lid done)
  awaitPromise done ()
  releaseBgLoop

end Lanes.Postgres
