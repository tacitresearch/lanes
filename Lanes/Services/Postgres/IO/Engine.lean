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
public import Lanes.Lib.Net.IO.Channel
public import Lanes.Lib.Net.IO.Hint
public import Lanes.Lib.Net.IO.Loop
public import Lanes.Lib.Net.IO.Resolve
public import Lanes.Lib.Net.IO.Tls
public import Lanes.Services.Postgres.EngineState
public import Lanes.Web.IO.Cores

/-!
Thin IO shell for the unified `Loop`-backed PostgreSQL transport (`Wire`), process-wide `Budget`,
shared DNS `HostBook`, and single refcounted background `Loop` thread (`BgLoop`) with `IO.Promise`
bridge (`Session`, `Pool`, `BgListenerHandle`). All pure state transitions live in
`Lanes/Services/Postgres/EngineState.lean`.
-/

public section

namespace Lanes.Postgres

open Std Std.Async Lanes.Db Lanes.Http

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

/-- Process-wide connection cap shared by all HTTP core loops and `BgLoop` (`BudgetState`). -/
structure Budget where
  cap : Nat
  private mu : Std.Mutex (BudgetState (BaseIO Unit))

namespace Budget

def new (cap : Nat) : BaseIO Budget :=
  return { cap := max 1 cap, mu := ← Std.Mutex.new {} }

def tryAcquire (b : Budget) (wake : Option (BaseIO Unit) := none) (requestShed : Bool := true) :
    BaseIO Bool :=
  b.mu.atomically (modifyGet fun st => BudgetState.tryAcquire b.cap wake st requestShed)

def release (b : Budget) : BaseIO Unit := do
  let toWake ← b.mu.atomically (modifyGet (BudgetState.release b.cap))
  for w in toWake do w

def takeShed (b : Budget) : BaseIO Bool :=
  b.mu.atomically (modifyGet BudgetState.takeShed)

def opened (b : Budget) : BaseIO Nat :=
  b.mu.atomically do return (← get).openCount

end Budget

/-! ## Shared DNS resolvers with clean thread joins -/

structure SharedResolver where
  id : Nat
  address : IO.Ref (Option ByteArray)
  done : IO.Ref Bool
  task : Task (Except IO.Error Unit)

abbrev ResolverTable := IO.Ref (ResolverMap SharedResolver)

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
  if let some r ← table.modifyGet (ResolverMap.lookupAndInc name) then return r
  let addrRef ← IO.mkRef (← lookupHost name)
  let doneRef ← IO.mkRef false
  let task ← spawnLookups (lookupHost name) every_ms addrRef doneRef
  let (chosen, duplicate) ← table.modifyGet
    (ResolverMap.insertOrInc name fun id => { id, address := addrRef, done := doneRef, task })
  if duplicate then
    doneRef.set true
    discard <| IO.wait task
  return chosen

def releaseResolver (table : ResolverTable) (name : String) (r : SharedResolver) : BaseIO Unit := do
  if ← table.modifyGet (ResolverMap.decAndCheckLast name (·.id) r.id) then
    r.done.set true
    discard <| IO.wait r.task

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
  | none => return literalAddress? host

def release (hb : HostBook) : BaseIO Unit := hb.releaseAll

end HostBook

/-! ## Non-blocking `Wire` IO shell -/

namespace Wire

abbrev Line := LineOf Tls.Session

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

def shutSocket (close : UInt32 → BaseIO Unit) (line : Line) : BaseIO Line := do
  if line.closed then return line
  close line.socket
  return markClosed line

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
  match phase with
  | .up =>
    match ← (do return (← session.peer, ← session.alpn)).toBaseIO with
    | .ok (peer, alpn) => return ({ line with phase }, some (.secured (Certificate.endPoint peer) alpn))
    | .error e => return ({ line with phase := .failed }, some (.insecure (toString e)))
  | .failed | .shaking | .clear =>
    let err? := match step with | .error e => some (toString e) | .ok _ => none
    return classifyShake line phase err?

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
      return some (startLine socket addr target want tail clientCfg nonce now_ms budgetHeld lastClosing)
  return none

/-- Execute `actions` on `line`, delegating HA probe, failover, and close decisions to `EngineState`. -/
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
          let (l, more) := stepConn line .broken
          line := l
          todo := more ++ todo
      | .opened =>
        let (l, more, sig?) := stepOpened line (← now_ms)
        line := l
        todo := more ++ todo
        if let some sig := sig? then signals := signals.push sig
      | .reply replied reply =>
        match stepReply line replied reply with
        | .opened l =>
          line := l
          signals := signals.push .opened
        | .deliver l rId rVal =>
          line := l
          signals := signals.push (.reply rId rVal)
        | .redial l stopSends =>
          let oldSock := l.socket
          line := l
          for b in stopSends do
            if let some l' ← write line b then line := l'
          line ← shutSocket close line
          match ← dialPlan watch close (← now_ms) clientCfg hosts line.dialRest line.budgetHeld none with
          | some (nextLine, nextActs) =>
            signals := signals.push (.redialed oldSock nextLine.socket)
            line := nextLine
            todo := nextActs
          | none =>
            signals := signals.push (.failed none)
      | .notified ch payload =>
        signals := signals.push (.notified ch payload)
      | .startTls =>
        let made ← startTlsSession clientCfg trusted line.target.host
        line := { line with phase := Dial.begin made.toOption.isSome, session := made.toOption }
        let told ← match made with
          | .ok session =>
            let (l, t) ← shake line session
            line := l
            pure t
          | .error why => pure (some (.insecure why))
        if let some event := told then
          let (l, more) := stepConn line event
          line := l
          todo := more ++ todo
      | .close why =>
        let oldSock := line.socket
        let held := line.budgetHeld
        let decision := stepClose line why
        line ← shutSocket close line
        match decision with
        | .closed w => signals := signals.push (.closed w)
        | .failed w => signals := signals.push (.failed (some w))
        | .redial dialRest w =>
          match ← dialPlan watch close (← now_ms) clientCfg hosts dialRest held (some w) with
          | some (nextLine, nextActs) =>
            signals := signals.push (.redialed oldSock nextLine.socket)
            line := nextLine
            todo := nextActs
          | none =>
            signals := signals.push (.failed (some w))
  return (line, signals)

def tell (watch : UInt32 → BaseIO Bool) (close : UInt32 → BaseIO Unit) (now_ms : BaseIO Nat)
    (clientCfg : Client.Config) (trusted : Option Tls.Trusted) (hosts : HostBook)
    (line : Line) (event : Conn.Event) : BaseIO (Line × Array Signal) := do
  let (line, actions) := stepConn line event
  run watch close now_ms clientCfg trusted hosts line actions

def submit (watch : UInt32 → BaseIO Bool) (close : UInt32 → BaseIO Unit) (now_ms : BaseIO Nat)
    (clientCfg : Client.Config) (trusted : Option Tls.Trusted) (hosts : HostBook)
    (line : Line) (request : Request) : BaseIO (Line × Nat × Array Signal) := do
  let (line, number, actions) := submitStep line request (← now_ms)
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
  let stepEvent := fun (l : Line) (ev : Conn.Event) =>
    tell watch close now_ms clientCfg trusted hosts l ev
  if flags &&& 2 != 0 && !line.closed then
    let out := line.out
    line := { line with connected := true, out := .empty }
    match ← Cores.flush line.socket out line.sent with
    | some (out, sent) => line := { line with out, sent }
    | none =>
      let (l, sigs) ← stepEvent line .broken
      line := l; signals := signals ++ sigs
  if flags &&& 1 != 0 then
    let mut rounds := 0
    repeat
      if line.closed then break
      if rounds == readRoundsMax then hitCap := true; break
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
              let (l2, sigs) ← stepEvent line event
              line := l2; signals := signals ++ sigs
          | .error e =>
            let (l, sigs) ← stepEvent { line with phase := .failed } (.insecure (toString e))
            line := l; signals := signals ++ sigs
        | .again => break
        | .ended => let (l, sigs) ← stepEvent line .ended; line := l; signals := signals ++ sigs
        | .broken => let (l, sigs) ← stepEvent line .broken; line := l; signals := signals ++ sigs
      | .conn, _ | .session, _ =>
        let tls := if Dial.route line.phase == .session then line.session else none
        let want := min (line.conn.room line.cfg) 65536
        let got ← Channel.read line.socket tls want.toUSize
        match ← writeRaw line (← Channel.pending tls) with
        | some l => line := l
        | none =>
          let (l, sigs) ← stepEvent line .broken
          line := l; signals := signals ++ sigs; break
        match got with
        | .bytes b =>
          unless b.isEmpty do
            let (l, sigs) ← stepEvent line (.received b)
            line := l; signals := signals ++ sigs
          if Channel.drained tls.isSome (flags &&& 4 != 0) want b.size then break
        | .again => break
        | .ended => let (l, sigs) ← stepEvent line .ended; line := l; signals := signals ++ sigs
        | .broken => let (l, sigs) ← stepEvent line .broken; line := l; signals := signals ++ sigs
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

private abbrev BgSession :=
  BgSessionOf Tls.Session (IO.Ref Conn) (IO.Promise (Except (Option Closing) Session))
    (IO.Promise Reply) (IO.Promise (Option (String × String))) (Option Tls.Trusted) HostBook

private abbrev BgPool :=
  BgPoolOf (IO.Promise (Except Lanes.Pool.Refusal (Nat × Session))) Budget (Option Tls.Trusted)
    HostBook (IO.Ref Lanes.Pool.State)

private abbrev BgListenPhase := BgListenPhaseOf Tls.Session

private abbrev BgListener := BgListenerOf Tls.Session ListenSpec (Option Tls.Trusted) HostBook

private abbrev BgState :=
  BgStateOf Tls.Session (IO.Ref Conn) (IO.Promise (Except (Option Closing) Session))
    (IO.Promise Reply) (IO.Promise (Option (String × String)))
    (IO.Promise (Except Lanes.Pool.Refusal (Nat × Session))) Budget (Option Tls.Trusted)
    HostBook (IO.Ref Lanes.Pool.State) ListenSpec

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

private abbrev BgManager := BgManagerOf BgRuntime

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
      if let some c ← Wire.startCancel watch line.peerAddr line.peerPort bytes (← IO.monoMsNow) then
        let cid ← freshId
        stRef.modify fun st =>
          { st with cancels := st.cancels.insert cid c
                    sockets := st.sockets.insert c.socket (.cancel cid) }
  let mkSessionHandle (sid : Nat) (connRef : IO.Ref Conn) (standalone : Bool) : BaseIO Session := do
    let closedRef ← IO.mkRef false
    return {
      conn := connRef
      execFn := fun req => do
        let p ← IO.Promise.new; sendCmd (.exec sid req p); awaitPromise p .unknown
      tellFn := fun ev => do
        let done ← IO.Promise.new; sendCmd (.tell sid ev done); awaitPromise done ()
      notifyFn := do
        let p ← IO.Promise.new; sendCmd (.nextNotify sid p); awaitPromise p none
      cancelFn := sendCmd (.cancel sid)
      closeFn := do
        if standalone then
          if ← closedRef.modifyGet fun c => (!c, true) then
            let done ← IO.Promise.new
            sendCmd (.closeSession sid done)
            awaitPromise done ()
            releaseSelf }
  let releaseBudget (b : Budget) (line : Wire.Line) : BaseIO Wire.Line := do
    if line.budgetHeld then b.release; return { line with budgetHeld := false }
    return line
  let stopAndDropPoolSession (b : Budget) (bs : BgSession) : BaseIO Unit := do
    let (line', _) ← Wire.tell watch closeSock IO.monoMsNow bs.cfg bs.trusted bs.hosts bs.line .stop
    let line' ← Wire.shutSocket closeSock line'
    discard <| releaseBudget b line'
    bs.connRef.set line'.conn
    if let some (_, prom) := bs.inflight then prom.resolve .unknown
  let handlePoolSignalsWith (onPoolEvent : Lanes.Pool.Event → BaseIO Unit)
      (pid connId sid : Nat) (line : Wire.Line) (sigs : Array Wire.Signal) : BaseIO Unit := do
    let step ← stRef.modifyGet (BgStateOf.applyPoolSignals pid connId sid line sigs)
    for (connRef, prom, r) in step.replies do
      connRef.set line.conn
      prom.resolve r
    if step.died then
      let line' ← Wire.shutSocket closeSock line
      if let some b := step.deadBudget then discard <| releaseBudget b line'
      if let some bs := step.deadSession then
        bs.connRef.set line'.conn
        if let some (_, prom) := bs.inflight then prom.resolve .unknown
      if line.opened then onPoolEvent (.checkin connId false)
      else onPoolEvent .failed
    else if step.openedNow then
      if let some connRef := step.openedConnRef then connRef.set line.conn
      onPoolEvent (.opened connId)
  let dialPoolConn (onPoolEvent : Lanes.Pool.Event → BaseIO Unit) (pid : Nat) : BaseIO Unit := do
    let some pool := (← stRef.get).pools[pid]? | return
    if pool.closed then
      onPoolEvent .failed
    else if ← pool.budget.tryAcquire (some (sendCmd (.poolWake pid))) then
      match ← Wire.dialPlan watch closeSock (← IO.monoMsNow) pool.cfg pool.hosts pool.cfg.dialPlan true with
      | none =>
        pool.budget.release
        onPoolEvent .failed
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
        handlePoolSignalsWith onPoolEvent pid connId sid line' sigs
    else
      stRef.modify fun st =>
        match st.pools[pid]? with
        | some p => { st with pools := st.pools.insert pid { p with deferredOpens := p.deferredOpens + 1 } }
        | none => st
  let rec poolStep (pid : Nat) (event : Lanes.Pool.Event) : BaseIO Unit := do
    let some pool := (← stRef.get).pools[pid]? | return
    let actions ← pool.stateRef.modifyGet fun s =>
      let (s', acts) := Lanes.Pool.step pool.policy s event
      (acts, s')
    for act in actions do
      match act with
      | .connect => dialPoolConn (poolStep pid) pid
      | .give client connId =>
        match ← stRef.modifyGet (BgStateOf.takePoolWaiter pid client connId) with
        | some (prom, some sid) =>
          match (← stRef.get).sessions[sid]? with
          | some bs =>
            bs.connRef.set bs.line.conn
            prom.resolve (.ok (connId, ← mkSessionHandle sid bs.connRef false))
          | none =>
            poolStep pid (.checkin connId false)
            prom.resolve (.error .unavailable)
        | some (prom, none) =>
          poolStep pid (.checkin connId false)
          prom.resolve (.error .unavailable)
        | none =>
          poolStep pid (.checkin connId true)
      | .refuse client why =>
        if let some prom ← stRef.modifyGet (BgStateOf.takeRefusedWaiter pid client) then
          prom.resolve (.error why)
      | .close connId =>
        if let some (budget, _, some bs) ← stRef.modifyGet (BgStateOf.takePoolConn pid connId) then
          stopAndDropPoolSession budget bs
  let handlePoolSignals (pid connId sid : Nat) (line : Wire.Line) (sigs : Array Wire.Signal) : BaseIO Unit :=
    handlePoolSignalsWith (poolStep pid) pid connId sid line sigs
  let handleStandaloneSignals (sid : Nat) (line : Wire.Line) (sigs : Array Wire.Signal) : BaseIO Unit := do
    let step ← stRef.modifyGet (BgStateOf.applyStandaloneSignals sid line sigs)
    if let some (connRef, prom) := step.openedConnect then
      connRef.set line.conn
      prom.resolve (.ok (← mkSessionHandle sid connRef true))
    for (connRef, prom, r) in step.replies do
      connRef.set line.conn
      prom.resolve r
    for (p, ch, payload) in step.notifies do
      p.resolve (some (ch, payload))
    if let some why := step.ended then
      let line' ← Wire.shutSocket closeSock line
      if let some bs := step.endedSession then
        bs.connRef.set line'.conn
        if let some prom := bs.connectPromise then
          prom.resolve (.error why)
          bs.hosts.release
        if let some (_, prom) := bs.inflight then prom.resolve .unknown
        if let some p := bs.notifyWaiter then p.resolve none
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
        line := l'; phase := .subscribing line reqId
        let (payloads, subLost) := classifyListenSubmitSigs moreSigs
        for p in payloads do ls.spec.heard p; ls.spec.hinted.give
        if let some msg := subLost then lost := some msg
      | .reply replied reply =>
        match phase.onReply line replied reply (← IO.monoMsNow) with
        | .subscribed nextP =>
          ls.spec.failure.set none; ls.spec.listening; ls.spec.hinted.give
          phase := nextP
        | .activeUpdated nextP => phase := nextP
        | .failed msg => lost := some msg
        | .ignored => pure ()
      | .notified _ payload =>
        ls.spec.heard payload; ls.spec.hinted.give
        phase := phase.onNotified line (← IO.monoMsNow)
      | .failed why => lost := some s!"no session: {repr why}"
      | .closed why => lost := some s!"closed: {repr why}"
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
      let nextPhase := phase.withLine line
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
      match ← Wire.dialPlan watch closeSock (← IO.monoMsNow) cfg hosts cfg.dialPlan false with
      | none => prom.resolve (.error none); hosts.release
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
      match (← stRef.get).sessions[sid]? with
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
      if let some v ← stRef.modifyGet (BgStateOf.popNotification sid prom) then prom.resolve v
    | .cancel sid =>
      if let some bs := (← stRef.get).sessions[sid]? then fireCancel bs.line
    | .closeSession sid done =>
      if let some bs ← stRef.modifyGet fun st => (st.sessions[sid]?, { st with sessions := st.sessions.erase sid }) then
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
      if pool.closed then prom.resolve (.error .unavailable); return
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
          if pool.closed || !bs.line.conn.reusable then pure false
          else if ← pool.budget.takeShed then pure false
          else pure true
        | none => pure false
      poolStep pid (.checkin connId reusable)
    | .poolWake pid =>
      let deferred ← stRef.modifyGet (BgStateOf.takeDeferredOpens pid)
      for _ in [0:deferred] do dialPoolConn (poolStep pid) pid
    | .poolClose pid done =>
      let pool? ← stRef.modifyGet fun st =>
        match st.pools[pid]? with
        | some p =>
          (some p, { st with pools := st.pools.insert pid { p with closed := true, deferredOpens := 0, waiters := {} } })
        | none => (none, st)
      if let some p := pool? then
        for (_, (prom, _)) in p.waiters.toList do prom.resolve (.error .unavailable)
        let idle := (← p.stateRef.modifyGet fun s => (s.idle, { s with idle := [], waiting := [] }))
        for connId in idle do
          if let some (_, _, some bs) ← stRef.modifyGet (BgStateOf.takePoolConn pid connId) then
            stopAndDropPoolSession p.budget bs
        let remainingConns := ((← stRef.get).pools[pid]?.map (·.conns.toList)).getD []
        for (connId, sid) in remainingConns do
          if let some bs := (← stRef.get).sessions[sid]? then
            if !bs.line.opened then
              discard <| stRef.modifyGet (BgStateOf.takePoolConn pid connId)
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
      if let some ls ← stRef.modifyGet fun st => (st.listeners[lid]?, { st with listeners := st.listeners.erase lid }) then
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
      if let some sid := (← stRef.get).pools[pid]?.bind (·.conns[connId]?) then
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
    for (_, sock) in ← stRef.modifyGet (BgStateOf.dueCancels now) do closeSock sock
    for (pid, pool) in (← stRef.get).pools.toList do
      for cid in BgStateOf.duePoolWaiters pool now do poolStep pid (.expire cid)
      for connId in (← pool.stateRef.get).idle do
        if ← pool.budget.takeShed then
          let removed ← pool.stateRef.modifyGet fun s =>
            if s.idle.contains connId then (true, { s with idle := s.idle.erase connId })
            else (false, s)
          if removed then
            if let some (_, _, some bs) ← stRef.modifyGet (BgStateOf.takePoolConn pid connId) then
              stopAndDropPoolSession pool.budget bs
    for act in BgStateOf.dueSessionTimeouts now (← stRef.get) do
      match act with
      | .failDirect sid poolOwner line' =>
        match poolOwner with
        | some (pid, connId) => handlePoolSignals pid connId sid line' #[.failed none]
        | none => handleStandaloneSignals sid line' #[.failed none]
      | .cancelAndBreak sid poolOwner hasInflight =>
        if let some bs := (← stRef.get).sessions[sid]? then
          if hasInflight then fireCancel bs.line
          let (line', sigs) ← Wire.tell watch closeSock IO.monoMsNow bs.cfg bs.trusted bs.hosts bs.line .broken
          match poolOwner with
          | some (pid, connId) => handlePoolSignals pid connId sid line' sigs
          | none => handleStandaloneSignals sid line' sigs
    for (lid, ls) in (← stRef.get).listeners.toList do
      let setPhase (p : BgListenPhase) : BaseIO Unit :=
        stRef.modify fun st => { st with listeners := st.listeners.insert lid { ls with phase := p } }
      match ls.phase.tick ls.spec.client ls.spec.retry_ms ls.spec.quiet_ms ls.spec.answer_ms now with
      | .noop => pure ()
      | .dial => startListenerDial lid
      | .breakLine line =>
        let (line', sigs) ← Wire.tell watch closeSock IO.monoMsNow ls.spec.client ls.trusted ls.hosts line .broken
        handleListenSignals lid line' sigs
      | .probeDead line retryAt =>
        ls.spec.failure.set (some "probe timed out")
        discard <| Wire.shutSocket closeSock line
        setPhase (.idle retryAt)
      | .probeAsk line pr' =>
        let (line', reqId, sigs) ← Wire.submit watch closeSock IO.monoMsNow ls.spec.client ls.trusted ls.hosts line
          (.statement { sql := "SELECT 1" })
        setPhase (.active line' pr' (some reqId))
        handleListenSignals lid line' sigs
      | .probeSleep nextPhase => setPhase nextPhase
  let mut events := ByteArray.empty
  let mut idleSince : Option Nat := none
  repeat
    let cmds ← rt.gate.atomically do
      let g ← get; set { g with inbox := #[] }; return g.inbox
    if !cmds.isEmpty then idleSince := none
    for cmd in cmds do processCmd cmd
    if (← stRef.get).stopping then break
    let extra ← stRef.modifyGet fun st => (st.moreReadable, { st with moreReadable := #[] })
    if !extra.isEmpty then idleSince := none
    for (sock, flags) in extra do handleSocket sock flags
    tickAll
    let stNow ← stRef.get
    if stNow.stopping then break
    if BgStateOf.canPark stNow then
      let now ← IO.monoMsNow
      match idleSince with
      | none => idleSince := some now
      | some t0 =>
        if t0 + bgParkIdle_ms ≤ now then
          let parked ← rt.gate.atomically do
            let g ← get
            if g.inbox.isEmpty then set { g with worker := none }; return true
            else return false
          if parked then return
          idleSince := none
    else idleSince := none
    let waitMs := BgStateOf.nextTimeoutMs (fun sp => (sp.client, sp.quiet_ms, sp.answer_ms))
      (← IO.monoMsNow) stNow
    let waitMs := if idleSince.isSome then min waitMs 50 else waitMs
    events ← Loop.wait loopFd events waitMs
    for i in [0:events.size / 8] do
      let ev := Loop.event events i.toUSize
      let sock := (ev >>> 8).toUInt32
      let flags := ev &&& 0xFF
      if sock == pipeRead then
        repeat
          if (← Loop.receive pipeRead) ≥ Loop.ended then break
      else
        idleSince := none
        handleSocket sock flags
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
  Loop.close pipeRead; Loop.close pipeWrite; Loop.close loopFd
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
  if let some rt ← bgManager.atomically (modifyGet BgManagerOf.release) then
    let task ← rt.gate.atomically do
      let g ← get
      let inbox := g.inbox.push .shutdown
      match g.worker with
      | some t => set { g with inbox }; return t
      | none =>
        let t ← IO.asTask (prio := .dedicated) (bgLoopMain rt (bgSend rt) releaseBgLoop)
        set ({ inbox, worker := some t } : BgGate); return t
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
        Loop.close pipeRead; Loop.close pipeWrite; Loop.close loopFd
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
    cfg, policy
    state := ← IO.mkRef {}
    budget := ← Budget.new policy.max
    resolvers := ← IO.mkRef (0, {})
    closed := ← IO.mkRef false
    bg := ← Std.Mutex.new none }

/-- Total open + opening connections across all HTTP cores and `BgLoop` sharing this pool's budget. -/
def openConnections (p : Pool) : BaseIO Nat := p.budget.opened

private def ensureBg (p : Pool) : IO (Option PoolRuntime) := do
  if ← p.closed.get then return none
  if let some pr ← p.bg.atomically get then return some pr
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
    hosts.release; releaseBgLoop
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
    try return .ok (← work s)
    finally p.checkin conn s

def close (p : Pool) : Async Unit := do
  p.closed.set true
  let pr? ← p.bg.atomically do
    let cur ← get; set (none : Option PoolRuntime); return cur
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
  unless ← h.stopped.modifyGet fun s => (!s, true) do return
  let done ← IO.Promise.new
  bgSend h.rt (.removeListener h.lid done)
  awaitPromise done ()
  releaseBgLoop

end Lanes.Postgres
