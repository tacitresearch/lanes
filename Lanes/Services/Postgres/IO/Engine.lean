/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Std.Async
public import Lanes.Db.CallFlow
public import Lanes.Lib.Crypto.Certificate
public import Lanes.Lib.Crypto.Random
public import Lanes.Lib.Net.IO.Channel
public import Lanes.Lib.Net.IO.Hint
public import Lanes.Lib.Net.IO.Loop
public import Lanes.Lib.Net.IO.Resolve
public import Lanes.Lib.Net.IO.Tls
public import Lanes.Services.Postgres.EngineState
public import Lanes.Services.Postgres.Live
public import Lanes.Runtime.IO.Socket

/-!
Thin IO shell for the `Loop`-backed PostgreSQL transport (`Wire`) and the shared DNS `HostBook`. All pure state transitions live in
`Lanes/Services/Postgres/EngineState.lean`; `Postgres.Core` (`Lanes/Services/Postgres/IO/Core.lean`)
runs them.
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
      repeat
        if waited ≥ interval then break
        if ← done.get then break
        IO.sleep 20
        waited := waited + 20
      if ← done.get then break
      let found ← look
      address.modify (Dial.resolved · found)

private def acquireResolver (table : ResolverTable) (name : String) (every_ms : Nat) :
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

private def releaseResolver (table : ResolverTable) (name : String) (r : SharedResolver) : BaseIO Unit := do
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

def defaultRandomBytes (n : Nat) : BaseIO (Except String ByteArray) := do
  match ← (randomBytes n.toUSize).toBaseIO with
  | .ok b => return .ok b
  | .error e => return .error (toString e)

/-- Start a non-blocking out-of-band `CancelRequest` connection on the loop. -/
def startCancel (watch : UInt32 → BaseIO Bool) (addr : ByteArray) (port : UInt16)
    (bytes : ByteArray) (now_ms : Nat) (net : Loop.Ops := .real) : BaseIO (Option Cancel) := do
  let socket ← net.connect addr port
  if socket == Loop.failed then return none
  if !(← watch socket) then
    net.close socket
    return none
  return some { socket, bytes, since_ms := now_ms }

/-- Advance a `CancelRequest` socket; returns `none` once written and closed. -/
def Cancel.step (close : UInt32 → BaseIO Unit) (c : Cancel) (flags : UInt64)
    (net : Loop.Ops := .real) : BaseIO (Option Cancel) := do
  if flags &&& 4 != 0 then
    close c.socket
    return none
  if flags &&& 2 != 0 then
    match ← Runtime.Socket.flush c.socket c.bytes c.sent net.write with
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

private def writeRaw (line : Line) (bytes : ByteArray) (net : Loop.Ops := .real) : BaseIO (Option Line) := do
  if line.closed || bytes.isEmpty then return some line
  let out := line.out
  let line := { line with out := .empty }
  if !line.connected then return some { line with out := out ++ bytes }
  match ← Runtime.Socket.push line.socket out line.sent bytes net.write with
  | some (out, sent) => return some { line with out, sent }
  | none => return none

private def write (line : Line) (bytes : ByteArray) (net : Loop.Ops := .real) : BaseIO (Option Line) := do
  match line.phase with
  | .up =>
    let some sealed ← Channel.encrypt line.session bytes | return none
    writeRaw line sealed net
  | .clear | .shaking | .failed => writeRaw line bytes net

private def startTlsSession (clientCfg : Client.Config) (trusted : Option Tls.Trusted) (targetHost : String) :
    BaseIO (Except String Tls.Session) := do
  let some trust := trusted | return .error "no certificates to trust were read"
  let name := clientCfg.serverName.getD targetHost
  let chainOnly := match clientCfg.sslmode with
    | .verifyFull => false
    | .disable | .verifyCa => true
  match ← (Tls.Session.startTrusted trust name ["postgresql"] chainOnly).toBaseIO with
  | .ok s => return .ok s
  | .error e => return .error (toString e)

private def shake (line : Line) (session : Tls.Session) (net : Loop.Ops := .real) :
    BaseIO (Line × Option Conn.Event) := do
  let step ← session.handshake.toBaseIO
  let some line ← writeRaw line (← Channel.pending (some session)) net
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
    (lastClosing : Option Closing := none) (net : Loop.Ops := .real)
    (randomBytesFn : Nat → BaseIO (Except String ByteArray) := defaultRandomBytes) :
    BaseIO (Option (Line × List Conn.Action)) := do
  let mut rest := plan
  repeat
    match rest with
    | [] => return none
    | (want, target) :: tail =>
      rest := tail
      let some addr ← hosts.resolve target.host | continue
      let socket ← net.connect addr target.port
      if socket == Loop.failed then continue
      if !(← watch socket) then
        net.close socket
        continue
      let .ok nonceBytes ← randomBytesFn 18
        | do close socket; continue
      let nonce := Base64.encode .std nonceBytes
      return some (startLine socket addr target want tail clientCfg nonce now_ms lastClosing)
  return none

/-- Execute `actions` on `line`, delegating HA probe, failover, and close decisions to `EngineState`. -/
def run (watch : UInt32 → BaseIO Bool) (close : UInt32 → BaseIO Unit) (now_ms : BaseIO Nat)
    (clientCfg : Client.Config) (trusted : Option Tls.Trusted) (hosts : HostBook)
    (line : Line) (actions : List Conn.Action) (net : Loop.Ops := .real)
    (randomBytesFn : Nat → BaseIO (Except String ByteArray) := defaultRandomBytes) :
    BaseIO (Line × Array Signal) := do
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
        match ← write line bytes net with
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
            if let some l' ← write line b net then line := l'
          line ← shutSocket close line
          match ← dialPlan watch close (← now_ms) clientCfg hosts line.dialRest none net randomBytesFn with
          | some (nextLine, nextActs) =>
            signals := signals.push (.redialed oldSock nextLine.socket)
            line := nextLine
            todo := nextActs
          | none =>
            signals := signals.push (.failed none)
      | .notified .. => pure ()
      | .startTls =>
        let made ← startTlsSession clientCfg trusted line.target.host
        line := { line with phase := Dial.begin made.toOption.isSome, session := made.toOption }
        let told ← match made with
          | .ok session =>
            let (l, t) ← shake line session net
            line := l
            pure t
          | .error why => pure (some (.insecure why))
        if let some event := told then
          let (l, more) := stepConn line event
          line := l
          todo := more ++ todo
      | .close why =>
        let oldSock := line.socket
        let decision := stepClose line why
        line ← shutSocket close line
        match decision with
        | .closed w => signals := signals.push (.closed w)
        | .failed w => signals := signals.push (.failed (some w))
        | .redial dialRest w =>
          match ← dialPlan watch close (← now_ms) clientCfg hosts dialRest (some w) net randomBytesFn with
          | some (nextLine, nextActs) =>
            signals := signals.push (.redialed oldSock nextLine.socket)
            line := nextLine
            todo := nextActs
          | none =>
            signals := signals.push (.failed (some w))
  return (line, signals)

def tell (watch : UInt32 → BaseIO Bool) (close : UInt32 → BaseIO Unit) (now_ms : BaseIO Nat)
    (clientCfg : Client.Config) (trusted : Option Tls.Trusted) (hosts : HostBook)
    (line : Line) (event : Conn.Event) (net : Loop.Ops := .real)
    (randomBytesFn : Nat → BaseIO (Except String ByteArray) := defaultRandomBytes) :
    BaseIO (Line × Array Signal) := do
  let (line, actions) := stepConn line event
  run watch close now_ms clientCfg trusted hosts line actions net randomBytesFn

def submit (watch : UInt32 → BaseIO Bool) (close : UInt32 → BaseIO Unit) (now_ms : BaseIO Nat)
    (clientCfg : Client.Config) (trusted : Option Tls.Trusted) (hosts : HostBook)
    (line : Line) (request : Request) (net : Loop.Ops := .real)
    (randomBytesFn : Nat → BaseIO (Except String ByteArray) := defaultRandomBytes) :
    BaseIO (Line × Nat × Array Signal) := do
  let (line, number, actions) := submitStep line request (← now_ms)
  let (line, sigs) ← run watch close now_ms clientCfg trusted hosts line actions net randomBytesFn
  return (line, number, sigs)

/-- Process socket readiness on `line` with a `readRoundsMax` (16-round) cap matching `Cores.pump`.
Returns `(line, signals, hitCap)` where `hitCap = true` means more bytes may remain unread. -/
def ready (watch : UInt32 → BaseIO Bool) (close : UInt32 → BaseIO Unit) (now_ms : BaseIO Nat)
    (clientCfg : Client.Config) (trusted : Option Tls.Trusted) (hosts : HostBook)
    (line : Line) (flags : UInt64) (net : Loop.Ops := .real)
    (randomBytesFn : Nat → BaseIO (Except String ByteArray) := defaultRandomBytes) :
    BaseIO (Line × Array Signal × Bool) := do
  let mut line := line
  let mut signals : Array Signal := #[]
  let mut hitCap := false
  let stepEvent := fun (l : Line) (ev : Conn.Event) =>
    tell watch close now_ms clientCfg trusted hosts l ev net randomBytesFn
  if flags &&& 2 != 0 && !line.closed then
    let out := line.out
    line := { line with connected := true, out := .empty }
    match ← Runtime.Socket.flush line.socket out line.sent net.write with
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
        match ← net.read line.socket 65536 with
        | .bytes raw =>
          match ← (session.feed raw).toBaseIO with
          | .ok () =>
            let (l, told) ← shake line session net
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
        let got ← Channel.read line.socket tls want.toUSize net.read
        match ← writeRaw line (← Channel.pending tls) net with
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

def awaitPromise {α : Type} (p : IO.Promise α) (fallback : α) : Async α := do
  match ← Net.resolved p with
  | some v => return v
  | none => return fallback

/-! ## A pool: its server, its limits, and the resolvers its loops share -/

/-- A server, how many connections its `Database` and loops hold between them (split by
`Postgres.coreSlice`), and the resolvers they share. -/
structure Pool where
  cfg : Client.Config
  policy : Lanes.Pool.Config
  resolvers : ResolverTable
  /-- The writer-side excess-row prune of `lanes_announced`, one for every core on the pool, so an
  instance has at most one in flight (`Live.Pruner`). -/
  pruner : IO.Ref Live.Pruner

namespace Pool

def new (cfg : Client.Config) (policy : Lanes.Pool.Config := {}) : BaseIO Pool :=
  return { cfg, policy, resolvers := ← IO.mkRef (0, {}), pruner := ← IO.mkRef (.idle 0) }

end Pool

end Lanes.Postgres
