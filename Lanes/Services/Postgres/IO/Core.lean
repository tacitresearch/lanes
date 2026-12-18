/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Services.Postgres.CoreMachine
public import Lanes.Services.Postgres.IO.Engine
public import Lanes.Db.Backend
public import Lanes.Db.IO.Counts
public import Lanes.Lib.Time.IO.Clock
public import Lanes.Runtime.LoopPlace

/-!
Thin IO shell for the typed PostgreSQL driver: `Postgres.Core` holds a single linear
`IO.Ref (Core.State ...)` and delegates all pool, retry, id-supply, cancel, deadline, and stop
decisions to the pure total transition function `Core.turn` (`Lanes/Services/Postgres/CoreMachine.lean`).
-/

public section

namespace Lanes.Postgres

open Std Std.Async Lanes.Db Lanes.Runtime

/-! ## Sequence ID source -/

structure Source where
  sequence : Sql.Sequence

/-! ## Real ON-LOOP `DbM` per-core driver (`Core`, `onCores`) -/

abbrev Core.Step := Core.StepOf (BaseIO Unit)
abbrev Core.FailFn := Outcome Empty Empty → BaseIO Unit
abbrev Core.Line := Core.LineOf Tls.Session (BaseIO Unit) Core.FailFn
abbrev Core.IOState := Core.State Tls.Session (BaseIO Unit) Core.FailFn
abbrev Core.IOEvent := Core.Event Tls.Session (BaseIO Unit) Core.FailFn
abbrev Core.IOAction := Core.Action Tls.Session (BaseIO Unit) Core.FailFn

def Core.defaultJitter : BaseIO Nat := do
  match ← (Random.randomNat 4).toBaseIO with
  | .ok j => return j
  | .error _ => return 0

/-- Per-core PostgreSQL `DbM` driver running `QueryM`, `watchQuery`, and `TxnM` directly on the
HTTP core's `Loop` with zero offload hops, on its own slice of the pool's connections
(`corePool`), sharing `HostBook`, `Wire`, 1-RTT `both` pipelining, lazy `freshId`,
`lanes_announced`, and Gate `504` `CancelRequest`. -/
structure Core where
  pool : Pool
  cfg : Core.Config
  place : LoopPlace
  hosts : HostBook
  trusted : Option Tls.Trusted
  counts : Option Counts
  state : IO.Ref Core.IOState
  net : Loop.Ops := .real
  randomBytesFn : Nat → BaseIO (Except String ByteArray) := Wire.defaultRandomBytes
  jitterFn : BaseIO Nat := Core.defaultJitter

namespace Core

private partial def eraseStep {eff : Effect} {S E α : Type} [DbState S]
    (iso : Isolation) (m : Moment) (liveTables : List String)
    (trackChanges trackSpans : Bool)
    (onCommit : α × Option Version × List Span → BaseIO Unit)
    (onAbort : E → BaseIO Unit) :
    LiveStage.Step eff S E α → Step
  | .done (.committed v) => .done (.committed ()) (some (onCommit v))
  | .done (.aborted e) => .done (.aborted ()) (some (onAbort e))
  | .done (.refused why) => .done (.refused why) none
  | .done .conflict => .done .conflict none
  | .done .dropped => .done .dropped none
  | .done (.error code) => .done (.error code) none
  | .done .unknown => .done .unknown none
  | .needId slot k inTx changed seen spans version =>
    .needId slot (fun id =>
      eraseStep iso m liveTables trackChanges trackSpans onCommit onAbort
        (LiveStage.advance iso m liveTables trackChanges inTx (slot + 1)
          changed seen spans version (k id))) inTx
  | .send req stage =>
    .send req (fun reply =>
      eraseStep iso m liveTables trackChanges trackSpans onCommit onAbort
        (stage.next iso m liveTables trackChanges trackSpans reply)) stage.isCommit

private def applyCount (core : Core) (call : CallKind) (ev : CountEvent) : BaseIO Unit := do
  if let (some c, some kind) := (core.counts, call.counted?) then
    match ev with
    | .called => c.count kind Tally.called
    | .attempted a => c.count kind (·.attempted a)
    | .ended o => c.count kind (·.ended o)
    | .endedEmpty o => c.count kind (·.ended o)

private def closeSocket (core : Core) (sock : UInt32) : BaseIO Unit := do
  core.state.modify fun st =>
    let sockets := st.sockets
    let st := { st with sockets := {} }
    { st with sockets := sockets.erase sock }
  core.place.close sock

private def keepLine (core : Core) (id : Nat) (line : Line) : BaseIO Unit :=
  core.state.modify fun st =>
    if line.wire.closed && !line.wire.opened then
      let sockets := st.sockets
      let st : IOState := { st with sockets := {} }
      { st with sockets := sockets.erase line.wire.socket }
    else
      let lines := st.lines
      let st : IOState := { st with lines := {} }
      { st with lines := lines.insert id line }

private def turnOnce (core : Core) (ev : IOEvent) : BaseIO (Array IOAction) :=
  core.state.modifyGet fun st =>
    let (st', acts) := turn core.cfg st ev
    (acts, st')

private def finishWire (core : Core) (id : Nat) (line : Line) (w' : Wire.Line)
    (sigs : Array Wire.Signal) (hitCap : Bool) (flags : UInt64) : BaseIO (Array IOAction) := do
  if sigs.isEmpty && !hitCap then
    core.keepLine id { line with wire := w' }
    return #[]
  let now ← core.place.now_ms
  core.turnOnce (.wireDone id line w' sigs hitCap flags now)

private def execActions (core : Core) (initial : Array IOAction) : BaseIO Unit := do
  let mut queue := initial
  let mut idx := 0
  while h : idx < queue.size do
    let act := queue[idx]
    idx := idx + 1
    let more : Array IOAction ← match act with
      | .dial =>
        let cfg := core.pool.cfg
        let opened ← Wire.dialPlan core.place.watch (core.closeSocket) (← core.place.now_ms)
          cfg core.hosts cfg.dialPlan none core.net core.randomBytesFn
        core.turnOnce (.dialed opened (← core.place.now_ms))
      | .runWire id line connActs =>
        let (w', sigs) ← Wire.run core.place.watch (core.closeSocket) core.place.now_ms
          core.pool.cfg core.trusted core.hosts line.wire connActs core.net core.randomBytesFn
        core.finishWire id line w' sigs false 0
      | .dropWire _ wire =>
        let (w', _) ← Wire.tell core.place.watch (core.closeSocket) core.place.now_ms
          core.pool.cfg core.trusted core.hosts { wire with opened := false } .stop core.net core.randomBytesFn
        discard <| Wire.shutSocket (core.closeSocket) w'
        pure #[]
      | .fireCancel id peerAddr peerPort bytes retireLine =>
        if let some c ← Wire.startCancel core.place.watch peerAddr peerPort bytes
            (← core.place.now_ms) core.net then
          core.turnOnce (.cancelStarted id c retireLine)
        else pure #[]
      | .needJitter job attempt =>
        let jitter ← core.jitterFn
        core.turnOnce (.retryJitter job attempt jitter (← core.place.now_ms))
      | .closeSocket sock =>
        core.place.close sock
        pure #[]
      | .deliver d => d; pure #[]
      | .fail f outcome => f outcome; pure #[]
      | .count call ev => core.applyCount call ev; pure #[]
      | .pruneFinished => core.pool.pruner.modify (·.finished); pure #[]
      | .pruneWrote =>
        if ← core.pool.pruner.modifyGet (·.wrote (Live.pruneEvery core.cfg.announced_max)) then
          core.turnOnce (.startPrune (← core.place.now_ms))
        else pure #[]
    if !more.isEmpty then
      if idx >= 64 then
        queue := queue.extract idx queue.size ++ more
        idx := 0
      else
        queue := queue ++ more
    else if idx >= 64 && idx == queue.size then
      queue := #[]
      idx := 0

private def step (core : Core) (ev : IOEvent) : BaseIO Unit := do
  let acts ← core.turnOnce ev
  if !acts.isEmpty then core.execActions acts

private def ready (core : Core) (socket : UInt32) (flags : UInt64) : BaseIO Unit := do
  -- Fast check for cancel socket vs data socket in one state lock
  let taken ← core.state.modifyGet fun st =>
    let cancels := st.cancels
    match cancels[socket]? with
    | some c =>
      let st : IOState := { st with cancels := {} }
      (Sum.inl c, { st with cancels := cancels.erase socket })
    | none =>
      match st.sockets[socket]? with
      | none => (Sum.inr none, st)
      | some id =>
        let lines := st.lines
        match lines[id]? with
        | none => (Sum.inr none, st)
        | some line =>
          let st : IOState := { st with lines := {} }
          (Sum.inr (some (id, line)), { st with lines := lines.erase id })
  match taken with
  | .inl c =>
    if let some c' ← c.step core.place.close flags core.net then
      core.state.modify fun st =>
        let cancels := st.cancels
        let st : IOState := { st with cancels := {} }
        { st with cancels := cancels.insert socket c' }
  | .inr none => pure ()
  | .inr (some (id, line)) =>
    let (w', sigs, hitCap) ← Wire.ready core.place.watch (core.closeSocket) core.place.now_ms
      core.pool.cfg core.trusted core.hosts line.wire flags core.net core.randomBytesFn
    let acts ← core.finishWire id line w' sigs hitCap flags
    if !acts.isEmpty then core.execActions acts

private def start (core : Core) (reqId : ReqId) (call : CallKind)
    (s : Step) (onFinalFailure : FailFn) : BaseIO Unit := do
  core.step (.start reqId call s onFinalFailure (← core.place.now_ms))

private def enqueue {eff : Effect} {S E α : Type} [DbState S] (core : Core) (liveTables : List String)
    (reqId : ReqId) (kind : String) (moment : Moment) (watch : Bool) (start : LiveStage.Step eff S E α)
    (onCommit : α × Option Version × List Span → BaseIO Unit)
    (onAbort : E → BaseIO Unit)
    (onFinalFailure : FailFn) : BaseIO Unit := do
  let iso := isolationOf eff
  let trackChanges := !watch && iso == .serializable && !liveTables.isEmpty
  core.start reqId (if trackChanges then .announces kind else .counted kind)
    (eraseStep iso moment liveTables trackChanges watch onCommit onAbort start) onFinalFailure

/-- Run `s` on one connection checked out for it, attempted again as `CallFlow` decides. -/
def script {E α : Type} (core : Core) (reqId : ReqId) (kind : Option String)
    (s : Script (Attempt E α)) (onDone : Outcome E α → BaseIO Unit) : BaseIO Unit :=
  core.start reqId (match kind with | some k => .counted k | none => .uncounted)
    (StepOf.ofScript onDone false s) fun outcome => onDone (unanswered outcome)

private def query {S E β : Type} [DbState S] (core : Core) (liveTables : List String) (reqId : ReqId)
    (moment : Moment) (q : QueryM S E β)
    (onDone : Outcome E β → BaseIO Unit) (kind : String := "query") : BaseIO Unit :=
  core.enqueue liveTables reqId kind moment false
    (LiveStage.begin (isolationOf .read) moment liveTables q)
    (fun (a, _, _) => onDone (.ok a))
    (fun e => onDone (.aborted e))
    (fun outcome => onDone (unanswered outcome))

private def watchQuery {S E β : Type} [DbState S] (core : Core) (liveTables : List String) (reqId : ReqId)
    (moment : Moment) (q : QueryM S E β)
    (onDone : Outcome E (β × Version × List Span) → BaseIO Unit) (kind : String := "watch") : BaseIO Unit :=
  core.enqueue liveTables reqId kind moment true (LiveStage.beginWatch q)
    (fun (a, ver?, spans) =>
      match ver? with
      | some v => onDone (liveChecked liveTables (.ok (a, v, spans)))
      | none => onDone (.failed (.refused "a live query answered no version")))
    (fun e => onDone (.aborted e))
    (fun outcome => onDone (unanswered outcome))

private def txn {S E R : Type} [DbState S] (core : Core) (liveTables : List String) (reqId : ReqId)
    (kind : String) (moment : Moment)
    (t : TxnM S E R) (onDone : Outcome E R → BaseIO Unit) : BaseIO Unit :=
  core.enqueue liveTables reqId kind moment false
    (LiveStage.begin (isolationOf .write) moment liveTables t)
    (fun (a, _, _) => onDone (.ok a))
    (fun e => onDone (.aborted e))
    (fun outcome => onDone (unanswered outcome))

private def tick (core : Core) : BaseIO Unit := do
  let more ← core.state.modifyGet fun st =>
    (st.moreReadable, { st with moreReadable := #[] })
  for (sock, flags) in more do core.ready sock flags
  core.step (.tick (← core.place.now_ms))

private def wakeAtIO (core : Core) : BaseIO (Option Nat) := do
  let now ← core.place.now_ms
  let st ← core.state.get
  return Core.wakeAt core.cfg st now

def cancel (core : Core) (reqId : ReqId) : BaseIO Unit := do
  core.step (.cancel reqId (← core.place.now_ms))

def stop (core : Core) : BaseIO Unit := do
  -- A timeout may be followed immediately by runner shutdown. A connecting
  -- cancel socket is not writable yet. Give the whole set one bounded wait
  -- for readiness, then let the normal stop transition close any leftovers.
  let pending := (← core.state.get).cancels
  unless pending.isEmpty do
    let loop ← core.net.new
    if loop != Loop.failed then
      for (fd, _) in pending do discard <| core.net.add loop fd
      let events ← core.net.wait loop .empty 50
      for i in [0:events.size / 8] do
        let ev := core.net.event events i.toUSize
        let fd := (ev >>> 8).toUInt32
        if (← core.state.get).cancels.contains fd then core.ready fd (ev &&& 0xff)
      core.net.close loop
  core.step (.stop (← core.place.now_ms))
  core.hosts.release

def lastFailure (core : Core) : BaseIO (Option Closing) := do
  return (← core.state.get).lastFailure

def openOnPlace (pool : Pool) (policy : Lanes.Pool.Config) (source : Option Source)
    (counts : Option Counts) (flowCfg : CallFlow.Config) (checkout_ms : Nat)
    (announced_max : Nat) (place : LoopPlace)
    (net : Loop.Ops := .real)
    (randomBytesFn : Nat → BaseIO (Except String ByteArray) := Wire.defaultRandomBytes)
    (jitterFn : BaseIO Nat := Core.defaultJitter) : IO Core := do
  let clientCfg := pool.cfg
  let trusted ← if clientCfg.sslmode == .disable then pure none else some <$> Tls.Trusted.load clientCfg.trust
  let hosts ← HostBook.acquire pool.resolvers clientCfg
  let cfg : Core.Config := {
    client := clientCfg, policy, flow := flowCfg, checkout_ms, announced_max
    sequence := source.map (·.sequence) }
  return {
    pool, cfg, place, hosts, trusted
    counts := ← counts.mapM (·.part)
    state := ← IO.mkRef {}
    net, randomBytesFn, jitterFn }

/-- The hooks a `Runtime.Runner` calls of a core on its thread. -/
def hooks (core : Core) : Runtime.Runner.Hooks where
  ready := core.ready
  tick := core.tick
  wakeAt := core.wakeAtIO
  stop := core.stop
  keepsThread := true

/-- The core's driver of `QueryM S E`, `watchQuery` and `TxnM S E`, each counted under the kind it
is given. -/
def driver (S E : Type) [DbState S] (core : Core) (liveTables : List String) :
    Db.Driver S E (fun R => String × TxnM S E R) where
  query := fun id kind moment q onDone => core.query liveTables id moment q onDone kind
  watchQuery := some fun id kind moment q onDone => core.watchQuery liveTables id moment q onDone kind
  txn := fun id moment (kind, t) onDone => core.txn liveTables id kind moment t onDone
  cancel := core.cancel
  ready := core.ready
  tick := core.tick
  wakeAt := core.wakeAtIO
  stop := core.stop

end Core

/-- The store on each core's loop: `QueryM S E`, `watchQuery` and `TxnM S E` with the kind it
is counted under, with no offload thread. -/
def onCores (S E : Type) [DbState S] (pool : Pool) (runner_max : Nat) (source : Option Source := none)
    (counts : Option Counts := none) (liveTables : List String := [])
    (flowCfg : CallFlow.Config := {}) (checkout_ms : Nat := 10000)
    (announced_max : Nat := Live.announced_max)
    (net : Loop.Ops := .real)
    (randomBytesFn : Nat → BaseIO (Except String ByteArray) := Wire.defaultRandomBytes)
    (jitterFn : BaseIO Nat := Core.defaultJitter) :
    Db.Backend S E (fun R => String × TxnM S E R) where
  State := Core
  openCore := fun place => do
    if let some why := sliceProblem pool.policy.max runner_max place.cores then
      throw (IO.userError s!"lanes: PostgreSQL: {why}")
    Core.openOnPlace pool (corePool pool.policy runner_max place.cores place.index) source
      counts flowCfg checkout_ms announced_max place net randomBytesFn jitterFn
  driver := fun core => Core.driver S E core liveTables

end Lanes.Postgres
