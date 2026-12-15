/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Services.Postgres.Script
public import Lanes.Services.Postgres.IO.CoreState
public import Lanes.Services.Postgres.IO.Engine
public import Lanes.Db.Backend
public import Lanes.Db.IO.Counts
public import Lanes.Lib.Time.IO.Clock

/-!
Thin IO shell for the typed PostgreSQL driver: `Postgres.Core` runs `DbM` attempts and `Script`s on a
`Loop`, on each HTTP core (`onCores`) and on the thread of a database's `Runtime.Runner`. Pure slice
arithmetic and DDL builders live in `Lanes/Services/Postgres/CoreState.lean`, and on-loop job/step
planners in `Lanes/Services/Postgres/IO/CoreState.lean`.
-/

public section

namespace Lanes.Postgres

open Std Std.Async Lanes.Db Lanes.Runtime

/-! ## Sequence ID source -/

structure Source where
  sequence : Sql.Sequence

/-! ## Real ON-LOOP `DbM` per-core driver (`Core`, `onCores`) -/

abbrev Core.Line := Core.LineOf Tls.Session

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
  source : Option Source
  flowCfg : CallFlow.Config
  checkout_ms : Nat
  announced_max : Nat
  place : LoopPlace
  hosts : HostBook
  trusted : Option Tls.Trusted
  policy : Lanes.Pool.Config
  counts : Option Counts
  poolState : IO.Ref Lanes.Pool.State
  lines : IO.Ref (Std.HashMap Nat Core.Line)
  sockets : IO.Ref (Std.HashMap UInt32 Nat)
  cancels : IO.Ref (Std.HashMap UInt32 Wire.Cancel)
  opening : IO.Ref (List Nat)
  clients : IO.Ref (Std.HashMap Nat (Core.Want × Nat))
  fresh : IO.Ref Nat
  retries : IO.Ref (Array (Nat × Core.Todo))
  supply : IO.Ref Ids.Supply
  todo : IO.Ref (Array Core.Todo)
  moreReadable : IO.Ref (Array (UInt32 × UInt64))
  /-- Why the last connection that failed to open closed. -/
  lastFailure : IO.Ref (Option Closing)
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
  | .done (.committed v) => .done (.committed ()) (onCommit v)
  | .done (.aborted e) => .done (.aborted ()) (onAbort e)
  | .done (.refused why) => .done (.refused why) (pure ())
  | .done .conflict => .done .conflict (pure ())
  | .done .dropped => .done .dropped (pure ())
  | .done (.error code) => .done (.error code) (pure ())
  | .done .unknown => .done .unknown (pure ())
  | .needId slot k inTx changed seen spans version =>
    .needId slot (fun id =>
      eraseStep iso m liveTables trackChanges trackSpans onCommit onAbort
        (LiveStage.advance iso m liveTables trackChanges inTx (slot + 1)
          changed seen spans version (k id))) inTx
  | .send req stage =>
    .send req (fun reply =>
      eraseStep iso m liveTables trackChanges trackSpans onCommit onAbort
        (stage.next iso m liveTables trackChanges trackSpans reply)) stage.isCommit

private def push (core : Core) (item : Todo) : BaseIO Unit :=
  core.todo.modify (·.push item)

private def number (core : Core) : BaseIO Nat :=
  core.fresh.modifyGet fun n => (n, n + 1)

private def count (core : Core) (call : CallKind) (f : Tally → Tally) : BaseIO Unit := do
  if let (some c, some kind) := (core.counts, call.counted?) then c.count kind f

private def takeLine (core : Core) (id : Nat) : BaseIO (Option Line) :=
  core.lines.modifyGet fun lines => (lines[id]?, lines.erase id)

private def putLine (core : Core) (id : Nat) (line : Line) : BaseIO Unit :=
  core.lines.modify (·.insert id line)

private def closeSocket (core : Core) (sock : UInt32) : BaseIO Unit := do
  core.sockets.modify (·.erase sock)
  core.place.close sock

/-- Start a `CancelRequest` for what `line` runs; whether one was started. -/
private def fireCancel (core : Core) (line : Line) : BaseIO Bool := do
  let some bytes := line.wire.conn.cancelBytes | return false
  let some c ← Wire.startCancel core.place.watch line.wire.peerAddr line.wire.peerPort bytes
    (← core.place.now_ms) core.net | return false
  core.cancels.modify (·.insert c.socket c)
  return true

private def checkin (core : Core) (id : Nat) (reusable : Bool) : BaseIO Unit :=
  core.push (.pool (.checkin id reusable))

/-- Try to obtain a lazy `freshId` without a wire round-trip (from `job.rstate` memo or
`core.supply`). Fails closed (`.error none`) when `core.source = none`. -/
private def tryDrawLocalId (core : Core) (job : Job) (slot : Nat) :
    BaseIO (Except (Option Source) Int64) := do
  if let some cached := CallFlow.takeId (← job.rstate.get) slot then
    return .ok cached
  match core.source with
  | none => return .error none
  | some src =>
    match ← core.supply.modifyGet (·.take core.policy.max 1) with
    | some n =>
      let id := Int64.ofNat n
      job.rstate.modify (CallFlow.recordId · id)
      return .ok id
    | none => return .error (some src)

/-- A call given up on sends nothing more on its line: the attempt ends there, and the
connection, which may be inside its transaction, is closed. -/
private def giveUpOnLine (core : Core) (id : Nat) (line : Line) (job : Job) : BaseIO Line := do
  core.checkin id false
  core.push (.ended job .dropped (pure ()))
  return { line with use := .idle }

mutual

private partial def advanceOnLine (core : Core) (id : Nat) (line : Line) (job : Job) :
    Step → BaseIO Line
  | .send request onReply isCommit => do
    if (← job.rstate.get).cancelled then return ← giveUpOnLine core id line job
    let (w', num, moreSigs) ← Wire.submit core.place.watch (core.closeSocket) core.place.now_ms
      core.pool.cfg core.trusted core.hosts line.wire request core.net core.randomBytesFn
    handleSignals core id { line with wire := w', use := .attempt job onReply isCommit num } moreSigs
  | .needId slot onId _ => do
    if (← job.rstate.get).cancelled then return ← giveUpOnLine core id line job
    match ← core.tryDrawLocalId job slot with
    | .ok freshId => advanceOnLine core id line job (onId freshId)
    | .error (some src) =>
      let (w', num, moreSigs) ← Wire.submit core.place.watch (core.closeSocket) core.place.now_ms
        core.pool.cfg core.trusted core.hosts line.wire (.statement src.sequence.next) core.net core.randomBytesFn
      handleSignals core id { line with wire := w', use := .idsInTx job slot onId num } moreSigs
    | .error none =>
      let (w', num, moreSigs) ← Wire.submit core.place.watch (core.closeSocket) core.place.now_ms
        core.pool.cfg core.trusted core.hosts line.wire .rollback core.net core.randomBytesFn
      let failStep : Reply → Step := fun _ =>
        .done (.error "freshId requires a configured Postgres.Source") (pure ())
      handleSignals core id { line with wire := w', use := .attempt job failStep false num } moreSigs
  | .done attempt deliver => do
    core.checkin id line.poolable
    core.push (.ended job attempt deliver)
    return { line with use := .idle }

private partial def handleSignals (core : Core) (id : Nat) (line : Line) (sigs : Array Wire.Signal) :
    BaseIO Line := do
  let mut line := line
  for sig in sigs do
    match sig with
    | .redialed oldSock newSock =>
      core.sockets.modify fun m => (m.erase oldSock).insert newSock id
    | .opened =>
      core.opening.modify (·.erase id)
      core.push (.pool (.opened id))
    | .reply replied reply =>
      match line.use with
      | .idle => pure ()
      | .ids job _ onId awaited =>
        if replied == awaited then
          line := { line with use := .idle }
          core.checkin id line.poolable
          match core.source, Sql.rowsOf reply with
          | some src, some r =>
            match Sql.Sequence.fetched r with
            | some first =>
              core.supply.modify (·.refill core.policy.max first src.sequence.block 1)
              let freshId := Int64.ofNat first
              job.rstate.modify (CallFlow.recordId · freshId)
              core.push (.step job (onId freshId))
            | none => core.push (.ended job .dropped (pure ()))
          | none, _ | some _, none => core.push (.ended job .dropped (pure ()))
      | .idsInTx job _ onId awaited =>
        if replied == awaited then
          match core.source, Sql.rowsOf reply with
          | some src, some r =>
            match Sql.Sequence.fetched r with
            | some first =>
              core.supply.modify (·.refill core.policy.max first src.sequence.block 1)
              let freshId := Int64.ofNat first
              job.rstate.modify (CallFlow.recordId · freshId)
              line ← advanceOnLine core id { line with use := .idle } job (onId freshId)
            | none =>
              line ← advanceOnLine core id { line with use := .idle } job
                (.send .rollback (fun _ => .done .dropped (pure ())) false)
          | none, _ | some _, none =>
            line ← advanceOnLine core id { line with use := .idle } job
              (.send .rollback (fun _ => .done .dropped (pure ())) false)
      | .attempt job onReply _ awaited =>
        if replied == awaited then
          line ← advanceOnLine core id { line with use := .idle } job (onReply reply)
      | .prune awaited =>
        if replied == awaited then
          line := { line with use := .idle }
          core.pool.pruner.modify (·.finished)
          core.checkin id line.poolable
    | .failed why =>
      if let some w := why then core.lastFailure.set (some w)
      if line.use matches .prune _ then line := { line with use := .idle }; core.pool.pruner.modify (·.finished)
      if ← core.opening.modifyGet fun l => (l.contains id, l.erase id) then
        core.push (.pool .failed)
    | .closed _ =>
      if line.use matches .prune _ then line := { line with use := .idle }; core.pool.pruner.modify (·.finished)
      core.push (.pool (.checkin id false))
  return line

end

private def runSignals (core : Core) (id : Nat) (line : Line) (sigs : Array Wire.Signal) :
    BaseIO Line :=
  handleSignals core id line sigs

private def keep (core : Core) (id : Nat) (line : Line) : BaseIO Unit := do
  unless line.wire.closed && !line.wire.opened do core.putLine id line

private def open_ (core : Core) : BaseIO Unit := do
  let cfg := core.pool.cfg
  match ← Wire.dialPlan core.place.watch (core.closeSocket) (← core.place.now_ms) cfg core.hosts cfg.dialPlan
      none core.net core.randomBytesFn with
  | none => core.push (.pool .failed)
  | some (w, initActs) =>
    let id ← core.number
    core.sockets.modify (·.insert w.socket id)
    core.opening.modify (id :: ·)
    let (w', sigs) ← Wire.run core.place.watch (core.closeSocket) core.place.now_ms
      cfg core.trusted core.hosts w initActs core.net core.randomBytesFn
    core.keep id (← core.runSignals id { wire := w' } sigs)

private def drop (core : Core) (id : Nat) : BaseIO Unit := do
  if let some line ← core.takeLine id then
    let (w', _) ← Wire.tell core.place.watch (core.closeSocket) core.place.now_ms
      core.pool.cfg core.trusted core.hosts { line.wire with opened := false } .stop core.net core.randomBytesFn
    discard <| Wire.shutSocket (core.closeSocket) w'

private def submit (core : Core) (id : Nat) (request : Request) (use : Nat → Use) : BaseIO Bool := do
  let some line ← core.takeLine id | return false
  let (w', num, sigs) ← Wire.submit core.place.watch (core.closeSocket) core.place.now_ms
    core.pool.cfg core.trusted core.hosts line.wire request core.net core.randomBytesFn
  core.keep id (← core.runSignals id { wire := w', use := use num } sigs)
  return true

private def ready (core : Core) (socket : UInt32) (flags : UInt64) : BaseIO Unit := do
  if let some c ← core.cancels.modifyGet fun m => (m[socket]?, m.erase socket) then
    if let some c' ← c.step core.place.close flags core.net then
      core.cancels.modify (·.insert socket c')
    return
  let some id := (← core.sockets.get)[socket]? | return
  let some line ← core.takeLine id | return
  let (w', sigs, hitCap) ← Wire.ready core.place.watch (core.closeSocket) core.place.now_ms
    core.pool.cfg core.trusted core.hosts line.wire flags core.net core.randomBytesFn
  if hitCap && !w'.closed then
    core.moreReadable.modify (·.push (w'.socket, flags))
  core.keep id (← core.runSignals id { line with wire := w' } sigs)

private def checkout (core : Core) (want : Want) : BaseIO Unit := do
  let client ← core.number
  core.clients.modify (·.insert client (want, (← core.place.now_ms) + core.checkout_ms))
  core.push (.pool (.checkout client))

private def refused (core : Core) : Want → BaseIO Unit
  | .ids job .. | .attempt job .. => core.push (.ended job .dropped (pure ()))
  | .prune => core.pool.pruner.modify (·.finished)

private def pooled (core : Core) (event : Lanes.Pool.Event) : BaseIO Unit := do
  let actions ← core.poolState.modifyGet fun state =>
    let (state, actions) := Lanes.Pool.step core.policy state event
    (actions, state)
  for action in actions do
    match action with
    | .connect => core.open_
    | .give client conn =>
      match ← core.clients.modifyGet fun m => (m[client]?, m.erase client) with
      | some (want, _) =>
        let sent ← match want, core.source.map (·.sequence) with
          | .ids job slot onId, some q => core.submit conn (.statement q.next) (.ids job slot onId)
          | .ids .., none => pure false
          | .attempt job req onReply isCommit, some _
          | .attempt job req onReply isCommit, none =>
            core.submit conn req (.attempt job onReply isCommit)
          | .prune, some _
          | .prune, none => core.submit conn (.statement (Live.pruneExcess core.announced_max)) .prune
        unless sent do
          core.push (.pool (.checkin conn false))
          core.refused want
      | none => core.checkin conn true
    | .refuse client _ =>
      if let some (want, _) ← core.clients.modifyGet fun m => (m[client]?, m.erase client) then
        core.refused want
    | .close conn => core.drop conn

private def stepJob (core : Core) (job : Job) (s : Step) : BaseIO Unit := do
  match s with
  | .done attempt deliver => core.push (.ended job attempt deliver)
  | .send req onReply isCommit => core.checkout (.attempt job req onReply isCommit)
  | .needId slot onId _ =>
    match ← core.tryDrawLocalId job slot with
    | .ok freshId => core.push (.step job (onId freshId))
    | .error (some _) => core.checkout (.ids job slot onId)
    | .error none =>
      core.push (.ended job (.error "freshId requires a configured Postgres.Source") (pure ()))

def ended (core : Core) (job : Job) (attempt : Attempt Unit Unit) (deliver : BaseIO Unit) :
    BaseIO Unit := do
  core.count job.call (·.attempted attempt)
  let now ← core.place.now_ms
  let jitter ← core.jitterFn
  let rstate ← job.rstate.get
  match afterCancel rstate.cancelled (CallFlow.decide core.flowCfg rstate now jitter attempt) with
  | .done outcome =>
    core.count job.call (·.ended outcome)
    match outcome with
    | .ok () =>
      deliver
      if job.call matches .announces _ then
        if ← core.pool.pruner.modifyGet (·.wrote (Live.pruneEvery core.announced_max)) then
          core.checkout .prune
    | .aborted () => deliver
    | .failed why => job.onFinalFailure (.failed why)
    | .unknown why => job.onFinalFailure (.unknown why)
  | .retry wait next =>
    job.rstate.set next
    core.retries.modify (·.push (now + wait, .start job))

private def drain (core : Core) : BaseIO Unit := do
  repeat
    let todo ← core.todo.modifyGet fun t => (t, #[])
    if todo.isEmpty then break
    for item in todo do
      match item with
      | .pool event => core.pooled event
      | .start job => core.stepJob job (← job.startStep)
      | .step job next => core.stepJob job next
      | .ended job attempt deliver => core.ended job attempt deliver

private def start (core : Core) (reqId : ReqId) (call : CallKind)
    (step : Step) (onFinalFailure : Outcome Empty Empty → BaseIO Unit) : BaseIO Unit := do
  core.count call Tally.called
  let rstate ← IO.mkRef ({ started_ms := ← core.place.now_ms } : CallFlow.RetryState)
  core.push (.start { reqId, call, startStep := pure step, onFinalFailure, rstate })
  core.drain

private def enqueue {eff : Effect} {S E α : Type} [DbState S] (core : Core) (liveTables : List String)
    (reqId : ReqId) (kind : String) (moment : Moment) (watch : Bool) (start : LiveStage.Step eff S E α)
    (onCommit : α × Option Version × List Span → BaseIO Unit)
    (onAbort : E → BaseIO Unit)
    (onFinalFailure : Outcome Empty Empty → BaseIO Unit) : BaseIO Unit := do
  let iso := isolationOf eff
  let trackChanges := !watch && iso == .serializable && !liveTables.isEmpty
  core.start reqId (if trackChanges then .announces kind else .counted kind)
    (eraseStep iso moment liveTables trackChanges watch onCommit onAbort start) onFinalFailure

/-- Run `s` on one connection checked out for it, attempted again as `CallFlow` decides. -/
def script {E α : Type} (core : Core) (reqId : ReqId) (kind : Option String)
    (s : Script (Attempt E α)) (onDone : Outcome E α → BaseIO Unit) : BaseIO Unit :=
  core.start reqId (match kind with | some k => .counted k | none => .uncounted) (Step.ofScript onDone false s) fun outcome => onDone (unanswered outcome)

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
  let now ← core.place.now_ms
  for (sock, flags) in ← core.moreReadable.modifyGet fun a => (a, #[]) do core.ready sock flags
  for sock in Core.collectStaleCancels now (← core.cancels.get) do
    core.cancels.modify (·.erase sock)
    core.place.close sock
  unless (← core.retries.get).isEmpty do
    let due ← core.retries.modifyGet fun retries => retries.partition (·.1 ≤ now)
    for (_, todo) in due do core.push todo
  for client in collectLateClients now (← core.clients.get) do
    core.push (.pool (.expire client))
  let cfg := core.pool.cfg
  for id in collectSlowLines cfg now (← core.lines.get) do
    if let some line ← core.takeLine id then
      if line.wire.opened && !(line.use matches .idle) then discard <| core.fireCancel line
      let (w', sigs) ← Wire.tell core.place.watch (core.closeSocket) core.place.now_ms
        cfg core.trusted core.hosts line.wire .deadline core.net core.randomBytesFn
      core.keep id (← core.runSignals id { line with wire := w' } sigs)
  core.drain

private def wakeAt (core : Core) : BaseIO (Option Nat) := do
  let now ← core.place.now_ms
  if !(← core.moreReadable.get).isEmpty then return some now
  let due := [nextRetryAt (← core.retries.get),
    nextDeadline core.pool.cfg (← core.clients.get) (← core.lines.get),
    nextCancelDeadline (← core.cancels.get)]
  return due.foldl (fun earliest at_ =>
    match earliest, at_ with
    | some e, some a => some (min e a)
    | none, a | a, none => a) none

def cancel (core : Core) (reqId : ReqId) : BaseIO Unit := do
  core.retries.modify (filterRetriesForCancel reqId)
  core.todo.modify (filterTodoForCancel reqId)
  let clients ← core.clients.get
  let waiting := clientsMatchingReq reqId clients
  let active := activeLinesMatchingReq reqId (← core.lines.get)
  -- Its attempt, refused a connection or answered on its line, ends as any does, and is not
  -- tried again.
  for job in cancelledJobs waiting clients active do
    job.rstate.modify ({ · with cancelled := true })
  for client in waiting do core.push (.pool (.expire client))
  let sent ← active.filterM fun (_, line) => core.fireCancel line
  core.lines.modify (retire (sent.map (·.1)))
  unless waiting.isEmpty do core.drain

def stop (core : Core) : BaseIO Unit := do
  let lines := (← core.lines.get).toList
  let (finishes, clearedPrune) := collectStopFinishes lines (← core.clients.get).toList
    (← core.retries.get) (← core.todo.get)
  if clearedPrune then core.pool.pruner.modify (·.finished)
  for (job, res) in finishes do
    core.count job.call (·.ended res)
    job.onFinalFailure res
  core.clients.set {}
  core.push (.pool .close)
  let opening ← core.opening.modifyGet fun xs => (xs, [])
  for _ in opening do core.push (.pool .failed)
  core.drain
  for (id, _) in (← core.lines.get).toList do core.drop id
  for (sock, _) in (← core.cancels.get).toList do core.place.close sock
  core.cancels.set {}; core.moreReadable.set #[]
  core.todo.set #[]; core.retries.set #[]
  core.hosts.release

def openOnPlace (pool : Pool) (policy : Lanes.Pool.Config) (source : Option Source)
    (counts : Option Counts) (flowCfg : CallFlow.Config) (checkout_ms : Nat)
    (announced_max : Nat) (place : LoopPlace)
    (net : Loop.Ops := .real)
    (randomBytesFn : Nat → BaseIO (Except String ByteArray) := Wire.defaultRandomBytes)
    (jitterFn : BaseIO Nat := Core.defaultJitter) : IO Core := do
  let cfg := pool.cfg
  let trusted ← if cfg.sslmode == .disable then pure none else some <$> Tls.Trusted.load cfg.trust
  let hosts ← HostBook.acquire pool.resolvers cfg
  return {
    pool, source, flowCfg, checkout_ms, announced_max, place, hosts, trusted, policy
    counts := ← counts.mapM (·.part)
    poolState := ← IO.mkRef {}, lines := ← IO.mkRef {}, sockets := ← IO.mkRef {}
    cancels := ← IO.mkRef {}, opening := ← IO.mkRef []
    clients := ← IO.mkRef {}, fresh := ← IO.mkRef 0, retries := ← IO.mkRef #[]
    supply := ← IO.mkRef {}, todo := ← IO.mkRef #[], moreReadable := ← IO.mkRef #[]
    lastFailure := ← IO.mkRef none
    net, randomBytesFn, jitterFn }

/-- The hooks a `Runtime.Runner` calls of a core on its thread. -/
def hooks (core : Core) : Runtime.Runner.Hooks where
  ready := fun socket flags => do core.ready socket flags; core.drain
  tick := core.tick
  wakeAt := core.wakeAt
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
  ready := core.hooks.ready
  tick := core.tick
  wakeAt := core.wakeAt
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
