/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Services.Postgres.Script
public import Lanes.Services.Postgres.IO.Engine
public import Lanes.Db.RawSql
public import Lanes.Db.Backend
public import Lanes.Db.IO.Counts
public import Lanes.Runtime.IO.Clock

/-!
Thin IO shell for the typed PostgreSQL driver: `DbMCore` runs `DbM` attempts and `Script`s on a
`Loop`, on each HTTP core (`onCores`) and on the thread of a `DbMCore.Runner`. Pure state types,
classifiers, and cancel/stop/deadline planners live in `Lanes/Services/Postgres/CoreState.lean`.
-/

public section

namespace Lanes.Postgres.Typed

open Std Std.Async Lanes.Db Lanes.Runtime

/-! ## Sequence ID source -/

structure Source where
  sequence : Sql.Sequence
  private held : IO.Ref Ids.Supply

def Source.new (sequence : Sql.Sequence := {}) : BaseIO Source :=
  return { sequence, held := ← IO.mkRef {} }

def Source.block : Option Source → Nat
  | none => 0
  | some src => src.sequence.block

/-! ## Real ON-LOOP `DbM` per-core driver (`DbMCore`, `onCores`) -/

abbrev DbMCore.Line := DbMCore.LineOf Tls.Session

/-- Per-core PostgreSQL `DbM` driver running `QueryM`, `watchQuery`, and `TxnM` directly on the
HTTP core's `Loop` with zero offload hops, sharing `pool.budget`, `HostBook`, `Wire`, 1-RTT
`both` pipelining, lazy `freshId`, `lanes_announced`, and Gate `504` `CancelRequest`. -/
structure DbMCore where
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
  lines : IO.Ref (Std.HashMap Nat DbMCore.Line)
  sockets : IO.Ref (Std.HashMap UInt32 Nat)
  cancels : IO.Ref (Std.HashMap UInt32 Wire.Cancel)
  opening : IO.Ref (List Nat)
  deferredOpens : IO.Ref Nat
  clients : IO.Ref (Std.HashMap Nat (DbMCore.Want × Nat))
  fresh : IO.Ref Nat
  retries : IO.Ref (Array (Nat × DbMCore.Todo))
  supply : IO.Ref Ids.Supply
  todo : IO.Ref (Array DbMCore.Todo)
  moreReadable : IO.Ref (Array (UInt32 × UInt64))
  announcedWrites : IO.Ref Nat
  pruning : IO.Ref Bool
  /-- Why the last connection that failed to open closed. -/
  lastFailure : IO.Ref (Option Closing)

namespace DbMCore

private partial def eraseStep {eff : Effect} {S E α : Type} [Tables S]
    (iso : Isolation) (m : Moment) (liveTables : List String)
    (trackChanges trackSpans : Bool)
    (onCommit : α × Option Version × List Span → BaseIO Unit)
    (onAbort : E → BaseIO Unit) :
    DbMLiveStage.Step eff S E α → Step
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
        (DbMLiveStage.advance iso m liveTables trackChanges inTx (slot + 1)
          changed seen spans version (k id))) inTx
  | .send req stage =>
    .send req (fun reply =>
      eraseStep iso m liveTables trackChanges trackSpans onCommit onAbort
        (stage.next iso m liveTables trackChanges trackSpans reply)) stage.isCommit

def push (core : DbMCore) (item : Todo) : BaseIO Unit :=
  core.todo.modify (·.push item)

def number (core : DbMCore) : BaseIO Nat :=
  core.fresh.modifyGet fun n => (n, n + 1)

def count (core : DbMCore) (kind : Option String) (f : Tally → Tally) : BaseIO Unit := do
  if let (some c, some kind) := (core.counts, kind) then c.count kind f

def takeLine (core : DbMCore) (id : Nat) : BaseIO (Option Line) :=
  core.lines.modifyGet fun lines => (lines[id]?, lines.erase id)

private def putLine (core : DbMCore) (id : Nat) (line : Line) : BaseIO Unit :=
  core.lines.modify (·.insert id line)

private def closeSocket (core : DbMCore) (sock : UInt32) : BaseIO Unit := do
  core.sockets.modify (·.erase sock)
  core.place.close sock

private def releaseLineBudget (core : DbMCore) (line : Line) : BaseIO Line := do
  if line.wire.budgetHeld then
    core.pool.budget.release
    return { line with wire := { line.wire with budgetHeld := false } }
  return line

private def fireCancel (core : DbMCore) (line : Line) : BaseIO Unit := do
  if let some bytes := line.wire.conn.cancelBytes then
    if let some c ← Wire.startCancel core.place.watch line.wire.peerAddr line.wire.peerPort bytes (← core.place.now_ms) then
      core.cancels.modify (·.insert c.socket c)

private def checkinAndMaybeShed (core : DbMCore) (id : Nat) (reusable : Bool) : BaseIO Unit := do
  let ok ← if reusable then do
      if ← core.pool.budget.takeShed then pure false else pure true
    else pure false
  core.push (.pool (.checkin id ok))

/-- Try to obtain a lazy `freshId` without a wire round-trip (from `job.rstate` memo or
`core.supply`). Fails closed (`.error none`) when `core.source = none`. -/
private def tryDrawLocalId (core : DbMCore) (job : Job) (slot : Nat) :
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

mutual

private partial def advanceOnLine (core : DbMCore) (id : Nat) (line : Line) (job : Job) :
    Step → BaseIO Line
  | .send request onReply isCommit => do
    let (w', num, moreSigs) ← Wire.submit core.place.watch (core.closeSocket) core.place.now_ms
      core.pool.cfg core.trusted core.hosts line.wire request
    handleSignals core id { wire := w', use := .attempt job onReply isCommit num } moreSigs
  | .needId slot onId _ => do
    match ← core.tryDrawLocalId job slot with
    | .ok freshId => advanceOnLine core id line job (onId freshId)
    | .error (some src) =>
      let (w', num, moreSigs) ← Wire.submit core.place.watch (core.closeSocket) core.place.now_ms
        core.pool.cfg core.trusted core.hosts line.wire (.statement src.sequence.next)
      handleSignals core id { wire := w', use := .idsInTx job slot onId num } moreSigs
    | .error none =>
      let (w', num, moreSigs) ← Wire.submit core.place.watch (core.closeSocket) core.place.now_ms
        core.pool.cfg core.trusted core.hosts line.wire .rollback
      let failStep : Reply → Step := fun _ =>
        .done (.error "freshId requires a configured Postgres.Typed.Source") (pure ())
      handleSignals core id { wire := w', use := .attempt job failStep false num } moreSigs
  | .done attempt deliver => do
    core.checkinAndMaybeShed id line.wire.conn.reusable
    core.push (.ended job attempt deliver)
    return { line with use := .idle }

private partial def handleSignals (core : DbMCore) (id : Nat) (line : Line) (sigs : Array Wire.Signal) :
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
          core.checkinAndMaybeShed id line.wire.conn.reusable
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
          core.pruning.set false
          core.checkinAndMaybeShed id line.wire.conn.reusable
    | .failed why =>
      if let some w := why then core.lastFailure.set (some w)
      if line.use matches .prune _ then line := { line with use := .idle }; core.pruning.set false
      line ← core.releaseLineBudget line
      if ← core.opening.modifyGet fun l => (l.contains id, l.erase id) then
        core.push (.pool .failed)
    | .closed _ =>
      if line.use matches .prune _ then line := { line with use := .idle }; core.pruning.set false
      line ← core.releaseLineBudget line
      core.push (.pool (.checkin id false))
  return line

end

private def runSignals (core : DbMCore) (id : Nat) (line : Line) (sigs : Array Wire.Signal) :
    BaseIO Line :=
  handleSignals core id line sigs

def keep (core : DbMCore) (id : Nat) (line : Line) : BaseIO Unit := do
  unless line.wire.closed && !line.wire.opened do core.putLine id line

private def open_ (core : DbMCore) (retry : Bool := false) : BaseIO Unit := do
  if ← core.pool.budget.tryAcquire (requestShed := !retry) then
    let cfg := core.pool.cfg
    match ← Wire.dialPlan core.place.watch (core.closeSocket) (← core.place.now_ms) cfg core.hosts cfg.dialPlan true with
    | none =>
      core.pool.budget.release
      core.push (.pool .failed)
    | some (w, initActs) =>
      let id ← core.number
      core.sockets.modify (·.insert w.socket id)
      core.opening.modify (id :: ·)
      let (w', sigs) ← Wire.run core.place.watch (core.closeSocket) core.place.now_ms
        cfg core.trusted core.hosts w initActs
      core.keep id (← core.runSignals id { wire := w' } sigs)
  else
    core.deferredOpens.modify (· + 1)

private def drop (core : DbMCore) (id : Nat) : BaseIO Unit := do
  if let some line ← core.takeLine id then
    let (w', _) ← Wire.tell core.place.watch (core.closeSocket) core.place.now_ms
      core.pool.cfg core.trusted core.hosts { line.wire with opened := false } .stop
    let w' ← Wire.shutSocket (core.closeSocket) w'
    discard <| core.releaseLineBudget { line with wire := w' }

def submit (core : DbMCore) (id : Nat) (request : Request) (use : Nat → Use) : BaseIO Bool := do
  let some line ← core.takeLine id | return false
  let (w', num, sigs) ← Wire.submit core.place.watch (core.closeSocket) core.place.now_ms
    core.pool.cfg core.trusted core.hosts line.wire request
  core.keep id (← core.runSignals id { wire := w', use := use num } sigs)
  return true

def ready (core : DbMCore) (socket : UInt32) (flags : UInt64) : BaseIO Unit := do
  if let some c ← core.cancels.modifyGet fun m => (m[socket]?, m.erase socket) then
    if let some c' ← c.step core.place.close flags then
      core.cancels.modify (·.insert socket c')
    return
  let some id := (← core.sockets.get)[socket]? | return
  let some line ← core.takeLine id | return
  let (w', sigs, hitCap) ← Wire.ready core.place.watch (core.closeSocket) core.place.now_ms
    core.pool.cfg core.trusted core.hosts line.wire flags
  if hitCap && !w'.closed then
    core.moreReadable.modify (·.push (w'.socket, flags))
  core.keep id (← core.runSignals id { line with wire := w' } sigs)

def checkout (core : DbMCore) (want : Want) : BaseIO Unit := do
  let client ← core.number
  core.clients.modify (·.insert client (want, (← core.place.now_ms) + core.checkout_ms))
  core.push (.pool (.checkout client))

def refused (core : DbMCore) : Want → BaseIO Unit
  | .ids job .. | .attempt job .. => core.push (.ended job .dropped (pure ()))
  | .prune => core.pruning.set false

def pooled (core : DbMCore) (event : Lanes.Pool.Event) : BaseIO Unit := do
  let actions ← core.poolState.modifyGet fun state =>
    let (state, actions) := Lanes.Pool.step core.policy state event
    (actions, state)
  for action in actions do
    match action with
    | .connect => core.open_ false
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
      | none => core.checkinAndMaybeShed conn true
    | .refuse client _ =>
      if let some (want, _) ← core.clients.modifyGet fun m => (m[client]?, m.erase client) then
        core.refused want
    | .close conn => core.drop conn

private def stepJob (core : DbMCore) (job : Job) (s : Step) : BaseIO Unit := do
  match s with
  | .done attempt deliver => core.push (.ended job attempt deliver)
  | .send req onReply isCommit => core.checkout (.attempt job req onReply isCommit)
  | .needId slot onId _ =>
    match ← core.tryDrawLocalId job slot with
    | .ok freshId => core.push (.step job (onId freshId))
    | .error (some _) => core.checkout (.ids job slot onId)
    | .error none =>
      core.push (.ended job (.error "freshId requires a configured Postgres.Typed.Source") (pure ()))

def ended (core : DbMCore) (job : Job) (attempt : Attempt Unit Unit) (deliver : BaseIO Unit) :
    BaseIO Unit := do
  core.count job.kind (·.attempted attempt)
  let now ← core.place.now_ms
  let jitter := match ← (Random.randomNat 4).toBaseIO with
    | .ok j => j
    | .error _ => 0
  let rstate ← job.rstate.get
  match CallFlow.decide core.flowCfg rstate now jitter attempt with
  | .done outcome =>
    core.count job.kind (·.ended outcome)
    match outcome with
    | .ok () =>
      deliver
      if job.writesLive then
        let n ← core.announcedWrites.modifyGet fun k => (k + 1, k + 1)
        if Live.shouldPrune n then
          if ← core.pruning.modifyGet fun busy => (!busy, true) then
            core.checkout .prune
    | .aborted () => deliver
    | .failed why => job.onFinalFailure (.failed why)
    | .unknown why => job.onFinalFailure (.unknown why)
  | .retry wait next =>
    job.rstate.set next
    core.retries.modify (·.push (now + wait, .start job))

def drain (core : DbMCore) : BaseIO Unit := do
  repeat
    let todo ← core.todo.modifyGet fun t => (t, #[])
    if todo.isEmpty then break
    for item in todo do
      match item with
      | .pool event => core.pooled event
      | .start job => core.stepJob job (← job.startStep)
      | .step job next => core.stepJob job next
      | .ended job attempt deliver => core.ended job attempt deliver

private def start (core : DbMCore) (reqId : ReqId) (kind : Option String) (writesLive : Bool)
    (step : Step) (onFinalFailure : Outcome Empty Empty → BaseIO Unit) : BaseIO Unit := do
  core.count kind Tally.called
  let rstate ← IO.mkRef ({ started_ms := ← core.place.now_ms } : CallFlow.RetryState)
  core.push (.start { reqId, kind, writesLive, startStep := pure step, onFinalFailure, rstate })
  core.drain

def enqueue {eff : Effect} {S E α : Type} [Tables S] (core : DbMCore) (liveTables : List String)
    (reqId : ReqId) (kind : String) (moment : Moment) (watch : Bool) (start : DbMLiveStage.Step eff S E α)
    (onCommit : α × Option Version × List Span → BaseIO Unit)
    (onAbort : E → BaseIO Unit)
    (onFinalFailure : Outcome Empty Empty → BaseIO Unit) : BaseIO Unit := do
  let iso := isolationOf eff
  let trackChanges := !watch && iso == .serializable && !liveTables.isEmpty
  core.start reqId (some kind) trackChanges
    (eraseStep iso moment liveTables trackChanges watch onCommit onAbort start) onFinalFailure

/-- Run `s` on one connection checked out for it, attempted again as `CallFlow` decides. -/
def script {E α : Type} (core : DbMCore) (reqId : ReqId) (kind : Option String)
    (s : Script (Attempt E α)) (onDone : Outcome E α → BaseIO Unit) : BaseIO Unit :=
  core.start reqId kind false (Step.ofScript onDone s) fun outcome => onDone (unanswered outcome)

def query {S E β : Type} [Tables S] (core : DbMCore) (liveTables : List String) (reqId : ReqId)
    (moment : Moment) (q : QueryM S E β)
    (onDone : Outcome E β → BaseIO Unit) (kind : String := "query") : BaseIO Unit :=
  core.enqueue liveTables reqId kind moment false
    (DbMLiveStage.begin (isolationOf .read) moment liveTables q)
    (fun (a, _, _) => onDone (.ok a))
    (fun e => onDone (.aborted e))
    (fun outcome => onDone (unanswered outcome))

def watchQuery {S E β : Type} [Tables S] (core : DbMCore) (liveTables : List String) (reqId : ReqId)
    (moment : Moment) (q : QueryM S E β)
    (onDone : Outcome E (β × Version × List Span) → BaseIO Unit) (kind : String := "watch") : BaseIO Unit :=
  core.enqueue liveTables reqId kind moment true (DbMLiveStage.beginWatch q)
    (fun (a, ver?, spans) =>
      match ver? with
      | some v => onDone (liveChecked liveTables (.ok (a, v, spans)))
      | none => onDone (.failed (.refused "a live query answered no version")))
    (fun e => onDone (.aborted e))
    (fun outcome => onDone (unanswered outcome))

def txn {S E R : Type} [Tables S] (core : DbMCore) (liveTables : List String) (reqId : ReqId)
    (kind : String) (moment : Moment)
    (t : TxnM S E R) (onDone : Outcome E R → BaseIO Unit) : BaseIO Unit :=
  core.enqueue liveTables reqId kind moment false
    (DbMLiveStage.begin (isolationOf .write) moment liveTables t)
    (fun (a, _, _) => onDone (.ok a))
    (fun e => onDone (.aborted e))
    (fun outcome => onDone (unanswered outcome))

def tick (core : DbMCore) : BaseIO Unit := do
  let now ← core.place.now_ms
  for (sock, flags) in ← core.moreReadable.modifyGet fun a => (a, #[]) do core.ready sock flags
  for _ in [0:(← core.deferredOpens.modifyGet fun n => (n, 0))] do core.open_ true
  for connId in (← core.poolState.get).idle do
    if ← core.pool.budget.takeShed then core.pooled (.shed connId)
  for sock in DbMCore.collectStaleCancels now (← core.cancels.get) do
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
      if line.wire.opened && !(line.use matches .idle) then core.fireCancel line
      let (w', sigs) ← Wire.tell core.place.watch (core.closeSocket) core.place.now_ms
        cfg core.trusted core.hosts line.wire .deadline
      core.keep id (← core.runSignals id { line with wire := w' } sigs)
  core.drain

def wakeAt (core : DbMCore) : BaseIO (Option Nat) := do
  let now ← core.place.now_ms
  if !(← core.moreReadable.get).isEmpty then return some now
  let deferredAt := if (← core.deferredOpens.get) > 0 then some (now + 10) else none
  let due := [nextRetryAt (← core.retries.get), deferredAt,
    nextDeadline core.pool.cfg (← core.clients.get) (← core.lines.get)]
  return due.foldl (fun earliest at_ =>
    match earliest, at_ with
    | some e, some a => some (min e a)
    | none, a | a, none => a) none

def cancel (core : DbMCore) (reqId : ReqId) : BaseIO Unit := do
  core.retries.modify (filterRetriesForCancel reqId)
  core.todo.modify (filterTodoForCancel reqId)
  let waiting := clientsMatchingReq reqId (← core.clients.get)
  for client in waiting do core.push (.pool (.expire client))
  for line in activeLinesMatchingReq reqId (← core.lines.get) do core.fireCancel line
  unless waiting.isEmpty do core.drain

def stop (core : DbMCore) : BaseIO Unit := do
  let lines := (← core.lines.get).toList
  let (finishes, clearedPrune) := collectStopFinishes lines (← core.clients.get).toList
    (← core.retries.get) (← core.todo.get)
  if clearedPrune then core.pruning.set false
  for (job, res) in finishes do
    core.count job.kind (·.ended res)
    job.onFinalFailure res
  core.clients.set {}
  core.push (.pool .close)
  let deferred ← core.deferredOpens.modifyGet fun n => (n, 0)
  for _ in [0:deferred] do core.push (.pool .failed)
  let opening ← core.opening.modifyGet fun xs => (xs, [])
  for _ in opening do core.push (.pool .failed)
  core.drain
  for (id, _) in (← core.lines.get).toList do core.drop id
  for (sock, _) in (← core.cancels.get).toList do core.place.close sock
  core.cancels.set {}; core.moreReadable.set #[]
  core.todo.set #[]; core.retries.set #[]
  core.hosts.release

def openOnPlace (pool : Pool) (source : Option Source) (counts : Option Counts)
    (flowCfg : CallFlow.Config) (checkout_ms : Nat)
    (announced_max : Nat) (place : LoopPlace) : IO DbMCore := do
  let policy := DbMCore.corePolicy pool.policy place.cores
  let cfg := pool.cfg
  let trusted ← if cfg.sslmode == .disable then pure none else some <$> Tls.Trusted.load cfg.trust
  let hosts ← HostBook.acquire pool.resolvers cfg
  return {
    pool, source, flowCfg, checkout_ms, announced_max, place, hosts, trusted, policy
    counts := ← counts.mapM (·.part)
    poolState := ← IO.mkRef {}, lines := ← IO.mkRef {}, sockets := ← IO.mkRef {}
    cancels := ← IO.mkRef {}, opening := ← IO.mkRef [], deferredOpens := ← IO.mkRef 0
    clients := ← IO.mkRef {}, fresh := ← IO.mkRef 0, retries := ← IO.mkRef #[]
    supply := ← IO.mkRef {}, todo := ← IO.mkRef #[], moreReadable := ← IO.mkRef #[]
    announcedWrites := ← IO.mkRef 0, pruning := ← IO.mkRef false, lastFailure := ← IO.mkRef none }

/-- A `DbMCore` on a thread of its own, for callers outside the HTTP cores (`Database.store`'s
calls, scripts, workers), driving the same machine as each core. -/
structure Runner where
  private pending : IO.Ref (Array (DbMCore → BaseIO Unit))
  private stopped : IO.Ref Bool
  private waker : UInt32
  private nextId : IO.Ref Nat
  private task : Task (Except IO.Error Unit)
  private failure : IO.Ref (Option Closing)

def Runner.start (pool : Pool) (source : Option Source := none) (counts : Option Counts := none)
    (flowCfg : CallFlow.Config := {}) (checkout_ms : Nat := 10000)
    (announced_max : Nat := Live.announced_max) : IO Runner := do
  let loopFd ← Loop.new
  if loopFd == Loop.failed then throw (IO.userError "DbMCore.Runner: Loop.new failed")
  let pair ← Loop.pipe
  let pipeRead := pair.toUInt32
  let pipeWrite := (pair >>> 32).toUInt32
  if pipeRead == Loop.failed || pipeWrite == Loop.failed || !(← Loop.add loopFd pipeRead) then
    if pipeRead != Loop.failed then Loop.close pipeRead
    if pipeWrite != Loop.failed then Loop.close pipeWrite
    Loop.close loopFd
    throw (IO.userError "DbMCore.Runner: wake pipe setup failed")
  let place : LoopPlace := {
    index := 0, cores := 1
    watch := fun fd => Loop.add loopFd fd
    close := Loop.close
    now_ms := IO.monoMsNow
    wall_ms := do match ← Clock.wallMs.toBaseIO with | .ok t => pure t | .error _ => pure 0
    offloadCancellable := fun _ tell => do tell .refused; return pure () }
  let core ← match ← (openOnPlace pool source counts flowCfg checkout_ms announced_max place).toBaseIO with
    | .ok c => pure c
    | .error e =>
      Loop.close pipeRead; Loop.close pipeWrite; Loop.close loopFd
      throw e
  let pending ← IO.mkRef (#[] : Array (DbMCore → BaseIO Unit))
  let stopped ← IO.mkRef false
  let nextId ← IO.mkRef 1
  let run : IO Unit := do
    let mut events := ByteArray.empty
    repeat
      let acts ← pending.modifyGet fun a => (a, #[])
      for act in acts do act core
      core.drain
      if ← stopped.get then
        core.stop
        Loop.close pipeRead
        Loop.close pipeWrite
        Loop.close loopFd
        break
      core.tick
      let hasIdle := !(← core.poolState.get).idle.isEmpty
      let waitMs : UInt32 ← match ← core.wakeAt with
        | none => pure (if hasIdle then 20 else 5000)
        | some due =>
          let now ← IO.monoMsNow
          let cap := if hasIdle then 20 else 1000
          pure (CallFlow.clampUInt32 (if due ≤ now then 0 else min (due - now) cap))
      events ← Loop.wait loopFd events waitMs
      for i in [0:events.size / 8] do
        let ev := Loop.event events i.toUSize
        let sock := (ev >>> 8).toUInt32
        let flags := ev &&& 0xFF
        if sock == pipeRead then
          repeat
            if (← Loop.receive pipeRead) ≥ Loop.ended then break
        else
          core.ready sock flags
          core.drain
  let task ← IO.asTask run (prio := .dedicated)
  return { pending, stopped, waker := pipeWrite, nextId, task, failure := core.lastFailure }

def Runner.stop (r : Runner) : BaseIO Unit := do
  if ← r.stopped.modifyGet fun was => (was, true) then return
  discard <| Loop.give r.waker 0
  discard <| IO.wait r.task

/-- Why the last connection that failed to open closed, if one has. -/
def Runner.lastFailure (r : Runner) : BaseIO (Option Closing) := r.failure.get

/-- Hand `act` to the runner's thread and wait for its outcome. A call given no `moment` is
given one read now. -/
private def Runner.submit {E α : Type} (r : Runner) (moment? : Option Moment)
    (act : DbMCore → ReqId → Moment → (Outcome E α → BaseIO Unit) → BaseIO Unit) :
    Async (Outcome E α) := do
  have : Nonempty (Outcome E α) := ⟨.failed .unavailable⟩
  if ← r.stopped.get then return .failed .unavailable
  let moment ← match moment? with
    | some m => pure m
    | none =>
      let seed ← match ← (Random.randomUInt64).toBaseIO with
        | .ok s => pure s
        | .error _ => return .failed .unavailable
      pure ({ now_ms := ← Clock.wallMs, seed } : Moment)
  let id ← r.nextId.modifyGet fun n => (n, n + 1)
  let done ← IO.Promise.new
  r.pending.modify (·.push fun core => act core id moment fun out => done.resolve out)
  discard <| Loop.give r.waker 0
  return ← awaitPromise done (.failed .unavailable)

def Runner.query {S E α : Type} [Tables S] (r : Runner) (liveTables : List String) (kind : String)
    (q : QueryM S E α) (moment? : Option Moment := none) : Async (Outcome E α) :=
  r.submit moment? fun core id moment onDone => core.query liveTables id moment q onDone kind

def Runner.txn {S E α : Type} [Tables S] (r : Runner) (liveTables : List String) (kind : String)
    (t : TxnM S E α) (moment? : Option Moment := none) : Async (Outcome E α) :=
  r.submit moment? fun core id moment onDone => core.txn liveTables id kind moment t onDone

def Runner.watch {S E α : Type} [Tables S] (r : Runner) (liveTables : List String) (kind : String)
    (q : QueryM S E α) (moment? : Option Moment := none) : Async (Outcome E (α × Version × List Span)) :=
  r.submit moment? fun core id moment onDone => core.watchQuery liveTables id moment q onDone kind

/-- Run `s` on one connection; a call with a `kind` is counted under it. -/
def Runner.script {E α : Type} (r : Runner) (kind : Option String) (s : Script (Attempt E α)) :
    Async (Outcome E α) :=
  r.submit none fun core id _ onDone => core.script id kind s onDone

end DbMCore

/-- The store on each core's loop: `QueryM S E`, `watchQuery` and `TxnM S E` with the kind it
is counted under, with no offload thread. -/
def onCores (S E : Type) [Tables S] (pool : Pool) (source : Option Source := none)
    (counts : Option Counts := none) (liveTables : List String := [])
    (flowCfg : CallFlow.Config := {}) (checkout_ms : Nat := 10000)
    (announced_max : Nat := Live.announced_max) :
    Db.EffectBackend (QueryM S E) (fun R => String × TxnM S E R) E where
  State := DbMCore
  openCore := DbMCore.openOnPlace pool source counts flowCfg checkout_ms announced_max
  driver := fun core => {
    query := fun id moment q onDone => core.query liveTables id moment q onDone
    watchQuery := some fun id moment q onDone => core.watchQuery liveTables id moment q onDone
    txn := fun id moment (kind, t) onDone => core.txn liveTables id kind moment t onDone
    cancel := core.cancel
    ready := fun socket flags => do core.ready socket flags; core.drain
    tick := core.tick
    wakeAt := core.wakeAt
    stop := core.stop
  }

end Lanes.Postgres.Typed
