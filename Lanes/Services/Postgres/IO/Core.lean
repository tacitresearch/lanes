/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Services.Postgres.CoreState
public import Lanes.Services.Postgres.IO.Engine
public import Lanes.Db.RawSql
public import Lanes.Web.IO.Store

/-!
Thin IO shell for the unified typed PostgreSQL store driver (`Source`, `Driver`, `Core`,
`Driver.backend`, `runDbM`, `runRawQuery`, `typedStore`, migrations, and schema verification). Pure
state types, classifiers, and cancel/stop/deadline planners live in
`Lanes/Services/Postgres/CoreState.lean`.
-/

public section

namespace Lanes.Postgres.Typed

open Std Std.Async Lanes.Db Lanes.Http

/-! ## Sequence ID source -/

structure Source where
  sequence : Sql.Sequence
  private held : IO.Ref Ids.Supply

def Source.new (sequence : Sql.Sequence := {}) : BaseIO Source :=
  return { sequence, held := ← IO.mkRef {} }

def Source.block : Option Source → Nat
  | none => 0
  | some src => src.sequence.block

/-- Draw the first of `n` fresh ids from `source`, reusing held blocks when `fresh = false`. -/
def Source.draw (source : Option Source) (n : Nat) (pool : Pool) (checkout_ms : Nat)
    (fresh : Bool := false) : Async (Option Nat) := do
  let some src := source | return if fresh then none else some 0
  if n = 0 && !fresh then return some 0
  if !fresh then
    if let some first ← src.held.modifyGet (·.take pool.policy.max n) then return some first
  match ← pool.withSession checkout_ms fun s => s.exec (.statement src.sequence.next) with
  | .ok reply =>
    let some first := (Sql.rowsOf reply).bind Sql.Sequence.fetched | return none
    let used := if fresh then max 1 n else n
    src.held.modify (·.refill pool.policy.max first src.sequence.block used)
    return some first
  | .error _ => return none

/-- Take one cached id from `src.held` without acquiring a pool session (non-blocking). -/
def Source.takeHeld (src : Source) (pool : Pool) : BaseIO (Option Nat) :=
  src.held.modifyGet (·.take pool.policy.max 1)

/-- Fetch one fresh sequence block from PostgreSQL into `src.held` outside any transaction. -/
def Source.refill (src : Source) (pool : Pool) (checkout_ms : Nat) : Async Bool := do
  match ← pool.withSession checkout_ms fun s => s.exec (.statement src.sequence.next) with
  | .ok reply =>
    match (Sql.rowsOf reply).bind Sql.Sequence.fetched with
    | some first =>
      src.held.modify (·.refill pool.policy.max first src.sequence.block 0)
      return true
    | none => return false
  | .error _ => return false

/-! ## v0.1 `DbM` execution (1-RTT `both` pipelining + lazy retry-memoized `freshId` + `CallFlow`) -/

private inductive DbRunStep (E α : Type) where
  | done (attempt : TypedAttempt E α)
  | needRefill (src : Source)

private def takeHeldOrMemo (pool : Pool) (source : Option Source)
    (rstate : IO.Ref CallFlow.RetryState) (slot : Nat) :
    BaseIO (Except (Option Source) Int64) := do
  if let some cached := CallFlow.takeId (← rstate.get) slot then
    return .ok cached
  match source with
  | none => return .error none
  | some src =>
    match ← src.takeHeld pool with
    | some n =>
      let id := Int64.ofNat n
      rstate.modify (CallFlow.recordId · id)
      return .ok id
    | none => return .error (some src)

private partial def runDbLiveStage {eff : Effect} {S E α : Type} [Tables S] (pool : Pool) (source : Option Source)
    (iso : Isolation) (moment : Moment) (liveTables : List String)
    (trackChanges trackSpans : Bool) (rstate : IO.Ref CallFlow.RetryState)
    (s : Session) : DbMLiveStage.Step eff S E α → Async (DbRunStep E (α × Option Version × List Span))
  | .done a => pure (.done a)
  | .needId slot k inTx changed seen spans version => do
    match ← takeHeldOrMemo pool source rstate slot with
    | .ok id =>
      runDbLiveStage pool source iso moment liveTables trackChanges trackSpans rstate s
        (DbMLiveStage.advance iso moment liveTables trackChanges inTx (slot + 1)
          changed seen spans version (k id))
    | .error (some src) =>
      -- Release the pool session before refilling `src.held` so `Pool.Config.max = 1` never deadlocks.
      if inTx then
        discard <| observing (s.exec .rollback)
      return .needRefill src
    | .error none =>
      if inTx then
        discard <| observing (s.exec .rollback)
      return .done (.aborted "freshId requires a configured Postgres.Typed.Source")
  | .send request stage => do
    match ← observing (s.exec request) with
    | .ok reply =>
      runDbLiveStage pool source iso moment liveTables trackChanges trackSpans rstate s
        (stage.next iso moment liveTables trackChanges trackSpans reply)
    | .error _ => return .done (DbMLiveStage.stageError stage)

private partial def runDbLiveAttempt {eff : Effect} {S E α : Type} [Tables S] (pool : Pool) (source : Option Source)
    (checkout_ms : Nat) (iso : Isolation) (moment : Moment) (liveTables : List String)
    (trackChanges trackSpans : Bool) (rstate : IO.Ref CallFlow.RetryState) :
    DbMLiveStage.Step eff S E α → Async (DbRunStep E (α × Option Version × List Span))
  | .done a => return .done a
  | .needId slot k false changed seen spans version => do
    match ← takeHeldOrMemo pool source rstate slot with
    | .ok id =>
      runDbLiveAttempt pool source checkout_ms iso moment liveTables trackChanges trackSpans rstate
        (DbMLiveStage.advance iso moment liveTables trackChanges false (slot + 1)
          changed seen spans version (k id))
    | .error (some src) => return .needRefill src
    | .error none => return .done (.aborted "freshId requires a configured Postgres.Typed.Source")
  | step@(.needId _ _ true _ _ _ _) | step@(.send _ _) => do
    let ran ← IO.mkRef (none : Option (DbRunStep E (α × Option Version × List Span)))
    match ← observing (pool.withSession checkout_ms fun s => do
        let res ← runDbLiveStage pool source iso moment liveTables trackChanges trackSpans rstate s step
        ran.set (some res)
        return res) with
    | .ok (.ok a) => return a
    | .ok (.error _) => return .done .dropped
    | .error _ => return (← ran.get).getD (.done .dropped)

private def runDbMLiveCore {eff : Effect} {S E α : Type} [Tables S] (pool : Pool) (source : Option Source)
    (counts : Option Counts) (kind : String) (flowCfg : CallFlow.Config) (checkout_ms : Nat)
    (liveTables : List String) (trackChanges trackSpans : Bool)
    (startStep : Moment → DbMLiveStage.Step eff S E α) :
    Async (Outcome E (α × Option Version × List Span)) := do
  if let some c := counts then c.count kind Tally.called
  let iso := isolationOf eff
  let seed ← match ← (Random.randomUInt64).toBaseIO with
    | .ok s => pure s
    | .error _ =>
      if let some c := counts then c.count kind (Tally.ended (.failed .unavailable : Result α))
      return .failed (Outcome.failureMessage .unavailable)
  let moment : Moment := { now_ms := ← Clock.wallMs, seed }
  let rstateRef ← IO.mkRef ({ started_ms := ← IO.monoMsNow } : CallFlow.RetryState)
  let maxRefills := 64
  let mut refills := 0
  let mut n := 0
  let mut result : Outcome E (α × Option Version × List Span) :=
    .failed (Outcome.failureMessage .unavailable)
  while n < flowCfg.attempts_max do
    match ← runDbLiveAttempt pool source checkout_ms iso moment liveTables trackChanges trackSpans
        rstateRef (startStep moment) with
    | .needRefill src =>
      if refills ≥ maxRefills then
        result := .failed (Outcome.failureMessage .unavailable)
        break
      refills := refills + 1
      unless ← src.refill pool checkout_ms do
        result := .failed (Outcome.failureMessage .unavailable)
        break
    | .done a =>
      if let some c := counts then c.count kind (Tally.attempted a.toAttempt)
      let jitter := match ← (Random.randomNat 4).toBaseIO with
        | .ok j => j
        | .error _ => 0
      match decideTyped flowCfg (← rstateRef.get) (← IO.monoMsNow) jitter a with
      | .error out =>
        result := out
        break
      | .ok (wait, next) =>
        rstateRef.set next
        Std.Async.sleep (.ofNat wait)
        n := n + 1
  if let some c := counts then c.count kind (Tally.ended result.toTallyResult)
  return result

/-- Execute a v0.1 `DbM eff S E α` over `pool` with 1-RTT extended-query `both` pipelining,
lazy retry-memoized `freshId` (refilling outside open transactions so `Pool.Config.max = 1` never
self-deadlocks), `CallFlow` serialization retry/backoff/deadline, live table announcements
(`lanes_announced` via `RETURNING`), and optional `Counts`. -/
def runDbM {eff : Effect} {S E α : Type} [Tables S] (pool : Pool) (source : Option Source := none)
    (counts : Option Counts := none) (kind : String := "dbm")
    (flowCfg : CallFlow.Config := {}) (checkout_ms : Nat := 10000)
    (t : DbM eff S E α) (liveTables : List String := [])
    (announcedWrites : Option (IO.Ref Nat) := none)
    (announced_max : Nat := Live.announced_max) : Async (Outcome E α) := do
  let iso := isolationOf eff
  let trackChanges := iso == .serializable && !liveTables.isEmpty
  let raw ← runDbMLiveCore pool source counts kind flowCfg checkout_ms liveTables trackChanges false
    fun moment => DbMLiveStage.begin iso moment liveTables t
  let result : Outcome E α := raw.map (·.1)
  if trackChanges then
    if result matches .ok _ then
      if let some writes := announcedWrites then
        let n ← writes.modifyGet fun k => (k + 1, k + 1)
        if Live.shouldPrune n then
          discard <| observing (pool.withSession checkout_ms fun s =>
            s.exec (.statement (Live.pruneExcess announced_max)))
  return result

/-- Watch a live `QueryME S E α` on PostgreSQL, returning `(answer, snapshotVersion, spans)` checked
against `liveTables`. -/
def watchDbM {S E α : Type} [Tables S] (pool : Pool) (counts : Option Counts := none)
    (kind : String := "watch") (flowCfg : CallFlow.Config := {}) (checkout_ms : Nat := 10000)
    (liveTables : List String) (q : QueryME S E α) :
    Async (Outcome E (α × Version × List Span)) := do
  let raw ← runDbMLiveCore pool none counts kind flowCfg checkout_ms liveTables false true
    fun _ => DbMLiveStage.beginWatch q
  return match raw with
    | .ok (a, some ver, spans) =>
      match liveChecked liveTables (.committed (a, ver, spans)) with
      | .committed res => .ok res
      | .failed why => .failed why.describe
      | .unknown => .unknown "watchDbM outcome unknown"
    | .ok (_, none, _) => .failed "a live query answered no version"
    | .aborted e => .aborted e
    | .failed why => .failed why
    | .unknown why => .unknown why

/-- Execute a standalone read-only `RawQuery` inside a `SERIALIZABLE READ ONLY` transaction on
PostgreSQL. Kept outside `DbM` so raw SQL can never be lifted into a writable `TxnM`. -/
def runRawQuery {S E α : Type} (pool : Pool) (counts : Option Counts := none)
    (kind : String := "rawQuery") (flowCfg : CallFlow.Config := {}) (checkout_ms : Nat := 10000)
    (q : RawQuery S E α) : Async (Outcome E α) := do
  if let some c := counts then c.count kind Tally.called
  let op := q.toSqlOp
  unless op.valid do
    let out : Outcome E α := .failed "invalid raw SQL query"
    if let some c := counts then c.count kind (Tally.ended out.toTallyResult)
    return out
  let stmt := Sql.sqlOpStatement op
  let rstateRef ← IO.mkRef ({ started_ms := ← IO.monoMsNow } : CallFlow.RetryState)
  let mut result : Outcome E α := .failed (Outcome.failureMessage .unavailable)
  for _ in [0:flowCfg.attempts_max] do
    let a : Attempt α ← match ← observing (pool.withSession checkout_ms fun s => do
        match ← observing (s.exec (.beginThen .serializableReadOnly stmt)) with
        | .error _ => return .dropped
        | .ok reply =>
          match Sql.replySqlOp (A := α) op reply with
          | .error ended =>
            match ended with
            | .dropped => return .dropped
            | .committed _ | .aborted _ | .conflict | .unknown | .error _ =>
              discard <| observing (s.exec .rollback)
              return ended
          | .ok res =>
            match res with
            | .rows rs =>
              match q.decode rs with
              | .ok a =>
                match ← observing (s.exec .commit) with
                | .ok creply => return Sql.committed a creply
                | .error _ => return .unknown
              | .error why =>
                discard <| observing (s.exec .rollback)
                return .aborted why
            | .row _ | .count _ | .bool _ | .agg _ | .unit =>
              discard <| observing (s.exec .rollback)
              return .aborted "expected rows from rawRead") with
      | .ok (.ok a) => pure a
      | .ok (.error _) => pure .dropped
      | .error _ => pure .dropped
    if let some c := counts then c.count kind (Tally.attempted a)
    let jitter := match ← (Random.randomNat 4).toBaseIO with
      | .ok j => j
      | .error _ => 0
    match CallFlow.decide flowCfg (← rstateRef.get) (← IO.monoMsNow) jitter a with
    | .done (.committed v) =>
      result := .ok v
      break
    | .done (.failed why) =>
      result := .failed (Outcome.failureMessage why)
      break
    | .done .unknown =>
      result := .unknown "commit outcome unknown"
      break
    | .retry wait next =>
      rstateRef.set next
      Std.Async.sleep (.ofNat wait)
  if let some c := counts then c.count kind (Tally.ended result.toTallyResult)
  return result

/-- Construct a v0.1 `Db.TypedStoreE Db E Cmd` backed by the unified `Loop` PostgreSQL `Pool`.
Requires a non-optional `Source` by type so `DbM.freshId` can never silently reset. -/
def typedStoreE {Db E : Type} [Tables Db] {Cmd : Type → Type} (pool : Pool) (handler : CmdHandlerE Db E Cmd)
    (source : Source) (counts : Option Counts := none)
    (flowCfg : CallFlow.Config := {}) (checkout_ms : Nat := 10000)
    (liveTables : List String := []) (announcedWrites : Option (IO.Ref Nat) := none)
    (announced_max : Nat := Live.announced_max) : TypedStoreE Db E Cmd where
  lifetime := .durable
  query q := runDbM pool (some source) counts "query" flowCfg checkout_ms q
  exec cmd := runDbM pool (some source) counts "exec" flowCfg checkout_ms (handler.run cmd)
    liveTables announcedWrites announced_max

/-- Construct a v0.1 `Db.TypedStore Db Cmd` backed by the unified `Loop` PostgreSQL `Pool`. -/
def typedStore {Db : Type} [Tables Db] {Cmd : Type → Type} (pool : Pool) (handler : CmdHandler Db Cmd)
    (source : Source) (counts : Option Counts := none)
    (flowCfg : CallFlow.Config := {}) (checkout_ms : Nat := 10000)
    (liveTables : List String := []) (announcedWrites : Option (IO.Ref Nat) := none)
    (announced_max : Nat := Live.announced_max) : TypedStore Db Cmd :=
  typedStoreE pool handler source counts flowCfg checkout_ms liveTables announcedWrites announced_max

def DbMDbMCore.random (bytes : USize) : BaseIO (Option Nat) := do
  match ← (Random.randomNat bytes).toBaseIO with
  | .ok n => pure (some n)
  | .error _ => pure none

/-! ## Real ON-LOOP `DbM` per-core driver (`DbMCore`, `dbmBackendTxnM`, `dbmBackend`) -/

abbrev DbMCore.Line := DbMCore.LineOf Tls.Session

/-- Per-core PostgreSQL `DbM` driver running `QueryM`, `watchQuery`, and `TxnM` directly on the
HTTP core's `Loop` with zero offload hops, sharing `pool.budget`, `HostBook`, `Wire`, 1-RTT
`both` pipelining, lazy `freshId`, `lanes_announced`, and Gate `504` `CancelRequest`. -/
structure DbMCore where
  pool : Pool
  source : Option Source
  liveTables : List String
  flowCfg : CallFlow.Config
  checkout_ms : Nat
  announced_max : Nat
  place : Cores.Place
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

namespace DbMCore

private partial def eraseStep {eff : Effect} {S E α : Type} [Tables S]
    (iso : Isolation) (m : Moment) (liveTables : List String)
    (trackChanges trackSpans : Bool)
    (onCommit : α × Option Version × List Span → BaseIO Unit)
    (onAbort : E → BaseIO Unit)
    (onInfraFail : String → BaseIO Unit) :
    DbMLiveStage.Step eff S E α → Step
  | .done (.committed v) => .done (.committed ()) (onCommit v)
  | .done (.abortedE e) => .done (.aborted "aborted") (onAbort e)
  | .done (.aborted why) => .done (.aborted why) (onInfraFail why)
  | .done .conflict => .done .conflict (pure ())
  | .done .dropped => .done .dropped (pure ())
  | .done (.error code) => .done (.error code) (pure ())
  | .done .unknown => .done .unknown (pure ())
  | .needId slot k inTx changed seen spans version =>
    .needId slot (fun id =>
      eraseStep iso m liveTables trackChanges trackSpans onCommit onAbort onInfraFail
        (DbMLiveStage.advance iso m liveTables trackChanges inTx (slot + 1)
          changed seen spans version (k id))) inTx
  | .send req stage =>
    .send req (fun reply =>
      eraseStep iso m liveTables trackChanges trackSpans onCommit onAbort onInfraFail
        (stage.next iso m liveTables trackChanges trackSpans reply)) stage.isCommit

def push (core : DbMCore) (item : Todo) : BaseIO Unit :=
  core.todo.modify (·.push item)

def number (core : DbMCore) : BaseIO Nat :=
  core.fresh.modifyGet fun n => (n, n + 1)

def count (core : DbMCore) (kind : String) (f : Tally → Tally) : BaseIO Unit := do
  if let some c := core.counts then c.count kind f

def takeLine (core : DbMCore) (id : Nat) : BaseIO (Option Line) :=
  core.lines.modifyGet fun lines => (lines[id]?, lines.erase id)

def putLine (core : DbMCore) (id : Nat) (line : Line) : BaseIO Unit :=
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
    | .notified .. => pure ()
    | .failed _ =>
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

def open_ (core : DbMCore) (retry : Bool := false) : BaseIO Unit := do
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

def drop (core : DbMCore) (id : Nat) : BaseIO Unit := do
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

def stepJob (core : DbMCore) (job : Job) (s : Step) : BaseIO Unit := do
  match s with
  | .done attempt deliver => core.push (.ended job attempt deliver)
  | .send req onReply isCommit => core.checkout (.attempt job req onReply isCommit)
  | .needId slot onId _ =>
    match ← core.tryDrawLocalId job slot with
    | .ok freshId => core.push (.step job (onId freshId))
    | .error (some _) => core.checkout (.ids job slot onId)
    | .error none =>
      core.push (.ended job (.error "freshId requires a configured Postgres.Typed.Source") (pure ()))

def ended (core : DbMCore) (job : Job) (attempt : Attempt Unit) (deliver : BaseIO Unit) : BaseIO Unit := do
  core.count job.kind (·.attempted attempt)
  let now ← core.place.now_ms
  let jitter := match ← (Random.randomNat 4).toBaseIO with
    | .ok j => j
    | .error _ => 0
  let rstate ← job.rstate.get
  match CallFlow.decide core.flowCfg rstate now jitter attempt with
  | .done (.committed ()) =>
    core.count job.kind (·.ended (.committed () : Result Unit))
    deliver
    if job.writesLive then
      let n ← core.announcedWrites.modifyGet fun k => (k + 1, k + 1)
      if Live.shouldPrune n then
        if ← core.pruning.modifyGet fun busy => (!busy, true) then
          core.checkout .prune
  | .done (.failed (.aborted why)) =>
    core.count job.kind (·.ended (.failed (.aborted why) : Result Unit))
    deliver
  | .done (.failed .conflict) =>
    let res : Result Unit := .failed .conflict
    core.count job.kind (·.ended res)
    job.onFinalFailure res
  | .done (.failed .unavailable) =>
    let res : Result Unit := .failed .unavailable
    core.count job.kind (·.ended res)
    job.onFinalFailure res
  | .done (.failed (.error code)) =>
    let res : Result Unit := .failed (.error code)
    core.count job.kind (·.ended res)
    job.onFinalFailure res
  | .done .unknown =>
    let res : Result Unit := .unknown
    core.count job.kind (·.ended res)
    job.onFinalFailure res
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

def enqueue {eff : Effect} {S E α : Type} [Tables S] (core : DbMCore) (reqId : ReqId) (kind : String)
    (moment : Moment) (watch : Bool) (start : DbMLiveStage.Step eff S E α)
    (onCommit : α × Option Version × List Span → BaseIO Unit)
    (onAbort : E → BaseIO Unit)
    (onInfraFail : String → BaseIO Unit)
    (onFinalFailure : Result Unit → BaseIO Unit) : BaseIO Unit := do
  core.count kind Tally.called
  let iso := isolationOf eff
  let trackChanges := !watch && iso == .serializable && !core.liveTables.isEmpty
  let rstate ← IO.mkRef ({ started_ms := ← core.place.now_ms } : CallFlow.RetryState)
  let startStep : BaseIO Step :=
    pure (eraseStep iso moment core.liveTables trackChanges watch onCommit onAbort onInfraFail start)
  core.push (.start { reqId, kind, writesLive := trackChanges, startStep, onFinalFailure, rstate })
  core.drain

def query {S E β : Type} [Tables S] (core : DbMCore) (reqId : ReqId) (moment : Moment) (q : QueryME S E β)
    (onDone : Outcome E β → BaseIO Unit) : BaseIO Unit :=
  core.enqueue reqId "query" moment false
    (DbMLiveStage.begin .serializableReadOnly moment core.liveTables q)
    (fun (a, _, _) => onDone (.ok a))
    (fun e => onDone (.aborted e))
    (fun why => onDone (.failed why))
    (fun res => onDone (match res with
      | .committed () => .failed "unexpected empty query outcome"
      | .failed why => .failed why.describe
      | .unknown => .unknown "database outcome unknown"))

def watchQuery {S E β : Type} [Tables S] (core : DbMCore) (reqId : ReqId) (moment : Moment) (q : QueryME S E β)
    (onDone : Outcome E (β × Version × List Span) → BaseIO Unit) : BaseIO Unit :=
  core.enqueue reqId "watch" moment true (DbMLiveStage.beginWatch q)
    (fun (a, ver?, spans) =>
      match ver? with
      | some v =>
        match liveChecked core.liveTables (.committed (a, v, spans)) with
        | .committed res => onDone (.ok res)
        | .failed why => onDone (.failed why.describe)
        | .unknown => onDone (.unknown "watchQuery outcome unknown")
      | none => onDone (.failed "a live query answered no version"))
    (fun e => onDone (.aborted e))
    (fun why => onDone (.failed why))
    (fun res => onDone (match res with
      | .committed () => .failed "unexpected empty watchQuery outcome"
      | .failed why => .failed why.describe
      | .unknown => .unknown "database outcome unknown"))

def txn {S E R : Type} [Tables S] (core : DbMCore) (reqId : ReqId) (kind : String) (moment : Moment)
    (t : TxnME S E R) (onDone : Outcome E R → BaseIO Unit) : BaseIO Unit :=
  core.enqueue reqId kind moment false
    (DbMLiveStage.begin .serializable moment core.liveTables t)
    (fun (a, _, _) => onDone (.ok a))
    (fun e => onDone (.aborted e))
    (fun why => onDone (.failed why))
    (fun res => onDone (match res with
      | .committed () => .failed "unexpected empty transaction outcome"
      | .failed why => .failed why.describe
      | .unknown => .unknown "database outcome unknown"))

def tick (core : DbMCore) : BaseIO Unit := do
  let now ← core.place.now_ms
  for (sock, flags) in ← core.moreReadable.modifyGet fun a => (a, #[]) do core.ready sock flags
  for _ in [0:(← core.deferredOpens.modifyGet fun n => (n, 0))] do core.open_ true
  for connId in (← core.poolState.get).idle do
    if ← core.pool.budget.takeShed then
      let removed ← core.poolState.modifyGet fun s =>
        if s.idle.contains connId then (true, { s with idle := s.idle.erase connId })
        else (false, s)
      if removed then core.drop connId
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
        cfg core.trusted core.hosts line.wire .broken
      core.keep id (← core.runSignals id { line with wire := w' } sigs)
  core.drain

def wakeAt (core : DbMCore) : BaseIO (Option Nat) := do
  if !(← core.moreReadable.get).isEmpty then
    return some (← core.place.now_ms)
  let retryAt := nextRetryAt (← core.retries.get)
  if (← core.deferredOpens.get) > 0 then
    let deferredAt := (← core.place.now_ms) + 10
    return some (match retryAt with | some r => min r deferredAt | none => deferredAt)
  return retryAt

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
  for (id, _) in lines do core.drop id
  for (sock, _) in (← core.cancels.get).toList do core.place.close sock
  core.cancels.set {}; core.moreReadable.set #[]; core.deferredOpens.set 0
  core.todo.set #[]; core.retries.set #[]; core.clients.set {}
  core.opening.set []; core.poolState.set {}
  core.hosts.release

def openOnPlace (pool : Pool) (source : Option Source) (counts : Option Counts)
    (liveTables : List String) (flowCfg : CallFlow.Config) (checkout_ms : Nat)
    (announced_max : Nat) (place : Cores.Place) : IO DbMCore := do
  let policy := DbMCore.corePolicy pool.policy place.cores
  let cfg := pool.cfg
  let trusted ← if cfg.sslmode == .disable then pure none else some <$> Tls.Trusted.load cfg.trust
  let hosts ← HostBook.acquire pool.resolvers cfg
  return {
    pool, source, liveTables, flowCfg, checkout_ms, announced_max, place, hosts, trusted, policy
    counts := ← counts.mapM (·.part)
    poolState := ← IO.mkRef {}, lines := ← IO.mkRef {}, sockets := ← IO.mkRef {}
    cancels := ← IO.mkRef {}, opening := ← IO.mkRef [], deferredOpens := ← IO.mkRef 0
    clients := ← IO.mkRef {}, fresh := ← IO.mkRef 0, retries := ← IO.mkRef #[]
    supply := ← IO.mkRef {}, todo := ← IO.mkRef #[], moreReadable := ← IO.mkRef #[]
    announcedWrites := ← IO.mkRef 0, pruning := ← IO.mkRef false }

end DbMCore

/-- Real on-loop `Cores.EffectBackend` for PostgreSQL running `QueryME S E`, `watchQuery`, and
`TxnME S E` directly on each HTTP core's event loop with zero offload threads. -/
def dbmBackendTxnME (S E : Type) [Tables S] (pool : Pool) (source : Option Source := none)
    (counts : Option Counts := none) (liveTables : List String := [])
    (flowCfg : CallFlow.Config := {}) (checkout_ms : Nat := 10000)
    (announced_max : Nat := Live.announced_max) :
    Cores.EffectBackend (QueryME S E) (TxnME S E) E where
  State := DbMCore
  openCore := DbMCore.openOnPlace pool source counts liveTables flowCfg checkout_ms announced_max
  driver := fun core => {
    query := fun id moment q onDone => core.query id moment q onDone
    watchQuery := some fun id moment q onDone => core.watchQuery id moment q onDone
    txn := fun id moment t onDone => core.txn id "txn" moment t onDone
    cancel := core.cancel
    ready := fun socket flags => do core.ready socket flags; core.drain
    tick := core.tick
    wakeAt := core.wakeAt
    stop := core.stop
  }

/-- Real on-loop `Cores.EffectBackend` for PostgreSQL running `QueryM S`, `watchQuery`, and `TxnM S`
directly on each HTTP core's event loop with zero offload threads. -/
def dbmBackendTxnM (S : Type) [Tables S] (pool : Pool) (source : Option Source := none)
    (counts : Option Counts := none) (liveTables : List String := [])
    (flowCfg : CallFlow.Config := {}) (checkout_ms : Nat := 10000)
    (announced_max : Nat := Live.announced_max) :
    Cores.EffectBackend (QueryM S) (TxnM S) String :=
  dbmBackendTxnME S String pool source counts liveTables flowCfg checkout_ms announced_max

/-- Real on-loop `Cores.EffectBackend` for PostgreSQL running `QueryME S E`, `watchQuery`, and a
`CmdHandlerE S E Cmd` directly on each HTTP core's event loop with zero offload threads. -/
def dbmBackendE {S E : Type} [Tables S] {Cmd : Type → Type} (pool : Pool) (handler : CmdHandlerE S E Cmd)
    (source : Option Source := none) (counts : Option Counts := none)
    (liveTables : List String := []) (flowCfg : CallFlow.Config := {}) (checkout_ms : Nat := 10000)
    (announced_max : Nat := Live.announced_max)
    (cmdKind : ∀ {R : Type}, Cmd R → String := fun _ => "cmd") :
    Cores.EffectBackend (QueryME S E) Cmd E where
  State := DbMCore
  openCore := DbMCore.openOnPlace pool source counts liveTables flowCfg checkout_ms announced_max
  driver := fun core => {
    query := fun id moment q onDone => core.query id moment q onDone
    watchQuery := some fun id moment q onDone => core.watchQuery id moment q onDone
    txn := fun id moment cmd onDone => core.txn id (cmdKind cmd) moment (handler.run cmd) onDone
    cancel := core.cancel
    ready := fun socket flags => do core.ready socket flags; core.drain
    tick := core.tick
    wakeAt := core.wakeAt
    stop := core.stop
  }

/-- Real on-loop `Cores.EffectBackend` for PostgreSQL running `QueryM S`, `watchQuery`, and a
`CmdHandler S Cmd` directly on each HTTP core's event loop with zero offload threads. -/
def dbmBackend {S : Type} [Tables S] {Cmd : Type → Type} (pool : Pool) (handler : CmdHandler S Cmd)
    (source : Option Source := none) (counts : Option Counts := none)
    (liveTables : List String := []) (flowCfg : CallFlow.Config := {}) (checkout_ms : Nat := 10000)
    (announced_max : Nat := Live.announced_max)
    (cmdKind : ∀ {R : Type}, Cmd R → String := fun _ => "cmd") :
    Cores.EffectBackend (QueryM S) Cmd String :=
  dbmBackendE pool handler source counts liveTables flowCfg checkout_ms announced_max cmdKind

/-! ## Schema creation, migrations, and catalog verification (over unified `Loop` `Session`) -/

def create (s : Session) (schema : Schema) (sequences : List Sql.Sequence := []) :
    Async (List String) := do
  let mut errors := []
  for stmt in createStatements schema sequences do
    let reply ← s.exec (.statement stmt)
    if (Sql.rowsOf reply).isNone then errors := errors ++ [s!"{stmt.sql}: {repr reply}"]
  return errors

def migrate (s : Session) (files : List String) : Async (List String) := do
  for file in files do
    for sql in MigrationText.statements file do
      let reply ← s.exec (.statement { sql })
      if (Sql.rowsOf reply).isNone then return [s!"{sql}: {repr reply}"]
  return []

def migrateOnce (s : Session) (files : List (String × String)) : Async (List String) := do
  let exec := fun (sql : String) (params : List (Option String)) => s.exec (.statement { sql, params })
  let locked ← exec s!"SELECT pg_advisory_lock({migrationsLock})" []
  if (Sql.rowsOf locked).isNone then
    return [s!"SELECT pg_advisory_lock({migrationsLock}): {repr locked}"]
  try
    let created ← exec Sql.migrationsCreate []
    if (Sql.rowsOf created).isNone then return [s!"{Sql.migrationsCreate}: {repr created}"]
    let recorded ← exec Sql.migrationsRecorded []
    let some r := Sql.rowsOf recorded | return [s!"the migrations run: {repr recorded}"]
    match Sql.plan r.columns r.rows files with
    | .refused why => return why
    | .run hashColumn fill pending =>
      for unit in Sql.Plan.units hashColumn fill pending do
        match unit with
        | .transactional steps =>
          let begun ← s.exec (.begin .readCommitted)
          if (Sql.rowsOf begun).isNone then return [s!"BEGIN: {repr begun}"]
          for (what, sql, params) in steps do
            let reply ← exec sql params
            if (Sql.rowsOf reply).isNone then
              discard <| s.exec .rollback
              return [s!"{what}: {repr reply}"]
          let ended ← s.exec .commit
          if ended != .committed then return [s!"COMMIT: {repr ended}"]
        | .nonTransactional _ stmts (recWhat, recSql, recParams) =>
          for (what, sql) in stmts do
            let reply ← exec sql []
            if (Sql.rowsOf reply).isNone then return [s!"{what}: {repr reply}"]
          let recReply ← exec recSql recParams
          if (Sql.rowsOf recReply).isNone then return [s!"{recWhat}: {repr recReply}"]
      return []
  finally
    discard <| exec s!"SELECT pg_advisory_unlock({migrationsLock})" []

def readMigrations (dir : System.FilePath) : IO (List (String × String)) := do
  let files := (← dir.readDir).toList.filter (·.fileName.endsWith ".sql")
  files.mapM fun e => return (e.fileName, ← IO.FS.readFile e.path)

private def checkCatalog (s : Session)
    (diff : List (List (Option String)) → List (List (Option String)) →
      Option (List (List (Option String))) → Option (List (List (Option String))) → List String) :
    Async (List String) := do
  let a ← s.exec (.statement Sql.columnsQuery)
  let b ← s.exec (.statement Sql.keysQuery)
  let c ← s.exec (.statement Sql.indexesQuery)
  let d ← s.exec (.statement Sql.foreignKeysQuery)
  let some columns := Sql.rowsOf a | return [s!"the catalog columns: {repr a}"]
  let some keys := Sql.rowsOf b | return [s!"the catalog keys: {repr b}"]
  let some indexes := Sql.rowsOf c | return [s!"the catalog indexes: {repr c}"]
  let some fks := Sql.rowsOf d | return [s!"the catalog foreign keys: {repr d}"]
  return diff columns.rows keys.rows (some indexes.rows) (some fks.rows)

def checkSchema (s : Session) (schema : Schema) (allowExtraColumns : Bool := false) :
    Async (List String) :=
  checkCatalog s (fun cols keys idxs fks =>
    Sql.catalogDiff schema cols keys idxs allowExtraColumns fks)

def checkTables (s : Session) (schema : Schema) (allowExtraColumns : Bool := false) :
    Async (List String) :=
  checkCatalog s (fun cols keys idxs fks =>
    Sql.tablesDiff schema cols keys idxs allowExtraColumns fks)

def checkSequences (s : Session) (sequences : List Sql.Sequence) : Async (List String) := do
  if sequences.isEmpty then return []
  let reply ← s.exec (.statement Sql.sequencesQuery)
  match Sql.rowsOf reply with
  | some r => return Sql.sequencesDiff sequences r.rows
  | none => return [s!"the catalog: {repr reply}"]

def checkDeclared (s : Session) (schema : Schema) (sequences : List Sql.Sequence)
    (allowExtraColumns : Bool := false) : Async (List String) := do
  return (← checkTables s schema allowExtraColumns) ++ (← checkSequences s sequences)

def prepare (cfg : Client.Config) (schema : Schema) (files : List (String × String))
    (sequences : List Sql.Sequence := []) (allowExtraColumns : Bool := false) : Async (List String) := do
  match ← connect cfg with
  | .error _ => return [s!"cannot connect to PostgreSQL at {cfg.host}:{cfg.port}"]
  | .ok s =>
    let errors ← migrateOnce s files
    let diff ← if errors.isEmpty then checkDeclared s schema sequences allowExtraColumns else pure []
    s.close
    return errors ++ diff

def reset (cfg : Client.Config) (schema : Schema) (names : List String)
    (sequences : List Sql.Sequence := []) : Async (List String) := do
  match ← connect cfg with
  | .error _ => return [s!"cannot connect to PostgreSQL at {cfg.host}:{cfg.port}"]
  | .ok s =>
    let mut errors := []
    for (sql, params) in resetStatements schema names sequences do
      let reply ← s.exec (.statement { sql, params })
      if (Sql.rowsOf reply).isNone then errors := errors ++ [s!"{sql}: {repr reply}"]
    s.close
    return errors

end Lanes.Postgres.Typed
