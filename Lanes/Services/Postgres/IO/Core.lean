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

/-! ## Legacy `Driver` (for `Db.Program` / `Handler` / `Txn`) -/

structure Driver (Q A : Type) where
  pool : Pool
  handler : Handler Q A
  source : Option Source := none
  fits : handler.ids ≤ Source.block source := by decide
  queries : Queries handler := fun _ => none
  kind : Q → String := fun _ => "all"
  liveTables : List String := []
  live : Q → Bool := fun _ => false
  ordered : Q → Bool := fun _ => false
  counts : Option Counts := none
  attempts_max : Nat := 5
  checkout_ms : Nat := 10000
  backoff_ms : Nat := 10
  backoffMax_ms : Nat := 200
  announced_max : Nat := Live.announced_max
  announcedWrites : Option (IO.Ref Nat) := none

def Driver.callFlowConfig {Q A : Type} (st : Driver Q A) : CallFlow.Config :=
  { attempts_max := st.attempts_max, backoff_ms := st.backoff_ms, backoffMax_ms := st.backoffMax_ms }

partial def attempt {α : Type} (s : Session) : Stage.Next α → Async (Attempt α)
  | .done a => pure a
  | .send request stage => do
    match ← observing (s.exec request) with
    | .ok reply => attempt s (stage.next reply)
    | .error _ => return attemptError stage

def Driver.attemptFrom {Q A B : Type} (st : Driver Q A) (start : Stage.Next B) : Async (Attempt B) := do
  match start with
  | .done a => return a
  | .send request stage =>
    let ran ← IO.mkRef (none : Option (Attempt B))
    match ← observing (st.pool.withSession st.checkout_ms fun s => do
        let a ← attempt s (.send request stage)
        ran.set (some a)
        return a) with
    | .ok (.ok a) => return a
    | .ok (.error _) => return .dropped
    | .error _ => return (← ran.get).getD .dropped

def Driver.buildContext {Q A : Type} (st : Driver Q A) (q : Q) (now_ms : Nat) (seed : UInt64)
    (first : Nat) : Handler.Ctx st.handler.ids :=
  buildHandlerContext st.handler.ids (st.ordered q) now_ms seed first

def Driver.context {Q A : Type} (st : Driver Q A) (q : Q) : Async (Option (Handler.Ctx st.handler.ids)) := do
  let some first ← Source.draw st.source st.handler.ids st.pool st.checkout_ms (st.ordered q) | return none
  let seed ← Random.randomUInt64
  return some (st.buildContext q (← Clock.wallMs) seed first)

def Driver.count {Q A : Type} (st : Driver Q A) (q : Q) (f : Tally → Tally) : BaseIO Unit := do
  if let some c := st.counts then c.count (st.kind q) f

def Driver.begin {Q A B : Type} (st : Driver Q A) (q : Q) (t : Txn B) : Stage.Next B :=
  match st.queries q with
  | some _ => Stage.begin (Sql.isolation true) t
  | none => Stage.begin (Sql.isolation false) t (Live.announcement st.liveTables)

def Driver.liveBegin {B : Type} (t : String → Txn B) : Stage.Next B :=
  Stage.beginWith (Sql.isolation true) Live.snapshot t

def Driver.attemptsFrom {Q A B : Type} (st : Driver Q A) (q : Q) (start : Unit → Stage.Next B) :
    Async (Result B) := do
  let cfg := st.callFlowConfig
  let mut rstate : CallFlow.RetryState := { started_ms := ← IO.monoMsNow }
  for _ in [0:st.attempts_max] do
    let a ← st.attemptFrom (start ())
    st.count q (·.attempted a)
    let jitter := match ← (Random.randomNat 4).toBaseIO with
      | .ok j => j
      | .error _ => 0
    match CallFlow.decide cfg rstate (← IO.monoMsNow) jitter a with
    | .done r => return r
    | .retry wait next =>
      rstate := next
      Std.Async.sleep (.ofNat wait)
  return .failed .unavailable

def Driver.call {Q A : Type} (st : Driver Q A) (q : Q) : Async (Result A) := do
  st.count q (·.called)
  let ctx ← match ← observing (st.context q) with
    | .ok c => pure c
    | .error _ => pure none
  let result ← match ctx with
    | some c => st.attemptsFrom q fun () => st.begin q (st.handler.txnAt c q)
    | none => pure (.failed .unavailable)
  st.count q (·.ended result)
  if !st.liveTables.isEmpty && (st.queries q).isNone then
    if result matches .committed _ then
      if let some writes := st.announcedWrites then
        let n ← writes.modifyGet fun k => (k + 1, k + 1)
        if Live.shouldPrune n then
          discard <| observing (st.pool.withSession st.checkout_ms fun s =>
            s.exec (.statement (Live.pruneExcess st.announced_max)))
  return result

def Driver.watchTxn {Q A : Type} (st : Driver Q A) (q : Q) :
    Except String (String → Txn (A × Version × List Span)) :=
  watchTxnOf st.queries st.live q

def Driver.watch {Q A : Type} (st : Driver Q A) (q : Q) : Async (Result (A × Version × List Span)) := do
  st.count q (·.called)
  let result ← match st.watchTxn q with
    | .error why => pure (.failed (.aborted why))
    | .ok t => st.attemptsFrom q fun () => Driver.liveBegin t
  let result := liveChecked st.liveTables result
  st.count q (·.ended result)
  return result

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

private partial def runDbStage {eff : Effect} {S E α : Type} (pool : Pool) (source : Option Source)
    (iso : Isolation) (moment : Moment) (rstate : IO.Ref CallFlow.RetryState)
    (s : Session) : DbStage.Step eff S E α → Async (DbRunStep E α)
  | .done a => pure (.done a)
  | .needId slot k inTx => do
    match ← takeHeldOrMemo pool source rstate slot with
    | .ok id =>
      runDbStage pool source iso moment rstate s
        (DbStage.advance iso moment inTx (slot + 1) (k id))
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
      runDbStage pool source iso moment rstate s (stage.next iso moment reply)
    | .error _ => return .done (dbStageError stage)

private partial def runDbAttempt {eff : Effect} {S E α : Type} (pool : Pool) (source : Option Source)
    (checkout_ms : Nat) (iso : Isolation) (moment : Moment) (rstate : IO.Ref CallFlow.RetryState) :
    DbStage.Step eff S E α → Async (DbRunStep E α)
  | .done a => return .done a
  | .needId slot k false => do
    match ← takeHeldOrMemo pool source rstate slot with
    | .ok id =>
      runDbAttempt pool source checkout_ms iso moment rstate
        (DbStage.advance iso moment false (slot + 1) (k id))
    | .error (some src) => return .needRefill src
    | .error none => return .done (.aborted "freshId requires a configured Postgres.Typed.Source")
  | step@(.needId _ _ true) | step@(.send _ _) => do
    let ran ← IO.mkRef (none : Option (DbRunStep E α))
    match ← observing (pool.withSession checkout_ms fun s => do
        let res ← runDbStage pool source iso moment rstate s step
        ran.set (some res)
        return res) with
    | .ok (.ok a) => return a
    | .ok (.error _) => return .done .dropped
    | .error _ => return (← ran.get).getD (.done .dropped)

/-- Execute a v0.1 `DbM eff S E α` over `pool` with 1-RTT extended-query `both` pipelining,
lazy retry-memoized `freshId` (refilling outside open transactions so `Pool.Config.max = 1` never
self-deadlocks), `CallFlow` serialization retry/backoff/deadline, and optional `Counts`. -/
def runDbM {eff : Effect} {S E α : Type} (pool : Pool) (source : Option Source := none)
    (counts : Option Counts := none) (kind : String := "dbm")
    (flowCfg : CallFlow.Config := {}) (checkout_ms : Nat := 10000)
    (t : DbM eff S E α) : Async (Outcome E α) := do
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
  let mut result : Outcome E α := .failed (Outcome.failureMessage .unavailable)
  while n < flowCfg.attempts_max do
    match ← runDbAttempt pool source checkout_ms iso moment rstateRef (DbStage.begin iso moment t) with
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
def typedStoreE {Db E : Type} {Cmd : Type → Type} (pool : Pool) (handler : CmdHandlerE Db E Cmd)
    (source : Source) (counts : Option Counts := none)
    (flowCfg : CallFlow.Config := {}) (checkout_ms : Nat := 10000) : TypedStoreE Db E Cmd where
  lifetime := .durable
  query q := runDbM pool (some source) counts "query" flowCfg checkout_ms q
  exec cmd := runDbM pool (some source) counts "exec" flowCfg checkout_ms (handler.run cmd)

/-- Construct a v0.1 `Db.TypedStore Db Cmd` backed by the unified `Loop` PostgreSQL `Pool`. -/
def typedStore {Db : Type} {Cmd : Type → Type} (pool : Pool) (handler : CmdHandler Db Cmd)
    (source : Source) (counts : Option Counts := none)
    (flowCfg : CallFlow.Config := {}) (checkout_ms : Nat := 10000) : TypedStore Db Cmd :=
  typedStoreE pool handler source counts flowCfg checkout_ms

/-! ## Direct HTTP core-loop driver (`Core`, `Driver.backend`) -/

abbrev Core.Line (Q A : Type) := Core.LineOf Q A Tls.Session

open Core in
/-- Per-core PostgreSQL state attached directly to an HTTP core's `Loop`, sharing the process-wide
`Budget` (`Pool.Config.max`), `HostBook` (multi-host HA + shared resolvers), and `Wire` engine. -/
structure Core (Q A : Type) where
  store : Driver Q A
  seat : Cores.Seat A
  hosts : HostBook
  trusted : Option Tls.Trusted
  policy : Lanes.Pool.Config
  counts : Option Counts
  pool : IO.Ref Lanes.Pool.State
  lines : IO.Ref (Std.HashMap Nat (Line Q A))
  sockets : IO.Ref (Std.HashMap UInt32 Nat)
  cancels : IO.Ref (Std.HashMap UInt32 Wire.Cancel)
  opening : IO.Ref (List Nat)
  deferredOpens : IO.Ref Nat
  clients : IO.Ref (Std.HashMap Nat (Want Q A × Nat))
  fresh : IO.Ref Nat
  retries : IO.Ref (Array (Nat × Todo Q A))
  supply : IO.Ref Ids.Supply
  todo : IO.Ref (Array (Todo Q A))
  moreReadable : IO.Ref (Array (UInt32 × UInt64))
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

def takeLine (core : Core Q A) (id : Nat) : BaseIO (Option (Line Q A)) :=
  core.lines.modifyGet fun lines => (lines[id]?, lines.erase id)

def putLine (core : Core Q A) (id : Nat) (line : Line Q A) : BaseIO Unit :=
  core.lines.modify (·.insert id line)

private def closeSocket (core : Core Q A) (sock : UInt32) : BaseIO Unit := do
  core.sockets.modify (·.erase sock)
  core.seat.close sock

private def releaseLineBudget (core : Core Q A) (line : Line Q A) : BaseIO (Line Q A) := do
  if line.wire.budgetHeld then
    core.store.pool.budget.release
    return { line with wire := { line.wire with budgetHeld := false } }
  return line

private def fireCancel (core : Core Q A) (line : Line Q A) : BaseIO Unit := do
  if let some bytes := line.wire.conn.cancelBytes then
    if let some c ← Wire.startCancel core.seat.watch line.wire.peerAddr line.wire.peerPort bytes (← core.seat.now_ms) then
      core.cancels.modify (·.insert c.socket c)

private def checkinAndMaybeShed (core : Core Q A) (id : Nat) (reusable : Bool) : BaseIO Unit := do
  let ok ← if reusable then do
      if ← core.store.pool.budget.takeShed then pure false else pure true
    else pure false
  core.push (.pool (.checkin id ok))

private partial def handleSignals (core : Core Q A) (id : Nat) (line : Line Q A)
    (sigs : Array Wire.Signal) : BaseIO (Line Q A) := do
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
      | .ids call rstate awaited =>
        if replied == awaited then
          line := { line with use := .idle }
          core.checkinAndMaybeShed id line.wire.conn.reusable
          let nextTodo ← core.supply.modifyGet fun sup =>
            let (sup', td) := stepIdsReply (core.store.source.map (·.sequence))
              (core.store.ordered call.request) core.store.handler.ids core.policy.max
              reply sup call rstate
            (td, sup')
          core.push nextTodo
      | .attempt job stage awaited =>
        if replied == awaited then
          match stage.next reply with
          | .send request stage =>
            let (w', num, moreSigs) ← Wire.submit core.seat.watch (core.closeSocket) core.seat.now_ms
              core.store.pool.cfg core.trusted core.hosts line.wire request
            line ← core.handleSignals id { wire := w', use := .attempt job stage num } moreSigs
          | .done attempt =>
            line := { line with use := .idle }
            core.checkinAndMaybeShed id line.wire.conn.reusable
            core.push (.ended job attempt)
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

def keep (core : Core Q A) (id : Nat) (line : Line Q A) : BaseIO Unit := do
  unless line.wire.closed && !line.wire.opened do core.putLine id line

def open_ (core : Core Q A) : BaseIO Unit := do
  if ← core.store.pool.budget.tryAcquire then
    let cfg := core.store.pool.cfg
    match ← Wire.dialPlan core.seat.watch (core.closeSocket) (← core.seat.now_ms) cfg core.hosts cfg.dialPlan true with
    | none =>
      core.store.pool.budget.release
      core.push (.pool .failed)
    | some (w, initActs) =>
      let id ← core.number
      core.sockets.modify (·.insert w.socket id)
      core.opening.modify (id :: ·)
      let (w', sigs) ← Wire.run core.seat.watch (core.closeSocket) core.seat.now_ms
        cfg core.trusted core.hosts w initActs
      core.keep id (← core.handleSignals id { wire := w' } sigs)
  else
    core.deferredOpens.modify (· + 1)

def drop (core : Core Q A) (id : Nat) : BaseIO Unit := do
  if let some line ← core.takeLine id then
    let (w', _) ← Wire.tell core.seat.watch (core.closeSocket) core.seat.now_ms
      core.store.pool.cfg core.trusted core.hosts { line.wire with opened := false } .stop
    let w' ← Wire.shutSocket (core.closeSocket) w'
    discard <| core.releaseLineBudget { line with wire := w' }

def submit (core : Core Q A) (id : Nat) (request : Request) (use : Nat → Use Q A) : BaseIO Bool := do
  let some line ← core.takeLine id | return false
  let (w', num, sigs) ← Wire.submit core.seat.watch (core.closeSocket) core.seat.now_ms
    core.store.pool.cfg core.trusted core.hosts line.wire request
  core.keep id (← core.handleSignals id { wire := w', use := use num } sigs)
  return true

def ready (core : Core Q A) (socket : UInt32) (flags : UInt64) : BaseIO Unit := do
  if let some c ← core.cancels.modifyGet fun m => (m[socket]?, m.erase socket) then
    if let some c' ← c.step core.seat.close flags then
      core.cancels.modify (·.insert socket c')
    return
  let some id := (← core.sockets.get)[socket]? | return
  let some line ← core.takeLine id | return
  let (w', sigs, hitCap) ← Wire.ready core.seat.watch (core.closeSocket) core.seat.now_ms
    core.store.pool.cfg core.trusted core.hosts line.wire flags
  if hitCap && !w'.closed then
    core.moreReadable.modify (·.push (w'.socket, flags))
  core.keep id (← core.handleSignals id { line with wire := w' } sigs)

def checkout (core : Core Q A) (want : Want Q A) : BaseIO Unit := do
  let client ← core.number
  core.clients.modify (·.insert client (want, (← core.seat.now_ms) + core.store.checkout_ms))
  core.push (.pool (.checkout client))

def refused (core : Core Q A) : Want Q A → BaseIO Unit
  | .ids call rstate => core.push (.undrawn call rstate)
  | .attempt job _ _ => core.push (.ended job .dropped)
  | .prune => core.pruning.set false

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
          | .ids call rstate, some q => core.submit conn (.statement q.next) (.ids call rstate)
          | .ids _ _, none => pure false
          | .attempt job request stage, some _
          | .attempt job request stage, none => core.submit conn request (.attempt job stage)
          | .prune, some _
          | .prune, none => core.submit conn (.statement (Live.pruneExcess core.store.announced_max)) .prune
        unless sent do
          core.push (.pool (.checkin conn false))
          core.refused want
      | none => core.checkinAndMaybeShed conn true
    | .refuse client _ =>
      if let some (want, _) ← core.clients.modifyGet fun m => (m[client]?, m.erase client) then
        core.refused want
    | .close conn => core.drop conn

def start (core : Core Q A) (call : Call Q) (first : Nat) : BaseIO Unit := do
  let some seed ← random 8
    | return ← core.push (.result call (.failed .unavailable) false)
  let ctx := core.store.buildContext call.request (← core.seat.wall_ms) seed.toUInt64 first
  let txn := (·, none) <$> core.store.handler.txnAt ctx call.request
  core.push (.attempt { call, begin := core.store.begin call.request txn, rstate := { started_ms := ← core.seat.now_ms } })

def attempt (core : Core Q A) (job : Job Q A) : BaseIO Unit := do
  match job.begin with
  | .done attempt => core.push (.ended job attempt)
  | .send request stage => core.checkout (.attempt job request stage)

def ended (core : Core Q A) (job : Job Q A) (attempt : Attempt (Answer A)) : BaseIO Unit := do
  core.count job.call.request (·.attempted attempt)
  let now ← core.seat.now_ms
  match CallFlow.decide core.store.callFlowConfig job.rstate now ((← random 4).getD 0) attempt with
  | .done result => core.push (.result job.call result job.live)
  | .retry wait next =>
    core.retries.modify (·.push (now + wait, .attempt { job with rstate := next }))

def draw (core : Core Q A) (call : Call Q) (rstate : CallFlow.RetryState) : BaseIO Unit := do
  let held ← if core.store.ordered call.request then pure none
    else core.supply.modifyGet (·.take core.policy.max core.store.handler.ids)
  match held with
  | some first => core.push (.start call first)
  | none => core.checkout (.ids call rstate)

def undrawn (core : Core Q A) (call : Call Q) (rstate : CallFlow.RetryState) : BaseIO Unit := do
  let now ← core.seat.now_ms
  match CallFlow.decide core.store.callFlowConfig rstate now ((← random 4).getD 0)
      (.dropped : Attempt (Answer A)) with
  | .done result => core.push (.result call result false)
  | .retry wait next =>
    core.retries.modify (·.push (now + wait, .draw call next))

private def deliverResult (core : Core Q A) (call : Call Q) (live : Bool)
    (res : Result (Answer A)) : BaseIO Unit := do
  if live then
    let r := liveChecked core.store.liveTables (watched res)
    core.count call.request (·.ended r)
    core.seat.watched { id := call.id, result := r }
  else
    core.count call.request (·.ended res)
    core.seat.reply { id := call.id, result := answered res }

def drain (core : Core Q A) : BaseIO Unit := do
  repeat
    let todo ← core.todo.modifyGet fun t => (t, #[])
    if todo.isEmpty then break
    for item in todo do
      match item with
      | .pool event => core.pooled event
      | .start call first => core.start call first
      | .draw call rstate => core.draw call rstate
      | .undrawn call rstate => core.undrawn call rstate
      | .attempt job => core.attempt job
      | .ended job attempt => core.ended job attempt
      | .result call result live =>
        core.deliverResult call live result
        if !live && !core.store.liveTables.isEmpty && (core.store.queries call.request).isNone then
          if result matches .committed _ then
            let n ← core.announcedWrites.modifyGet fun k => (k + 1, k + 1)
            if Live.shouldPrune n then
              if ← core.pruning.modifyGet fun busy => (!busy, true) then
                core.checkout .prune

def call (core : Core Q A) (call : Call Q) : BaseIO Unit := do
  core.count call.request (·.called)
  core.push (initialCallTodo core.store.source.isSome (core.store.ordered call.request)
    core.store.handler.ids (← core.seat.now_ms) call)
  core.drain

def watch (core : Core Q A) (call : Call Q) : BaseIO Unit := do
  core.count call.request (·.called)
  match core.store.watchTxn call.request with
  | .error why => core.push (.result call (.failed (.aborted why)) true)
  | .ok t =>
    let begin := Driver.liveBegin fun snapshot =>
      (fun (a, v, spans) => (a, some (v, spans))) <$> t snapshot
    core.push (.attempt { call, begin, live := true, rstate := { started_ms := ← core.seat.now_ms } })
  core.drain

def tick (core : Core Q A) : BaseIO Unit := do
  let now ← core.seat.now_ms
  for (sock, flags) in ← core.moreReadable.modifyGet fun a => (a, #[]) do core.ready sock flags
  for _ in [0:(← core.deferredOpens.modifyGet fun n => (n, 0))] do core.open_
  for connId in (← core.pool.get).idle do
    if ← core.store.pool.budget.takeShed then
      let removed ← core.pool.modifyGet fun s =>
        if s.idle.contains connId then (true, { s with idle := s.idle.erase connId })
        else (false, s)
      if removed then core.drop connId
  for sock in collectStaleCancels now (← core.cancels.get) do
    core.cancels.modify (·.erase sock)
    core.seat.close sock
  unless (← core.retries.get).isEmpty do
    let due ← core.retries.modifyGet fun retries => retries.partition (·.1 ≤ now)
    for (_, todo) in due do core.push todo
  for client in collectLateClients now (← core.clients.get) do
    core.push (.pool (.expire client))
  let cfg := core.store.pool.cfg
  for id in collectSlowLines cfg now (← core.lines.get) do
    if let some line ← core.takeLine id then
      if line.wire.opened && !(line.use matches .idle) then core.fireCancel line
      let (w', sigs) ← Wire.tell core.seat.watch (core.closeSocket) core.seat.now_ms
        cfg core.trusted core.hosts line.wire .broken
      core.keep id (← core.handleSignals id { line with wire := w' } sigs)
  core.drain

def stop (core : Core Q A) : BaseIO Unit := do
  let lines := (← core.lines.get).toList
  let (finishes, clearedPrune) := collectStopFinishes lines (← core.clients.get).toList
    (← core.retries.get) (← core.todo.get)
  if clearedPrune then core.pruning.set false
  for (call, live, res) in finishes do core.deliverResult call live res
  for (id, _) in lines do core.drop id
  for (sock, _) in (← core.cancels.get).toList do core.seat.close sock
  core.cancels.set {}; core.moreReadable.set #[]; core.deferredOpens.set 0
  core.todo.set #[]; core.retries.set #[]; core.clients.set {}
  core.opening.set []; core.pool.set {}

/-- Cancel an in-flight call (`reqId`) on Gate `504` timeout (#323). -/
def cancel (core : Core Q A) (reqId : ReqId) : BaseIO Unit := do
  core.retries.modify (filterRetriesForCancel reqId)
  let waiting := clientsMatchingReq reqId (← core.clients.get)
  for client in waiting do core.push (.pool (.expire client))
  for line in activeLinesMatchingReq reqId (← core.lines.get) do core.fireCancel line
  unless waiting.isEmpty do core.drain

end Core

def lookup (name : String) : BaseIO (Option ByteArray) := lookupHost name

def resolving (look : String → BaseIO (Option ByteArray)) (target : Target) (every_ms : Nat)
    (done : IO.Ref Bool) : BaseIO (IO.Ref (Option ByteArray)) := do
  match target with
  | .address bytes => IO.mkRef (some bytes)
  | .name name =>
    let address ← IO.mkRef (← look name)
    discard <| spawnLookups (look name) every_ms address done
    pure address

/-- Attach `Driver` directly to an HTTP core's `Loop` with full HA multi-host failover,
`targetSessionAttrs`, `CancelRequest`, 16-round read cap, and unified process-wide `Budget`. -/
def Driver.backend {Q A : Type} (st : Driver Q A) (_target : Target := .name st.pool.cfg.host) :
    Cores.Backend Q A :=
  fun seat => do
    let policy := Core.corePolicy st.pool.policy seat.cores
    let cfg := st.pool.cfg
    let trusted ← if cfg.sslmode == .disable then pure none else some <$> Tls.Trusted.load cfg.trust
    let hosts ← HostBook.acquire st.pool.resolvers cfg
    let core : Core Q A := {
      store := st, seat, hosts, trusted, policy
      counts := ← st.counts.mapM (·.part)
      pool := ← IO.mkRef {}, lines := ← IO.mkRef {}, sockets := ← IO.mkRef {}
      cancels := ← IO.mkRef {}, opening := ← IO.mkRef [], deferredOpens := ← IO.mkRef 0
      clients := ← IO.mkRef {}, fresh := ← IO.mkRef 0, retries := ← IO.mkRef #[]
      supply := ← IO.mkRef {}, todo := ← IO.mkRef #[], moreReadable := ← IO.mkRef #[]
      announcedWrites := ← IO.mkRef 0, pruning := ← IO.mkRef false }
    return {
      call := core.call
      watch := some core.watch
      cancel := core.cancel
      ready := fun socket flags => do core.ready socket flags; core.drain
      tick := core.tick
      wakeAt := do
        if !(← core.moreReadable.get).isEmpty || (← core.deferredOpens.get) > 0 then
          return some (← core.seat.now_ms)
        return Core.nextRetryAt (← core.retries.get)
      stop := do core.stop; hosts.release }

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
