/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Std.Data.HashMap
public import Std.Data.HashSet
public import Lanes.Services.Postgres.CoreState
public import Lanes.Services.Postgres.Script
public import Lanes.Services.Postgres.EngineState

/-!
Pure state machine for the typed on-loop PostgreSQL driver (`Postgres.Core`):
`Core.turn : Core.Config → Core.State S D F → Core.Event S D F → Core.State S D F × Array (Core.Action S D F)`.

All pool orchestration, lazy `freshId` block drawing, `CallFlow` retry/cancel scheduling,
timeout/deadline collection, and shutdown cleanup live here as pure total functions parameterized
over the TLS session type `S`, delivery callback `D`, and final-failure callback `F`.
`Lanes/Services/Postgres/IO/Core.lean` is a thin IO shell that reads events, calls `Core.turn`,
and executes the returned `Core.Action` array.
-/

@[expose] public section

namespace Lanes.Postgres.Core

open Lanes.Db

abbrev ReqId := Nat

/-- Static configuration of a `Postgres.Core` state machine. -/
structure Config where
  client : Client.Config
  policy : Lanes.Pool.Config
  flow : CallFlow.Config
  checkout_ms : Nat
  announced_max : Nat
  sequence : Option Sql.Sequence := none

/-- One type-erased step of an on-loop `DbM` or `Script` attempt, polymorphic in the delivery
payload `D` (`BaseIO Unit` in IO, `Unit`/`Nat` in proofs and pure tests). -/
inductive StepOf (D : Type) where
  | send (request : Request) (onReply : Reply → StepOf D) (isCommit : Bool)
  | needId (slot : Nat) (onId : Int64 → StepOf D) (inTx : Bool)
  | done (attempt : Attempt Unit Unit) (deliver : Option D)

instance {D : Type} : Inhabited (StepOf D) := ⟨.done .dropped none⟩

/-- Whether a script's request may have taken effect once sent: a `COMMIT`, or a statement
outside a transaction (`inTx` false), which commits by itself. A script cut off with such a
request in flight is told `unknown`, never `failed`; one cut off inside its transaction, before
its `COMMIT`, has changed nothing. -/
def scriptMayCommit (inTx : Bool) : Request → Bool
  | .commit | .batch .commit _ | .batch (.beginCommit _) _ => true
  | .statement _ | .batch .continueTx _ => !inTx
  | .begin _ | .beginThen .. | .batch (.begin _) _ | .rollback => false

/-- Whether a script is inside a transaction once `request` is sent. -/
def scriptInTx (inTx : Bool) : Request → Bool
  | .begin _ | .beginThen .. | .batch (.begin _) _ => true
  | .commit | .rollback | .batch .commit _ | .batch (.beginCommit _) _ => false
  | .statement _ | .batch .continueTx _ => inTx

/-- A script as the type-erased steps of one attempt: its answer is delivered once `CallFlow`
says the call is done. -/
def StepOf.ofScript {D E α : Type} (deliver : Outcome E α → D) (inTx : Bool) :
    Script (Attempt E α) → StepOf D
  | .done (.committed a) => .done (.committed ()) (some (deliver (.ok a)))
  | .done (.aborted e) => .done (.aborted ()) (some (deliver (.aborted e)))
  | .done (.refused why) => .done (.refused why) none
  | .done .conflict => .done .conflict none
  | .done .dropped => .done .dropped none
  | .done (.error code) => .done (.error code) none
  | .done .unknown => .done .unknown none
  | .send req next =>
    .send req (fun reply => StepOf.ofScript deliver (scriptInTx inTx req) (next reply))
      (scriptMayCommit inTx req)

/-- What a call is, for its counts and the pruning of `lanes_announced`. -/
inductive CallKind where
  /-- A script counted nowhere. -/
  | uncounted
  /-- Counted under `kind`, announcing nothing. -/
  | counted (kind : String)
  /-- Counted under `kind`; once committed, its changes are in `lanes_announced`. -/
  | announces (kind : String)
  deriving DecidableEq, Repr

def CallKind.counted? : CallKind → Option String
  | .uncounted => none
  | .counted kind | .announces kind => some kind

/-- One logical `DbM` or `Script` call tracked by `Core.State`. Its `CallFlow.RetryState` lives
purely in `State.rstates[job.id]`. -/
structure JobOf (D F : Type) where
  id : Nat
  reqId : ReqId
  call : CallKind
  startStep : StepOf D
  onFail : F

inductive WantOf (D F : Type) where
  | ids (job : JobOf D F) (slot : Nat) (onId : Int64 → StepOf D)
  | attempt (job : JobOf D F) (request : Request) (onReply : Reply → StepOf D) (isCommit : Bool)
  | prune

inductive UseOf (D F : Type) where
  | idle
  | ids (job : JobOf D F) (slot : Nat) (onId : Int64 → StepOf D) (awaited : Nat)
  | idsInTx (job : JobOf D F) (slot : Nat) (onId : Int64 → StepOf D) (awaited : Nat)
  | attempt (job : JobOf D F) (onReply : Reply → StepOf D) (isCommit : Bool) (awaited : Nat)
  | prune (awaited : Nat)

structure LineOf (S D F : Type) where
  wire : Wire.LineOf S
  use : UseOf D F := .idle
  /-- A `CancelRequest` was sent for a request on it. The server may act on one late, on
  whatever the connection runs then, so the line is closed once its request is over, not
  pooled for another's. -/
  cancelled : Bool := false

/-- Whether a line whose request is over goes back to the pool: its connection is reusable, and
no `CancelRequest` sent for it may still be on its way. -/
def LineOf.poolable {S D F : Type} (line : LineOf S D F) : Bool :=
  line.wire.conn.reusable && !line.cancelled

theorem LineOf.poolable_cancelled {S D F : Type} (line : LineOf S D F) (h : line.cancelled = true) :
    line.poolable = false := by
  simp [LineOf.poolable, h]

/-- The call a line is running, if any. -/
def UseOf.job? {D F : Type} : UseOf D F → Option (JobOf D F)
  | .ids job .. | .idsInTx job .. | .attempt job .. => some job
  | .idle | .prune _ => none

/-- The call a waiter for a connection belongs to, if any. -/
def WantOf.job? {D F : Type} : WantOf D F → Option (JobOf D F)
  | .ids job .. | .attempt job .. => some job
  | .prune => none

/-- What becomes of an attempt that ended, of a call cancelled meanwhile: it is not tried again,
as nobody waits for it; it ends failed, having changed nothing, where it would have been. -/
def afterCancel (cancelled : Bool) : CallFlow.Decision Unit Unit → CallFlow.Decision Unit Unit
  | .retry wait next => if cancelled then .done (.failed .unavailable) else .retry wait next
  | .done outcome => .done outcome

theorem afterCancel_no_retry (d : CallFlow.Decision Unit Unit) :
    ∃ outcome, afterCancel true d = .done outcome := by
  cases d <;> simp [afterCancel]

theorem afterCancel_done (cancelled : Bool) (outcome : Outcome Unit Unit) :
    afterCancel cancelled (.done outcome) = .done outcome := rfl

theorem afterCancel_not (d : CallFlow.Decision Unit Unit) : afterCancel false d = d := by
  cases d <;> rfl

inductive TodoOf (D F : Type) where
  | pool (event : Lanes.Pool.Event)
  | start (job : JobOf D F)
  | step (job : JobOf D F) (next : StepOf D)
  | advanceLine (id : Nat) (job : JobOf D F) (next : StepOf D)
  | ended (job : JobOf D F) (attempt : Attempt Unit Unit) (deliver : Option D)

/-! ## Pure planners (cancel, deadline, stop) -/

def collectStaleCancels (now : Nat) (cancels : Std.HashMap UInt32 Wire.Cancel) : List UInt32 :=
  cancels.fold (init := []) fun acc sock c =>
    if c.timedOut now then sock :: acc else acc

def filterRetriesForCancel {D F : Type} (reqId : ReqId) (retries : Array (Nat × TodoOf D F)) :
    Array (Nat × TodoOf D F) :=
  retries.filter fun (_, item) =>
    match item with
    | .start job | .step job _ | .advanceLine _ job _ | .ended job _ _ => job.reqId != reqId
    | .pool _ => true

def filterTodoForCancel {D F : Type} (reqId : ReqId) (todo : Array (TodoOf D F)) :
    Array (TodoOf D F) :=
  todo.filter fun item =>
    match item with
    | .start job | .step job _ | .advanceLine _ job _ | .ended job _ _ => job.reqId != reqId
    | .pool _ => true

def clientsMatchingReq {D F : Type} (reqId : ReqId) (clients : Std.HashMap Nat (WantOf D F × Nat)) :
    List Nat :=
  clients.fold (init := []) fun acc client (want, _) =>
    let matchesReq := match want with
      | .ids job .. | .attempt job .. => job.reqId == reqId
      | .prune => false
    if matchesReq then client :: acc else acc

def activeLinesMatchingReq {S D F : Type} (reqId : ReqId)
    (lines : Std.HashMap Nat (LineOf S D F)) : List (Nat × LineOf S D F) :=
  lines.fold (init := []) fun acc id line =>
    let matchesReq := match line.use with
      | .ids job .. | .idsInTx job .. | .attempt job .. => job.reqId == reqId
      | .idle | .prune _ => false
    if line.wire.opened && matchesReq then (id, line) :: acc else acc

/-- The calls among those waiting for a connection (`waiting`, of `clients`) and running on a
line (`active`): the ones a cancel gives up. -/
def cancelledJobs {S D F : Type} (waiting : List Nat)
    (clients : Std.HashMap Nat (WantOf D F × Nat))
    (active : List (Nat × LineOf S D F)) : List (JobOf D F) :=
  waiting.filterMap (clients[·]? >>= (·.1.job?)) ++ active.filterMap (·.2.use.job?)

/-- The lines with those a `CancelRequest` was sent for (`ids`) marked: none of them is pooled
again (`LineOf.poolable_cancelled`). -/
def retire {S D F : Type} (ids : List Nat) (lines : Std.HashMap Nat (LineOf S D F)) :
    Std.HashMap Nat (LineOf S D F) :=
  ids.foldl (fun lines id => lines.modify id ({ · with cancelled := true })) lines

def collectLateClients {D F : Type} (now : Nat)
    (clients : Std.HashMap Nat (WantOf D F × Nat)) : List Nat :=
  clients.fold (init := []) fun late client (_, until_ms) =>
    if until_ms ≤ now then client :: late else late

def collectSlowLines {S D F : Type} (cfg : Client.Config) (now : Nat)
    (lines : Std.HashMap Nat (LineOf S D F)) : List Nat :=
  lines.fold (init := []) fun slow id line =>
    let allowed := Wire.allowedTimeoutMs cfg line.wire.opened
    let waits := !line.wire.opened || !(line.use matches .idle)
    if !line.wire.closed && waits && line.wire.since_ms + allowed ≤ now then id :: slow else slow

/-- The earliest time a waiting client or a line's request passes its deadline, at which
`collectLateClients` and `collectSlowLines` find it. -/
def nextDeadline {S D F : Type} (cfg : Client.Config)
    (clients : Std.HashMap Nat (WantOf D F × Nat))
    (lines : Std.HashMap Nat (LineOf S D F)) : Option Nat :=
  let early (at_ : Option Nat) (t : Nat) : Option Nat := some (min (at_.getD t) t)
  let byClient := clients.fold (init := none) fun at_ _ (_, until_ms) => early at_ until_ms
  lines.fold (init := byClient) fun at_ _ line =>
    let waits := !line.wire.opened || !(line.use matches .idle)
    if !line.wire.closed && waits then
      early at_ (line.wire.since_ms + Wire.allowedTimeoutMs cfg line.wire.opened)
    else at_

def nextRetryAt {D F : Type} (retries : Array (Nat × TodoOf D F)) : Option Nat :=
  retries.foldl (fun earliest retry => some (min (earliest.getD retry.1) retry.1)) none

/-- The earliest time an in-flight `CancelRequest` socket times out and must be reaped. -/
def nextCancelDeadline (cancels : Std.HashMap UInt32 Wire.Cancel) : Option Nat :=
  cancels.fold (init := none) fun at_ _ c =>
    let t := c.deadline
    some (min (at_.getD t) t)

def collectStopFinishes {S D F : Type} (lines : List (Nat × LineOf S D F))
    (clients : List (Nat × (WantOf D F × Nat))) (retries : Array (Nat × TodoOf D F))
    (todo : Array (TodoOf D F)) (jittering : List (Nat × JobOf D F) := []) :
    List (JobOf D F × Outcome Empty Empty) × Bool := Id.run do
  let mut seen : Std.HashSet Nat := {}
  let mut out : Array (JobOf D F × Outcome Empty Empty) := #[]
  let mut clearedPrune := false
  let add (seen : Std.HashSet Nat) (out : Array (JobOf D F × Outcome Empty Empty))
      (job : JobOf D F) (res : Outcome Empty Empty) :=
    if seen.contains job.reqId then (seen, out)
    else (seen.insert job.reqId, out.push (job, res))
  let addTodo (seen : Std.HashSet Nat) (out : Array (JobOf D F × Outcome Empty Empty))
      (item : TodoOf D F) :=
    match item with
    | .pool _ => (seen, out)
    | .start job | .step job _ | .advanceLine _ job _ | .ended job _ _ =>
      add seen out job (.failed .unavailable)
  for (_, line) in lines do
    match line.use with
    | .idle => pure ()
    | .ids job .. | .idsInTx job .. =>
      let (s', o') := add seen out job (.failed .unavailable); seen := s'; out := o'
    | .attempt job _ isCommit _ =>
      let res : Outcome Empty Empty :=
        if isCommit then .unknown Outcome.lostCommit else .failed .unavailable
      let (s', o') := add seen out job res; seen := s'; out := o'
    | .prune _ => clearedPrune := true
  for (_, (want, _)) in clients do
    match want with
    | .ids job .. | .attempt job .. =>
      let (s', o') := add seen out job (.failed .unavailable); seen := s'; out := o'
    | .prune => clearedPrune := true
  for (_, item) in retries do
    let (s', o') := addTodo seen out item; seen := s'; out := o'
  for item in todo do
    let (s', o') := addTodo seen out item; seen := s'; out := o'
  for (_, job) in jittering do
    let (s', o') := add seen out job (.failed .unavailable); seen := s'; out := o'
  return (out.toList, clearedPrune)

/-! ## Unified pure `Core.State`, `Core.Event`, `Core.Action`, and `Core.turn` -/

/-- Telemetry tally event emitted by `Core.turn`. -/
inductive CountEvent where
  | called
  | attempted (attempt : Attempt Unit Unit)
  | ended (outcome : Outcome Unit Unit)
  | endedEmpty (outcome : Outcome Empty Empty)

/-- All single-threaded state of one `Postgres.Core` driver. Kept behind a single `IO.Ref` in the
IO shell so every `HashMap`/`Array` update runs linearly in place with reference count 1. -/
structure State (S D F : Type) where
  pool : Lanes.Pool.State := {}
  lines : Std.HashMap Nat (LineOf S D F) := {}
  sockets : Std.HashMap UInt32 Nat := {}
  cancels : Std.HashMap UInt32 Wire.Cancel := {}
  opening : List Nat := []
  clients : Std.HashMap Nat (WantOf D F × Nat) := {}
  rstates : Std.HashMap Nat CallFlow.RetryState := {}
  /-- Jobs awaiting a CSPRNG jitter draw between emitting `.needJitter` and receiving `.retryJitter`,
  so `.cancel` and `.stop` arriving in that gap still find them. -/
  jittering : Std.HashMap Nat (JobOf D F) := {}
  fresh : Nat := 0
  retries : Array (Nat × TodoOf D F) := #[]
  /-- Deferred work preserved across turns whenever `drainLoop` reaches its per-turn fuel bound,
  so no pending step or completion is ever discarded. -/
  pending : Array (TodoOf D F) := #[]
  supply : Ids.Supply := {}
  moreReadable : Array (UInt32 × UInt64) := #[]
  lastFailure : Option Closing := none

/-- Events delivered by the IO shell to `Core.turn`. -/
inductive Event (S D F : Type) where
  /-- Enqueue a new `DbM` or `Script` call. -/
  | start (reqId : ReqId) (call : CallKind) (step : StepOf D) (onFail : F) (now_ms : Nat)
  /-- Outcome of `Wire.dialPlan`: `some (line, initActs)` or `none` if no target could start. -/
  | dialed (opened : Option (Wire.LineOf S × List Conn.Action)) (now_ms : Nat)
  /-- Outcome of `Wire.ready` or `Wire.run` on connection `id`, carrying the taken `line`. -/
  | wireDone (id : Nat) (line : LineOf S D F) (wire : Wire.LineOf S) (sigs : Array Wire.Signal)
      (hitCap : Bool) (flags : UInt64) (now_ms : Nat)
  /-- Provide random retry jitter for a retryable attempt (`.conflict` / `.dropped`). -/
  | retryJitter (job : JobOf D F) (attempt : Attempt Unit Unit) (jitter : Nat) (now_ms : Nat)
  /-- A `CancelRequest` socket was started for line `id`. -/
  | cancelStarted (id : Nat) (cancel : Wire.Cancel) (retireLine : Bool)
  /-- Periodic timer tick (after `moreReadable` replay). -/
  | tick (now_ms : Nat)
  /-- Shared `Live.Pruner` says a `lanes_announced` prune is now due. -/
  | startPrune (now_ms : Nat)
  /-- Cancel all in-flight and queued work belonging to `reqId`. -/
  | cancel (reqId : ReqId) (now_ms : Nat)
  /-- Stop the core cleanly and fail/close all active work and sockets. -/
  | stop (now_ms : Nat)

/-- Side effects requested by `Core.turn` for the IO shell to execute in order. -/
inductive Action (S D F : Type) where
  | dial
  | runWire (id : Nat) (line : LineOf S D F) (actions : List Conn.Action)
  | dropWire (id : Nat) (wire : Wire.LineOf S)
  | fireCancel (id : Nat) (peerAddr : ByteArray) (peerPort : UInt16) (bytes : ByteArray)
      (retireLine : Bool)
  | needJitter (job : JobOf D F) (attempt : Attempt Unit Unit)
  | closeSocket (socket : UInt32)
  | deliver (d : D)
  | fail (f : F) (outcome : Outcome Empty Empty)
  | count (call : CallKind) (ev : CountEvent)
  | pruneFinished
  | pruneWrote

/-- Next wakeup timestamp for `Loop.wait`, computed purely from `State`. -/
def wakeAt {S D F : Type} (cfg : Config) (st : State S D F) (now : Nat) : Option Nat :=
  if !st.moreReadable.isEmpty || !st.pending.isEmpty then some now
  else
    let due := [nextRetryAt st.retries,
      nextDeadline cfg.client st.clients st.lines,
      nextCancelDeadline st.cancels]
    due.foldl (fun earliest at_ =>
      match earliest, at_ with
      | some e, some a => some (min e a)
      | none, a | a, none => a) none

section Machine

variable {S D F : Type}

/-- Internal accumulator threaded linearly through one `turn`. -/
structure TurnCtx (S D F : Type) where
  st : State S D F
  todo : Array (TodoOf D F) := #[]
  acts : Array (Action S D F) := #[]

def emit (ctx : TurnCtx S D F) (a : Action S D F) : TurnCtx S D F :=
  { ctx with acts := ctx.acts.push a }

def pushTodo (ctx : TurnCtx S D F) (item : TodoOf D F) : TurnCtx S D F :=
  { ctx with todo := ctx.todo.push item }

def freshNum (st : State S D F) : Nat × State S D F :=
  (st.fresh, { st with fresh := st.fresh + 1 })

def isCancelled (st : State S D F) (jobId : Nat) : Bool :=
  (st.rstates[jobId]?.map (·.cancelled)).getD false

def tryDrawLocalId (cfg : Config) (st : State S D F) (jobId slot : Nat) :
    Except (Option Sql.Sequence) Int64 × State S D F :=
  let rstate := st.rstates[jobId]?.getD {}
  match CallFlow.takeId rstate slot with
  | some cached => (.ok cached, st)
  | none =>
    match cfg.sequence with
    | none => (.error none, st)
    | some seq =>
      let (taken?, supply') := st.supply.take cfg.policy.max 1
      match taken? with
      | some n =>
        let freshId := Int64.ofNat n
        let rstates := st.rstates
        let st := { st with rstates := {}, supply := supply' }
        let rstates := rstates.insert jobId (CallFlow.recordId rstate freshId)
        (.ok freshId, { st with rstates })
      | none =>
        (.error (some seq), { st with supply := supply' })

def recordFetchedId (cfg : Config) (st : State S D F) (jobId first : Nat) (block : Nat) :
    Int64 × State S D F :=
  let supply' := st.supply.refill cfg.policy.max first block 1
  let freshId := Int64.ofNat first
  let rstate := st.rstates[jobId]?.getD {}
  let rstates := st.rstates
  let st := { st with rstates := {}, supply := supply' }
  let rstates := rstates.insert jobId (CallFlow.recordId rstate freshId)
  (freshId, { st with rstates })

def giveUpOnLine (ctx : TurnCtx S D F) (id : Nat) (line : LineOf S D F)
    (job : JobOf D F) : LineOf S D F × TurnCtx S D F :=
  let ctx := pushTodo (pushTodo ctx (.pool (.checkin id false))) (.ended job .dropped none)
  ({ line with use := .idle }, ctx)

def advanceOnLine (cfg : Config) (now : Nat) (id : Nat) (job : JobOf D F) :
    Nat → LineOf S D F → StepOf D → TurnCtx S D F → LineOf S D F × Bool × TurnCtx S D F
  | 0, line, step, ctx =>
    (line, false, pushTodo ctx (.advanceLine id job step))
  | fuel + 1, line, step, ctx =>
    match step with
    | .send request onReply isCommit =>
      if isCancelled ctx.st job.id then
        let (line', ctx') := giveUpOnLine ctx id line job
        (line', false, ctx')
      else
        let (w', num, connActs) := Wire.submitStep line.wire request now
        let line' := { line with wire := w', use := .attempt job onReply isCommit num }
        let ctx := emit ctx (.runWire id line' connActs)
        (line', true, ctx)
    | .needId slot onId _ =>
      if isCancelled ctx.st job.id then
        let (line', ctx') := giveUpOnLine ctx id line job
        (line', false, ctx')
      else
        let (res, st') := tryDrawLocalId cfg ctx.st job.id slot
        let ctx := { ctx with st := st' }
        match res with
        | .ok freshId => advanceOnLine cfg now id job fuel line (onId freshId) ctx
        | .error (some seq) =>
          let (w', num, connActs) := Wire.submitStep line.wire (.statement seq.next) now
          let line' := { line with wire := w', use := .idsInTx job slot onId num }
          let ctx := emit ctx (.runWire id line' connActs)
          (line', true, ctx)
        | .error none =>
          let (w', num, connActs) := Wire.submitStep line.wire .rollback now
          let failStep : Reply → StepOf D := fun _ =>
            .done (.error "freshId requires a configured Postgres.Source") none
          let line' := { line with wire := w', use := .attempt job failStep false num }
          let ctx := emit ctx (.runWire id line' connActs)
          (line', true, ctx)
    | .done attempt deliver =>
      let ctx := pushTodo (pushTodo ctx (.pool (.checkin id line.poolable)))
        (.ended job attempt deliver)
      ({ line with use := .idle }, false, ctx)

def handleSignal (cfg : Config) (now : Nat) (id : Nat) (line : LineOf S D F)
    (sig : Wire.Signal) (ctx : TurnCtx S D F) : LineOf S D F × Bool × TurnCtx S D F :=
  match sig with
  | .redialed oldSock newSock =>
    let sockets := ctx.st.sockets
    let st : State S D F := { ctx.st with sockets := {} }
    let sockets := (sockets.erase oldSock).insert newSock id
    (line, false, { ctx with st := { st with sockets } })
  | .opened =>
    let st : State S D F := { ctx.st with opening := ctx.st.opening.erase id }
    (line, false, pushTodo { ctx with st } (.pool (.opened id)))
  | .reply replied reply =>
    match line.use with
    | .idle => (line, false, ctx)
    | .ids job _ onId awaited =>
      if replied == awaited then
        let line := { line with use := .idle }
        let ctx := pushTodo ctx (.pool (.checkin id line.poolable))
        match cfg.sequence, Sql.rowsOf reply with
        | some seq, some r =>
          match Sql.Sequence.fetched r with
          | some first =>
            if isCancelled ctx.st job.id then
              let supply' := ctx.st.supply.refill cfg.policy.max first seq.block 0
              (line, false, pushTodo { ctx with st := { ctx.st with supply := supply' } }
                (.ended job .dropped none))
            else
              let (freshId, st') := recordFetchedId cfg ctx.st job.id first seq.block
              (line, false, pushTodo { ctx with st := st' } (.step job (onId freshId)))
          | none => (line, false, pushTodo ctx (.ended job .dropped none))
        | none, _ | some _, none => (line, false, pushTodo ctx (.ended job .dropped none))
      else (line, false, ctx)
    | .idsInTx job _ onId awaited =>
      if replied == awaited then
        let idleLine := { line with use := .idle }
        match cfg.sequence, Sql.rowsOf reply with
        | some seq, some r =>
          match Sql.Sequence.fetched r with
          | some first =>
            if isCancelled ctx.st job.id then
              let supply' := ctx.st.supply.refill cfg.policy.max first seq.block 0
              let (line', ctx') := giveUpOnLine { ctx with st := { ctx.st with supply := supply' } }
                id idleLine job
              (line', false, ctx')
            else
              let (freshId, st') := recordFetchedId cfg ctx.st job.id first seq.block
              advanceOnLine cfg now id job 64 idleLine (onId freshId) { ctx with st := st' }
          | none =>
            advanceOnLine cfg now id job 64 idleLine
              (.send .rollback (fun _ => .done .dropped none) false) ctx
        | none, _ | some _, none =>
          advanceOnLine cfg now id job 64 idleLine
            (.send .rollback (fun _ => .done .dropped none) false) ctx
      else (line, false, ctx)
    | .attempt job onReply _ awaited =>
      if replied == awaited then
        advanceOnLine cfg now id job 64 { line with use := .idle } (onReply reply) ctx
      else (line, false, ctx)
    | .prune awaited =>
      if replied == awaited then
        let line := { line with use := .idle }
        let ctx := emit ctx .pruneFinished
        (line, false, pushTodo ctx (.pool (.checkin id line.poolable)))
      else (line, false, ctx)
  | .failed why =>
    let st : State S D F := match why with
      | some w => { ctx.st with lastFailure := some w }
      | none => ctx.st
    let (line, ctx) :=
      if line.use matches .prune _ then ({ line with use := .idle }, emit { ctx with st } .pruneFinished)
      else (line, { ctx with st })
    if ctx.st.opening.contains id then
      let st : State S D F := { ctx.st with opening := ctx.st.opening.erase id }
      (line, false, pushTodo { ctx with st } (.pool .failed))
    else (line, false, ctx)
  | .closed _ =>
    let (line, ctx) :=
      if line.use matches .prune _ then ({ line with use := .idle }, emit ctx .pruneFinished)
      else (line, ctx)
    (line, false, pushTodo ctx (.pool (.checkin id false)))

def checkout (cfg : Config) (now : Nat) (want : WantOf D F) (ctx : TurnCtx S D F) :
    TurnCtx S D F :=
  let (client, st) := freshNum ctx.st
  let clients := st.clients
  let st : State S D F := { st with clients := {} }
  let clients := clients.insert client (want, now + cfg.checkout_ms)
  pushTodo { ctx with st := { st with clients } } (.pool (.checkout client))

def refused (want : WantOf D F) (ctx : TurnCtx S D F) : TurnCtx S D F :=
  match want with
  | .ids job .. | .attempt job .. => pushTodo ctx (.ended job .dropped none)
  | .prune => emit ctx .pruneFinished

def submitOnLine (cfg : Config) (now : Nat) (conn : Nat) (want : WantOf D F)
    (ctx : TurnCtx S D F) : Bool × TurnCtx S D F :=
  let lines := ctx.st.lines
  match lines[conn]? with
  | none => (false, ctx)
  | some line =>
    let reqAndUse? : Option (Request × (Nat → UseOf D F)) :=
      match want, cfg.sequence with
      | .ids job slot onId, some q => some (.statement q.next, .ids job slot onId)
      | .ids .., none => none
      | .attempt job req onReply isCommit, _ => some (req, .attempt job onReply isCommit)
      | .prune, _ => some (.statement (Live.pruneExcess cfg.announced_max), .prune)
    match reqAndUse? with
    | none => (false, ctx)
    | some (req, mkUse) =>
      let st : State S D F := { ctx.st with lines := {} }
      let lines := lines.erase conn
      let (w', num, connActs) := Wire.submitStep line.wire req now
      let line' : LineOf S D F := { line with wire := w', use := mkUse num }
      let ctx := emit { ctx with st := { st with lines } } (.runWire conn line' connActs)
      (true, ctx)

def pooled (cfg : Config) (now : Nat) (event : Lanes.Pool.Event) (ctx : TurnCtx S D F) :
    TurnCtx S D F :=
  let (pool', poolActs) := Lanes.Pool.step cfg.policy ctx.st.pool event
  let ctx := { ctx with st := { ctx.st with pool := pool' } }
  poolActs.foldl (init := ctx) fun ctx action =>
    match action with
    | .connect => emit ctx .dial
    | .give client conn =>
      let clients := ctx.st.clients
      let st : State S D F := { ctx.st with clients := {} }
      match clients[client]? with
      | some (want, _) =>
        let clients := clients.erase client
        let ctx := { ctx with st := { st with clients } }
        if want.job?.any (fun job => isCancelled ctx.st job.id) then
          refused want (pushTodo ctx (.pool (.checkin conn true)))
        else
          let (sent, ctx) := submitOnLine cfg now conn want ctx
          if sent then ctx
          else refused want (pushTodo ctx (.pool (.checkin conn false)))
      | none =>
        pushTodo { ctx with st := { st with clients } } (.pool (.checkin conn true))
    | .refuse client _ =>
      let clients := ctx.st.clients
      let st : State S D F := { ctx.st with clients := {} }
      match clients[client]? with
      | some (want, _) =>
        let clients := clients.erase client
        refused want { ctx with st := { st with clients } }
      | none => { ctx with st := { st with clients } }
    | .close conn =>
      let lines := ctx.st.lines
      let st : State S D F := { ctx.st with lines := {} }
      match lines[conn]? with
      | some line =>
        let lines := lines.erase conn
        let sockets := st.sockets
        let st : State S D F := { st with sockets := {} }
        let sockets := sockets.erase line.wire.socket
        emit { ctx with st := { st with lines, sockets } } (.dropWire conn line.wire)
      | none => { ctx with st := { st with lines } }

def stepJob (cfg : Config) (now : Nat) (job : JobOf D F) (s : StepOf D)
    (ctx : TurnCtx S D F) : TurnCtx S D F :=
  match s with
  | .done attempt deliver => pushTodo ctx (.ended job attempt deliver)
  | .send req onReply isCommit =>
    if isCancelled ctx.st job.id then pushTodo ctx (.ended job .dropped none)
    else checkout cfg now (.attempt job req onReply isCommit) ctx
  | .needId slot onId _ =>
    if isCancelled ctx.st job.id then pushTodo ctx (.ended job .dropped none)
    else
      let (res, st') := tryDrawLocalId cfg ctx.st job.id slot
      let ctx := { ctx with st := st' }
      match res with
      | .ok freshId => pushTodo ctx (.step job (onId freshId))
      | .error (some _) => checkout cfg now (.ids job slot onId) ctx
      | .error none =>
        pushTodo ctx (.ended job (.error "freshId requires a configured Postgres.Source") none)

def applyDecision (now : Nat) (job : JobOf D F) (deliver : Option D)
    (decision : CallFlow.Decision Unit Unit) (ctx : TurnCtx S D F) : TurnCtx S D F :=
  match decision with
  | .done outcome =>
    let rstates := ctx.st.rstates
    let st : State S D F := { ctx.st with rstates := {} }
    let rstates := rstates.erase job.id
    let ctx := emit { ctx with st := { st with rstates } } (.count job.call (.ended outcome))
    match outcome with
    | .ok () =>
      let ctx := match deliver with | some d => emit ctx (.deliver d) | none => ctx
      if job.call matches .announces _ then emit ctx .pruneWrote else ctx
    | .aborted () =>
      match deliver with | some d => emit ctx (.deliver d) | none => ctx
    | .failed why => emit ctx (.fail job.onFail (.failed why))
    | .unknown why => emit ctx (.fail job.onFail (.unknown why))
  | .retry wait next =>
    let rstates := ctx.st.rstates
    let retries := ctx.st.retries
    let st : State S D F := { ctx.st with rstates := {}, retries := #[] }
    let rstates := rstates.insert job.id next
    let retries := retries.push (now + wait, .start job)
    { ctx with st := { st with rstates, retries } }

def endedWithJitter (cfg : Config) (now jitter : Nat) (job : JobOf D F)
    (attempt : Attempt Unit Unit) (deliver : Option D) (ctx : TurnCtx S D F) : TurnCtx S D F :=
  let jittering := ctx.st.jittering
  let st : State S D F := { ctx.st with jittering := {} }
  let jittering := jittering.erase job.id
  let ctx : TurnCtx S D F := { ctx with st := { st with jittering } }
  if ctx.st.pool.closed then
    ctx
  else
    match ctx.st.rstates[job.id]? with
    | none => ctx
    | some rstate =>
      if rstate.cancelled then
        applyDecision now job deliver (.done (.failed .unavailable)) ctx
      else
        let decision := CallFlow.decide cfg.flow rstate now jitter attempt
        applyDecision now job deliver decision ctx

def ended (cfg : Config) (now : Nat) (job : JobOf D F)
    (attempt : Attempt Unit Unit) (deliver : Option D) (ctx : TurnCtx S D F) : TurnCtx S D F :=
  let ctx := emit ctx (.count job.call (.attempted attempt))
  let rstate := ctx.st.rstates[job.id]?.getD { started_ms := now }
  match attempt with
  | .conflict | .dropped =>
    if rstate.cancelled || ctx.st.pool.closed then
      applyDecision now job deliver (.done (.failed .unavailable)) ctx
    else
      -- Defer CSPRNG jitter draw to IO shell only on retryable attempts (zero syscalls on commit!)
      let jittering := ctx.st.jittering
      let st : State S D F := { ctx.st with jittering := {} }
      let jittering := jittering.insert job.id job
      emit { ctx with st := { st with jittering } } (.needJitter job attempt)
  | _ =>
    let decision := afterCancel rstate.cancelled (CallFlow.decide cfg.flow rstate now 0 attempt)
    applyDecision now job deliver decision ctx

def drainLoop (cfg : Config) (now : Nat) :
    Nat → TurnCtx S D F → TurnCtx S D F
  | 0, ctx =>
    if ctx.todo.isEmpty then ctx
    else
      let pending := ctx.st.pending
      let st : State S D F := { ctx.st with pending := #[] }
      { ctx with st := { st with pending := pending ++ ctx.todo }, todo := #[] }
  | fuel + 1, ctx =>
    if ctx.todo.isEmpty then ctx
    else
      let batch := ctx.todo
      let ctx := { ctx with todo := #[] }
      let ctx := batch.foldl (init := ctx) fun ctx item =>
        match item with
        | .pool ev => pooled cfg now ev ctx
        | .start job => stepJob cfg now job job.startStep ctx
        | .step job next => stepJob cfg now job next ctx
        | .advanceLine id job next =>
          let lines := ctx.st.lines
          match lines[id]? with
          | none => ctx
          | some line =>
            let st : State S D F := { ctx.st with lines := {} }
            let lines := lines.erase id
            let (line', handedOff, ctx') :=
              advanceOnLine cfg now id job 64 line next { ctx with st := { st with lines } }
            if handedOff then ctx'
            else if line'.wire.closed && !line'.wire.opened then
              let sockets := ctx'.st.sockets
              let st : State S D F := { ctx'.st with sockets := {} }
              { ctx' with st := { st with sockets := sockets.erase line'.wire.socket } }
            else
              let lines := ctx'.st.lines
              let st : State S D F := { ctx'.st with lines := {} }
              { ctx' with st := { st with lines := lines.insert id line' } }
        | .ended job attempt deliver => ended cfg now job attempt deliver ctx
      drainLoop cfg now fuel ctx

def drain (cfg : Config) (now : Nat) (ctx : TurnCtx S D F) : TurnCtx S D F :=
  let ctx : TurnCtx S D F :=
    if ctx.st.pending.isEmpty then ctx
    else
      let pending := ctx.st.pending
      let st : State S D F := { ctx.st with pending := #[] }
      { ctx with st, todo := pending ++ ctx.todo }
  let fuel := max 256 (ctx.st.clients.size * 4 + ctx.st.lines.size * 4 + ctx.st.retries.size * 4 + 256)
  drainLoop cfg now fuel ctx

/-- One pure, total state transition of `Postgres.Core`. -/
def turn (cfg : Config) (st : State S D F) (ev : Event S D F) :
    State S D F × Array (Action S D F) :=
  let ctx : TurnCtx S D F := { st }
  let ctx : TurnCtx S D F := match ev with
    | .start reqId call step onFail now =>
      let (jobId, st) := freshNum ctx.st
      let rstates := st.rstates
      let st : State S D F := { st with rstates := {} }
      let rstates := rstates.insert jobId { started_ms := now }
      let job : JobOf D F := { id := jobId, reqId, call, startStep := step, onFail }
      let ctx := emit { ctx with st := { st with rstates } } (.count call .called)
      drain cfg now (pushTodo ctx (.start job))
    | .dialed opened now =>
      match opened with
      | none => drain cfg now (pushTodo ctx (.pool .failed))
      | some (w, initActs) =>
        let (id, st) := freshNum ctx.st
        let sockets := st.sockets
        let st : State S D F := { st with sockets := {} }
        let sockets := sockets.insert w.socket id
        let st : State S D F := { st with sockets, opening := id :: st.opening }
        emit { ctx with st } (.runWire id { wire := w } initActs)
    | .wireDone id line w' sigs hitCap flags now =>
      let ctx : TurnCtx S D F :=
        if hitCap && !w'.closed then
          let moreReadable := ctx.st.moreReadable
          let st : State S D F := { ctx.st with moreReadable := #[] }
          { ctx with st := { st with moreReadable := moreReadable.push (w'.socket, flags) } }
        else ctx
      let (line, handedOff, ctx) :=
        sigs.foldl (init := ({ line with wire := w' }, false, ctx)) fun (line, handedOff, ctx) sig =>
          let (line', sentNow, ctx') := handleSignal cfg now id line sig ctx
          (line', handedOff || sentNow, ctx')
      let ctx : TurnCtx S D F :=
        if handedOff then ctx
        else if line.wire.closed && !line.wire.opened then
          let sockets := ctx.st.sockets
          let st : State S D F := { ctx.st with sockets := {} }
          { ctx with st := { st with sockets := sockets.erase line.wire.socket } }
        else
          let lines := ctx.st.lines
          let st : State S D F := { ctx.st with lines := {} }
          { ctx with st := { st with lines := lines.insert id line } }
      drain cfg now ctx
    | .retryJitter job attempt jitter now =>
      endedWithJitter cfg now jitter job attempt none ctx
    | .cancelStarted id c retireLine =>
      let cancels := ctx.st.cancels
      let st : State S D F := { ctx.st with cancels := {} }
      let cancels := cancels.insert c.socket c
      let st : State S D F := { st with cancels }
      let st : State S D F :=
        if retireLine then
          let lines := st.lines
          let st : State S D F := { st with lines := {} }
          { st with lines := lines.modify id ({ · with cancelled := true }) }
        else st
      { ctx with st }
    | .tick now =>
      -- 1. Reap timed-out CancelRequest sockets
      let staleCancels := collectStaleCancels now ctx.st.cancels
      let ctx : TurnCtx S D F := staleCancels.foldl (init := ctx) fun ctx sock =>
        let cancels := ctx.st.cancels
        let st : State S D F := { ctx.st with cancels := {} }
        emit { ctx with st := { st with cancels := cancels.erase sock } } (.closeSocket sock)
      -- 2. Move due retries onto todo
      let ctx : TurnCtx S D F :=
        if ctx.st.retries.isEmpty then ctx
        else
          let retries := ctx.st.retries
          let st : State S D F := { ctx.st with retries := #[] }
          let (due, pending) := retries.partition (·.1 ≤ now)
          let ctx : TurnCtx S D F := { ctx with st := { st with retries := pending } }
          due.foldl (init := ctx) fun ctx (_, item) => pushTodo ctx item
      -- 3. Expire late clients
      let late := collectLateClients now ctx.st.clients
      let ctx : TurnCtx S D F := late.foldl (init := ctx) fun ctx client =>
        pushTodo ctx (.pool (.expire client))
      -- 4. Deadline slow lines
      let slow := collectSlowLines cfg.client now ctx.st.lines
      let ctx : TurnCtx S D F := slow.foldl (init := ctx) fun ctx id =>
        let lines := ctx.st.lines
        let st : State S D F := { ctx.st with lines := {} }
        match lines[id]? with
        | none => { ctx with st := { st with lines } }
        | some line =>
          let lines := lines.erase id
          let ctx : TurnCtx S D F := { ctx with st := { st with lines } }
          let ctx : TurnCtx S D F :=
            if line.wire.opened && !(line.use matches .idle) then
              match line.wire.conn.cancelBytes with
              | some bytes =>
                emit ctx (.fireCancel id line.wire.peerAddr line.wire.peerPort bytes false)
              | none => ctx
            else ctx
          let (w', connActs) := Wire.stepConn line.wire .deadline
          emit ctx (.runWire id { line with wire := w' } connActs)
      drain cfg now ctx
    | .startPrune now =>
      drain cfg now (checkout cfg now .prune ctx)
    | .cancel reqId now =>
      -- Drop queued retries for reqId and reclaim their rstates
      let retries := ctx.st.retries
      let st : State S D F := { ctx.st with retries := #[] }
      let (keptRetries, droppedRetries) := retries.partition fun (_, item) =>
        match item with
        | .start job | .step job _ | .ended job _ _ => job.reqId != reqId
        | .advanceLine _ _ _ | .pool _ => true
      let rstates := droppedRetries.foldl (init := st.rstates) fun m (_, item) =>
        match item with
        | .start job | .step job _ | .ended job _ _ => m.erase job.id
        | .advanceLine _ _ _ | .pool _ => m
      -- Drop deferred pending steps for reqId (keeping advanceLine so its line checks in cleanly)
      let pending := st.pending
      let st : State S D F := { st with pending := #[] }
      let (keptPending, droppedPending) := pending.partition fun item =>
        match item with
        | .start job | .step job _ | .ended job _ _ => job.reqId != reqId
        | .advanceLine _ _ _ | .pool _ => true
      let rstates := droppedPending.foldl (init := rstates) fun m item =>
        match item with
        | .start job | .step job _ | .ended job _ _ => m.erase job.id
        | .advanceLine _ _ _ | .pool _ => m
      let rstates := keptPending.foldl (init := rstates) fun m item =>
        match item with
        | .advanceLine _ job _ =>
          if job.reqId == reqId then m.modify job.id ({ · with cancelled := true }) else m
        | _ => m
      let rstates := st.jittering.fold (init := rstates) fun m jobId job =>
        if job.reqId == reqId then m.modify jobId ({ · with cancelled := true }) else m
      let st : State S D F := { st with retries := keptRetries, pending := keptPending, rstates }
      let waiting := clientsMatchingReq reqId st.clients
      let active := activeLinesMatchingReq reqId st.lines
      let toMark := cancelledJobs waiting st.clients active
      let rstates := st.rstates
      let st : State S D F := { st with rstates := {} }
      let rstates := toMark.foldl (init := rstates) fun m job =>
        m.modify job.id ({ · with cancelled := true })
      let ctx : TurnCtx S D F := { ctx with st := { st with rstates } }
      let ctx : TurnCtx S D F := waiting.foldl (init := ctx) fun ctx client =>
        pushTodo ctx (.pool (.expire client))
      let ctx : TurnCtx S D F := active.foldl (init := ctx) fun ctx (id, line) =>
        match line.wire.conn.cancelBytes with
        | some bytes =>
          emit ctx (.fireCancel id line.wire.peerAddr line.wire.peerPort bytes true)
        | none => ctx
      if waiting.isEmpty then ctx else drain cfg now ctx
    | .stop now =>
      let (finishes, clearedPrune) :=
        collectStopFinishes ctx.st.lines.toList ctx.st.clients.toList ctx.st.retries ctx.st.pending
          ctx.st.jittering.toList
      let ctx : TurnCtx S D F := if clearedPrune then emit ctx .pruneFinished else ctx
      let ctx : TurnCtx S D F := finishes.foldl (init := ctx) fun ctx (job, res) =>
        emit (emit ctx (.count job.call (.endedEmpty res))) (.fail job.onFail res)
      let opening := ctx.st.opening
      let ctx : TurnCtx S D F :=
        { ctx with st := { ctx.st with clients := {}, rstates := {}, jittering := {}, opening := [], pending := #[] } }
      let ctx := pushTodo ctx (.pool .close)
      let ctx := opening.foldl (init := ctx) fun ctx _ => pushTodo ctx (.pool .failed)
      let ctx := drain cfg now ctx
      -- Drop any remaining lines not already closed by Pool.step .close
      let remLines := ctx.st.lines.toList
      let ctx : TurnCtx S D F := { ctx with st := { ctx.st with lines := {}, sockets := {} } }
      let ctx := remLines.foldl (init := ctx) fun ctx (id, line) =>
        emit ctx (.dropWire id line.wire)
      -- Close any remaining cancel sockets
      let remCancels := ctx.st.cancels.toList
      let ctx : TurnCtx S D F :=
        { ctx with st := { ctx.st with cancels := {}, moreReadable := #[], retries := #[], pending := #[], jittering := {} } }
      remCancels.foldl (init := ctx) fun ctx (sock, _) => emit ctx (.closeSocket sock)
  (ctx.st, ctx.acts)

end Machine

end Lanes.Postgres.Core
