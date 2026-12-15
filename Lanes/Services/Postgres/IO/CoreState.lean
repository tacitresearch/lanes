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
public import Lanes.Runtime.LoopPlace

/-! Type-erased on-loop `Postgres.Core` state (`Step`, `Job`, `Want`, `Use`, `LineOf`, `Todo`) holding
`BaseIO` callbacks and per-call `IO.Ref CallFlow.RetryState`, plus cancel/deadline/stop planners for
`Lanes/Services/Postgres/IO/Core.lean`. -/

@[expose] public section

namespace Lanes.Postgres.Core

open Lanes.Db Lanes.Runtime

def collectStaleCancels (now : Nat) (cancels : Std.HashMap UInt32 Wire.Cancel) : List UInt32 :=
  cancels.fold (init := []) fun acc sock c =>
    if c.timedOut now then sock :: acc else acc

/-- One type-erased step of an on-loop `DbM` attempt. Lives in `Type 0` so one `Postgres.Core` drives
any `QueryM S β`, `TxnM S R`, or `watchQuery` directly on the HTTP core's `Loop`. -/
inductive Step where
  | send (request : Request) (onReply : Reply → Step) (isCommit : Bool)
  | needId (slot : Nat) (onId : Int64 → Step) (inTx : Bool)
  | done (attempt : Attempt Unit Unit) (deliver : BaseIO Unit)

instance : Inhabited Step := ⟨.done .dropped (pure ())⟩

/-- Whether a script's request may have taken effect once sent: a `COMMIT`, or a statement
outside a transaction (`inTx` false), which commits by itself. A script cut off with such a
request in flight is told `unknown`, never `failed`; one cut off inside its transaction, before
its `COMMIT`, has changed nothing. -/
def scriptMayCommit (inTx : Bool) : Request → Bool
  | .commit => true
  | .statement _ | .batch none _ => !inTx
  | .begin _ | .beginThen .. | .batch (some _) _ | .rollback => false

/-- Whether a script is inside a transaction once `request` is sent. -/
def scriptInTx (inTx : Bool) : Request → Bool
  | .begin _ | .beginThen .. | .batch (some _) _ => true
  | .commit | .rollback => false
  | .statement _ | .batch none _ => inTx

/-- A script as the type-erased steps of one attempt: its answer is delivered once `CallFlow`
says the call is done. -/
def Step.ofScript {E α : Type} (deliver : Outcome E α → BaseIO Unit) (inTx : Bool) :
    Script (Attempt E α) → Step
  | .done (.committed a) => .done (.committed ()) (deliver (.ok a))
  | .done (.aborted e) => .done (.aborted ()) (deliver (.aborted e))
  | .done (.refused why) => .done (.refused why) (pure ())
  | .done .conflict => .done .conflict (pure ())
  | .done .dropped => .done .dropped (pure ())
  | .done (.error code) => .done (.error code) (pure ())
  | .done .unknown => .done .unknown (pure ())
  | .send req next =>
    .send req (fun reply => Step.ofScript deliver (scriptInTx inTx req) (next reply))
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

structure Job where
  reqId : ReqId
  call : CallKind
  startStep : BaseIO Step
  /-- Told the outcome of a call that ends with no answer to deliver. -/
  onFinalFailure : Outcome Empty Empty → BaseIO Unit
  rstate : IO.Ref CallFlow.RetryState

inductive Want where
  | ids (job : Job) (slot : Nat) (onId : Int64 → Step)
  | attempt (job : Job) (request : Request) (onReply : Reply → Step) (isCommit : Bool)
  | prune

inductive Use where
  | idle
  | ids (job : Job) (slot : Nat) (onId : Int64 → Step) (awaited : Nat)
  | idsInTx (job : Job) (slot : Nat) (onId : Int64 → Step) (awaited : Nat)
  | attempt (job : Job) (onReply : Reply → Step) (isCommit : Bool) (awaited : Nat)
  | prune (awaited : Nat)

structure LineOf (S : Type) where
  wire : Wire.LineOf S
  use : Use := .idle
  /-- A `CancelRequest` was sent for a request on it. The server may act on one late, on
  whatever the connection runs then, so the line is closed once its request is over, not
  pooled for another's. -/
  cancelled : Bool := false

/-- Whether a line whose request is over goes back to the pool: its connection is reusable, and
no `CancelRequest` sent for it may still be on its way. -/
def LineOf.poolable {S : Type} (line : LineOf S) : Bool :=
  line.wire.conn.reusable && !line.cancelled

theorem LineOf.poolable_cancelled {S : Type} (line : LineOf S) (h : line.cancelled = true) :
    line.poolable = false := by
  simp [LineOf.poolable, h]

/-- The call a line is running, if any. -/
def Use.job? : Use → Option Job
  | .ids job .. | .idsInTx job .. | .attempt job .. => some job
  | .idle | .prune _ => none

/-- The call a waiter for a connection belongs to, if any. -/
def Want.job? : Want → Option Job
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

inductive Todo where
  | pool (event : Lanes.Pool.Event)
  | start (job : Job)
  | step (job : Job) (next : Step)
  | ended (job : Job) (attempt : Attempt Unit Unit) (deliver : BaseIO Unit)

def filterRetriesForCancel (reqId : ReqId) (retries : Array (Nat × Todo)) : Array (Nat × Todo) :=
  retries.filter fun (_, item) =>
    match item with
    | .start job | .step job _ | .ended job _ _ => job.reqId != reqId
    | .pool _ => true

def filterTodoForCancel (reqId : ReqId) (todo : Array Todo) : Array Todo :=
  todo.filter fun item =>
    match item with
    | .start job | .step job _ | .ended job _ _ => job.reqId != reqId
    | .pool _ => true

def clientsMatchingReq (reqId : ReqId) (clients : Std.HashMap Nat (Want × Nat)) : List Nat :=
  clients.fold (init := []) fun acc client (want, _) =>
    let matchesReq := match want with
      | .ids job .. | .attempt job .. => job.reqId == reqId
      | .prune => false
    if matchesReq then client :: acc else acc

def activeLinesMatchingReq {S : Type} (reqId : ReqId) (lines : Std.HashMap Nat (LineOf S)) :
    List (Nat × LineOf S) :=
  lines.fold (init := []) fun acc id line =>
    let matchesReq := match line.use with
      | .ids job .. | .idsInTx job .. | .attempt job .. => job.reqId == reqId
      | .idle | .prune _ => false
    if line.wire.opened && matchesReq then (id, line) :: acc else acc

/-- The calls among those waiting for a connection (`waiting`, of `clients`) and running on a
line (`active`): the ones a cancel gives up. -/
def cancelledJobs {S : Type} (waiting : List Nat) (clients : Std.HashMap Nat (Want × Nat))
    (active : List (Nat × LineOf S)) : List Job :=
  waiting.filterMap (clients[·]? >>= (·.1.job?)) ++ active.filterMap (·.2.use.job?)

/-- The lines with those a `CancelRequest` was sent for (`ids`) marked: none of them is pooled
again (`LineOf.poolable_cancelled`). -/
def retire {S : Type} (ids : List Nat) (lines : Std.HashMap Nat (LineOf S)) :
    Std.HashMap Nat (LineOf S) :=
  ids.foldl (fun lines id => lines.modify id ({ · with cancelled := true })) lines

def collectLateClients (now : Nat) (clients : Std.HashMap Nat (Want × Nat)) : List Nat :=
  clients.fold (init := []) fun late client (_, until_ms) =>
    if until_ms ≤ now then client :: late else late

def collectSlowLines {S : Type} (cfg : Client.Config) (now : Nat)
    (lines : Std.HashMap Nat (LineOf S)) : List Nat :=
  lines.fold (init := []) fun slow id line =>
    let allowed := Wire.allowedTimeoutMs cfg line.wire.opened
    let waits := !line.wire.opened || !(line.use matches .idle)
    if !line.wire.closed && waits && line.wire.since_ms + allowed ≤ now then id :: slow else slow

/-- The earliest time a waiting client or a line's request passes its deadline, at which
`collectLateClients` and `collectSlowLines` find it. -/
def nextDeadline {S : Type} (cfg : Client.Config) (clients : Std.HashMap Nat (Want × Nat))
    (lines : Std.HashMap Nat (LineOf S)) : Option Nat :=
  let early (at_ : Option Nat) (t : Nat) : Option Nat := some (min (at_.getD t) t)
  let byClient := clients.fold (init := none) fun at_ _ (_, until_ms) => early at_ until_ms
  lines.fold (init := byClient) fun at_ _ line =>
    let waits := !line.wire.opened || !(line.use matches .idle)
    if !line.wire.closed && waits then
      early at_ (line.wire.since_ms + Wire.allowedTimeoutMs cfg line.wire.opened)
    else at_

def nextRetryAt (retries : Array (Nat × Todo)) : Option Nat :=
  retries.foldl (fun earliest retry => some (min (earliest.getD retry.1) retry.1)) none

/-- The earliest time an in-flight `CancelRequest` socket times out and must be reaped. -/
def nextCancelDeadline (cancels : Std.HashMap UInt32 Wire.Cancel) : Option Nat :=
  cancels.fold (init := none) fun at_ _ c =>
    let t := c.deadline
    some (min (at_.getD t) t)

def collectStopFinishes {S : Type} (lines : List (Nat × LineOf S))
  (clients : List (Nat × (Want × Nat))) (retries : Array (Nat × Todo))
    (todo : Array Todo) : List (Job × Outcome Empty Empty) × Bool := Id.run do
  let mut seen : Std.HashSet Nat := {}
  let mut out : Array (Job × Outcome Empty Empty) := #[]
  let mut clearedPrune := false
  let add (seen : Std.HashSet Nat) (out : Array (Job × Outcome Empty Empty))
      (job : Job) (res : Outcome Empty Empty) :=
    if seen.contains job.reqId then (seen, out)
    else (seen.insert job.reqId, out.push (job, res))
  let addTodo (seen : Std.HashSet Nat) (out : Array (Job × Outcome Empty Empty)) (item : Todo) :=
    match item with
    | .pool _ => (seen, out)
    | .start job | .step job _ | .ended job _ _ => add seen out job (.failed .unavailable)
  for (_, line) in lines do
    match line.use with
    | .idle => pure ()
    | .ids job .. | .idsInTx job .. =>
      let (s', o') := add seen out job (.failed .unavailable); seen := s'; out := o'
    | .attempt job _ isCommit _ =>
      let res : Outcome Empty Empty := if isCommit then .unknown Outcome.lostCommit else .failed .unavailable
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
  return (out.toList, clearedPrune)

end Lanes.Postgres.Core
