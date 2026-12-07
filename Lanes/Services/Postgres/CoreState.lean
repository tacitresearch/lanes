/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Std.Data.HashMap
public import Std.Data.HashSet
public import Lanes.Db.CallFlow
public import Lanes.Db.Store
public import Lanes.Db.Version
public import Lanes.Services.Postgres.Attempt
public import Lanes.Services.Postgres.EngineState
public import Lanes.Services.Postgres.Live
public import Lanes.Web.Http.Gate
public import Lanes.Web.Http.LiveWire

/-! Pure state types, retry decisions, deadline/cancel/stop planners, and schema DDL builders for
the typed `DbM` PostgreSQL driver (`Lanes/Services/Postgres/IO/Core.lean`). -/

@[expose] public section

namespace Lanes.Postgres.Typed

open Lanes.Db Lanes.Http

/-- Wait and try again, or the outcome of a call whose last attempt ended `a` without an answer. -/
def again {E α : Type} (cfg : CallFlow.Config) (st : CallFlow.RetryState) (now_ms jitter : Nat)
    (a : Attempt α) : Except (Outcome E α) (Nat × CallFlow.RetryState) :=
  match CallFlow.decide cfg st now_ms jitter a with
  | .done (.committed a) => .error (.ok a)
  | .done (.failed why) => .error (.failed (Outcome.failureMessage why))
  | .done .unknown => .error (.unknown "commit outcome unknown")
  | .retry wait next => .ok (wait, next)

def decideTyped {E α : Type} (cfg : CallFlow.Config) (st : CallFlow.RetryState)
    (now_ms jitter : Nat) : TypedAttempt E α → Except (Outcome E α) (Nat × CallFlow.RetryState)
  | .committed a => .error (.ok a)
  | .abortedE e => .error (.aborted e)
  | .aborted why => .error (.failed why)
  | .error code => .error (.failed (Outcome.failureMessage (.error code)))
  | .unknown => .error (.unknown "commit outcome unknown")
  | .conflict => again cfg st now_ms jitter .conflict
  | .dropped => again cfg st now_ms jitter .dropped

def isolationOf : Effect → Isolation
  | .read => .serializableReadOnly
  | .write => .serializable

/-- Single-target descriptor for `Database.address`. -/
inductive Target where
  | address (bytes : ByteArray)
  | name (name : String)

def migrationsLock : Nat := 7406223

def createStatements (schema : Schema) (sequences : List Sql.Sequence) : List Statement :=
  schema.flatMap Sql.create ++ sequences.map (·.create)

def resetStatements (schema : Schema) (names : List String) (sequences : List Sql.Sequence) :
    List (String × List (Option String)) :=
  let drops := (schema.map fun t => (s!"DROP TABLE IF EXISTS {Sql.quote t.name} CASCADE", []))
    ++ sequences.map fun q => (s!"DROP SEQUENCE IF EXISTS {Sql.quote q.name}", [])
  let forget := names.map fun n => (s!"DELETE FROM {Sql.migrationsTable} WHERE name = $1", [some n])
  drops ++ [(Sql.migrationsCreate, [])] ++ forget

/-! ## Type-erased on-loop `DbMCore` state (`Type 0` so one core drives polymorphic `QueryM`/`TxnM`) -/

namespace DbMCore

def corePolicy (policy : Lanes.Pool.Config) (cores : Nat) : Lanes.Pool.Config :=
  { max := max 1 policy.max, waiting_max := max 1 (policy.waiting_max / cores) }

def collectStaleCancels (now : Nat) (cancels : Std.HashMap UInt32 Wire.Cancel) : List UInt32 :=
  cancels.fold (init := []) fun acc sock c =>
    if c.timedOut now then sock :: acc else acc

/-- One type-erased step of an on-loop `DbM` attempt. Lives in `Type 0` so one `DbMCore` drives
any `QueryM S β`, `TxnM S R`, or `watchQuery` directly on the HTTP core's `Loop`. -/
inductive Step where
  | send (request : Request) (onReply : Reply → Step) (isCommit : Bool)
  | needId (slot : Nat) (onId : Int64 → Step) (inTx : Bool)
  | done (attempt : Attempt Unit) (deliver : BaseIO Unit)

instance : Inhabited Step := ⟨.done .dropped (pure ())⟩

structure Job where
  reqId : ReqId
  kind : String
  writesLive : Bool
  startStep : BaseIO Step
  onFinalFailure : Result Unit → BaseIO Unit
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

inductive Todo where
  | pool (event : Lanes.Pool.Event)
  | start (job : Job)
  | step (job : Job) (next : Step)
  | ended (job : Job) (attempt : Attempt Unit) (deliver : BaseIO Unit)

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
    List (LineOf S) :=
  lines.fold (init := []) fun acc _ line =>
    let matchesReq := match line.use with
      | .ids job .. | .idsInTx job .. | .attempt job .. => job.reqId == reqId
      | .idle | .prune _ => false
    if line.wire.opened && matchesReq then line :: acc else acc

def collectLateClients (now : Nat) (clients : Std.HashMap Nat (Want × Nat)) : List Nat :=
  clients.fold (init := []) fun late client (_, until_ms) =>
    if until_ms ≤ now then client :: late else late

def collectSlowLines {S : Type} (cfg : Client.Config) (now : Nat)
    (lines : Std.HashMap Nat (LineOf S)) : List Nat :=
  lines.fold (init := []) fun slow id line =>
    let allowed := Wire.allowedTimeoutMs cfg line.wire.opened
    let waits := !line.wire.opened || !(line.use matches .idle)
    if !line.wire.closed && waits && line.wire.since_ms + allowed ≤ now then id :: slow else slow

def nextRetryAt (retries : Array (Nat × Todo)) : Option Nat :=
  retries.foldl (fun earliest retry => some (min (earliest.getD retry.1) retry.1)) none

def collectStopFinishes {S : Type} (lines : List (Nat × LineOf S))
    (clients : List (Nat × (Want × Nat))) (retries : Array (Nat × Todo))
    (todo : Array Todo) : List (Job × Result Unit) × Bool := Id.run do
  let mut seen : Std.HashSet Nat := {}
  let mut out : Array (Job × Result Unit) := #[]
  let mut clearedPrune := false
  let add (seen : Std.HashSet Nat) (out : Array (Job × Result Unit))
      (job : Job) (res : Result Unit) :=
    if seen.contains job.reqId then (seen, out)
    else (seen.insert job.reqId, out.push (job, res))
  let addTodo (seen : Std.HashSet Nat) (out : Array (Job × Result Unit)) (item : Todo) :=
    match item with
    | .pool _ => (seen, out)
    | .start job | .step job _ | .ended job _ _ => add seen out job (.failed .unavailable)
  for (_, line) in lines do
    match line.use with
    | .idle => pure ()
    | .ids job .. | .idsInTx job .. =>
      let (s', o') := add seen out job (.failed .unavailable); seen := s'; out := o'
    | .attempt job _ isCommit _ =>
      let res : Result Unit := if isCommit then .unknown else .failed .unavailable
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

end DbMCore

end Lanes.Postgres.Typed
