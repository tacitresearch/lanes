/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Std.Data.HashMap
public import Std.Data.HashSet
public import Lanes.Db.CallFlow
public import Lanes.Db.Ids
public import Lanes.Db.ReadOnly
public import Lanes.Db.Store
public import Lanes.Db.Version
public import Lanes.Services.Postgres.Attempt
public import Lanes.Services.Postgres.EngineState
public import Lanes.Services.Postgres.Live
public import Lanes.Web.Http.Gate
public import Lanes.Web.Http.LiveWire

/-! Pure state types, request/reply classifiers, deadline/cancel/stop planners, and schema DDL
builders for the unified typed PostgreSQL driver (`Lanes/Services/Postgres/IO/Core.lean`). -/

@[expose] public section

namespace Lanes.Postgres.Typed

open Lanes.Db Lanes.Http

def attemptError {α : Type} : Stage α → Attempt α
  | .commit _ => .unknown
  | .rollback ended => ended
  | .op .. | .text .. | .announce _ => .dropped

def dbStageError {eff : Effect} {S E α : Type} : DbStage eff S E α → TypedAttempt E α
  | .commit _ => .unknown
  | .rollback ended => ended
  | .single .. | .batch .. => .dropped

def decideTyped {E α : Type} (cfg : CallFlow.Config) (st : CallFlow.RetryState)
    (now_ms jitter : Nat) : TypedAttempt E α → Except (Outcome E α) (Nat × CallFlow.RetryState)
  | .committed a => .error (.ok a)
  | .abortedE e => .error (.aborted e)
  | .aborted why => .error (.failed why)
  | .error code => .error (.failed (Outcome.failureMessage (.error code)))
  | .unknown => .error (.unknown "commit outcome unknown")
  | .conflict =>
    match CallFlow.decide cfg st now_ms jitter (.conflict : Attempt α) with
    | .done (.committed a) => .error (.ok a)
    | .done (.failed why) => .error (.failed (Outcome.failureMessage why))
    | .done .unknown => .error (.unknown "commit outcome unknown")
    | .retry wait next => .ok (wait, next)
  | .dropped =>
    match CallFlow.decide cfg st now_ms jitter (.dropped : Attempt α) with
    | .done (.committed a) => .error (.ok a)
    | .done (.failed why) => .error (.failed (Outcome.failureMessage why))
    | .done .unknown => .error (.unknown "commit outcome unknown")
    | .retry wait next => .ok (wait, next)

def isolationOf : Effect → Isolation
  | .read => .serializableReadOnly
  | .write => .serializable

def buildHandlerContext (ids : Nat) (ordered : Bool) (now_ms : Nat) (seed : UInt64)
    (first : Nat) : Handler.Ctx ids :=
  let ctx := Ids.context { now_ms, seed } first ids
  if ordered then { ctx with order := first } else ctx

def watchTxnOf {Q A : Type} {h : Handler Q A} (queries : Queries h) (live : Q → Bool) (q : Q) :
    Except String (String → Txn (A × Version × List Span)) :=
  match queries q with
  | none => .error "a live route's request is not a query"
  | some r =>
    if !live q then .error "the program does not name this query live"
    else .ok fun snapshot => match Http.Live.version? snapshot with
      | some v => (fun (a, spans) => (a, v, spans)) <$> r.val.withReads.txn
      | none => .abort s!"the snapshot {snapshot} does not read"

/-- Legacy single-target descriptor kept for `Database.address` and tests. -/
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

namespace Core

abbrev Answer (A : Type) := A × Option (Version × List Span)

def watched {A : Type} : Result (Answer A) → Result (A × Version × List Span)
  | .committed (a, some (v, spans)) => .committed (a, v, spans)
  | .committed (_, none) => .failed (.aborted "a live query answered no version")
  | .failed why => .failed why
  | .unknown => .unknown

def answered {A : Type} : Result (Answer A) → Result A
  | .committed (a, _) => .committed a
  | .failed why => .failed why
  | .unknown => .unknown

structure Job (Q A : Type) where
  call : Call Q
  begin : Stage.Next (Answer A)
  live : Bool := false
  rstate : CallFlow.RetryState := {}

inductive Want (Q A : Type) where
  | ids (call : Call Q) (rstate : CallFlow.RetryState)
  | attempt (job : Job Q A) (request : Request) (stage : Stage (Answer A))
  | prune

inductive Use (Q A : Type) where
  | idle
  | ids (call : Call Q) (rstate : CallFlow.RetryState) (awaited : Nat)
  | attempt (job : Job Q A) (stage : Stage (Answer A)) (awaited : Nat)
  | prune (awaited : Nat)

structure LineOf (Q A S : Type) where
  wire : Wire.LineOf S
  use : Use Q A := .idle

inductive Todo (Q A : Type) where
  | pool (event : Lanes.Pool.Event)
  | start (call : Call Q) (first : Nat)
  | draw (call : Call Q) (rstate : CallFlow.RetryState)
  | undrawn (call : Call Q) (rstate : CallFlow.RetryState)
  | attempt (job : Job Q A)
  | ended (job : Job Q A) (attempt : Attempt (Answer A))
  | result (call : Call Q) (result : Result (Answer A)) (live : Bool)

variable {Q A S : Type}

def corePolicy (policy : Lanes.Pool.Config) (cores : Nat) : Lanes.Pool.Config :=
  { max := max 1 policy.max, waiting_max := max 1 (policy.waiting_max / cores) }

def initialCallTodo (hasSource ordered : Bool) (handlerIds started_ms : Nat) (call : Call Q) :
    Todo Q A :=
  if !hasSource then (if ordered then .result call (.failed .unavailable) false else .start call 0)
  else if handlerIds = 0 && !ordered then .start call 0
  else .draw call { started_ms }

/-- Classify a `nextval` reply into a supply refill + `.start` or `.undrawn`. -/
def stepIdsReply (seq : Option Sql.Sequence) (ordered : Bool) (handlerIds maxPool : Nat)
    (reply : Reply) (supply : Ids.Supply) (call : Call Q) (rstate : CallFlow.RetryState) :
    Ids.Supply × Todo Q A :=
  match seq, reply with
  | some q, .rows r =>
    match Sql.Sequence.fetched r with
    | some first =>
      let used := if ordered then max 1 handlerIds else handlerIds
      (supply.refill maxPool first q.block used, .start call first)
    | none => (supply, .undrawn call rstate)
  | none, _
  | some _, .batchRows _
  | some _, .error _
  | some _, .committed
  | some _, .rolledBack
  | some _, .tooLarge
  | some _, .refused _
  | some _, .stale _
  | some _, .unknown => (supply, .undrawn call rstate)

def stageStopResult (stage : Stage (Answer A)) : Result (Answer A) :=
  match stage with
  | .commit _ => .unknown
  | .op .. | .text .. | .announce _ | .rollback _ => .failed .unavailable

/-- Collect unique in-flight call finishes on core stop across lines, waiting clients, retries, and
queued todos; also reports whether any prune work was dropped. -/
def collectStopFinishes (lines : List (Nat × LineOf Q A S))
    (clients : List (Nat × (Want Q A × Nat))) (retries : Array (Nat × Todo Q A))
    (todo : Array (Todo Q A)) : List (Call Q × Bool × Result (Answer A)) × Bool := Id.run do
  let mut seen : Std.HashSet Nat := {}
  let mut out : Array (Call Q × Bool × Result (Answer A)) := #[]
  let mut clearedPrune := false
  let add (seen : Std.HashSet Nat) (out : Array (Call Q × Bool × Result (Answer A)))
      (c : Call Q) (live : Bool) (res : Result (Answer A)) :=
    if seen.contains c.id then (seen, out)
    else (seen.insert c.id, out.push (c, live, res))
  let addTodo (seen : Std.HashSet Nat) (out : Array (Call Q × Bool × Result (Answer A)))
      (item : Todo Q A) :=
    match item with
    | .pool _ => (seen, out)
    | .start c _ | .draw c _ | .undrawn c _ => add seen out c false (.failed .unavailable)
    | .attempt job | .ended job _ => add seen out job.call job.live (.failed .unavailable)
    | .result c res live => add seen out c live res
  for (_, line) in lines do
    match line.use with
    | .idle => pure ()
    | .ids c _ _ =>
      let (s', o') := add seen out c false (.failed .unavailable); seen := s'; out := o'
    | .attempt job stage _ =>
      let (s', o') := add seen out job.call job.live (stageStopResult stage); seen := s'; out := o'
    | .prune _ => clearedPrune := true
  for (_, (want, _)) in clients do
    match want with
    | .ids c _ =>
      let (s', o') := add seen out c false (.failed .unavailable); seen := s'; out := o'
    | .attempt job _ _ =>
      let (s', o') := add seen out job.call job.live (.failed .unavailable); seen := s'; out := o'
    | .prune => clearedPrune := true
  for (_, item) in retries do
    let (s', o') := addTodo seen out item; seen := s'; out := o'
  for item in todo do
    let (s', o') := addTodo seen out item; seen := s'; out := o'
  return (out.toList, clearedPrune)

def filterRetriesForCancel (reqId : ReqId) (retries : Array (Nat × Todo Q A)) :
    Array (Nat × Todo Q A) :=
  retries.filter fun (_, item) =>
    match item with
    | .start c _ | .draw c _ | .undrawn c _ | .result c _ _ => c.id != reqId
    | .attempt job | .ended job _ => job.call.id != reqId
    | .pool _ => true

def clientsMatchingReq (reqId : ReqId) (clients : Std.HashMap Nat (Want Q A × Nat)) : List Nat :=
  clients.fold (init := []) fun acc client (want, _) =>
    let matchesReq := match want with
      | .ids c _ => c.id == reqId
      | .attempt job _ _ => job.call.id == reqId
      | .prune => false
    if matchesReq then client :: acc else acc

def activeLinesMatchingReq (reqId : ReqId) (lines : Std.HashMap Nat (LineOf Q A S)) :
    List (LineOf Q A S) :=
  lines.fold (init := []) fun acc _ line =>
    let matchesReq := match line.use with
      | .ids c _ _ => c.id == reqId
      | .attempt job _ _ => job.call.id == reqId
      | .idle | .prune _ => false
    if line.wire.opened && matchesReq then line :: acc else acc

def collectStaleCancels (now : Nat) (cancels : Std.HashMap UInt32 Wire.Cancel) : List UInt32 :=
  cancels.fold (init := []) fun acc sock c =>
    if c.timedOut now then sock :: acc else acc

def collectLateClients (now : Nat) (clients : Std.HashMap Nat (Want Q A × Nat)) : List Nat :=
  clients.fold (init := []) fun late client (_, until_ms) =>
    if until_ms ≤ now then client :: late else late

def collectSlowLines (cfg : Client.Config) (now : Nat)
    (lines : Std.HashMap Nat (LineOf Q A S)) : List Nat :=
  lines.fold (init := []) fun slow id line =>
    let allowed := Wire.allowedTimeoutMs cfg line.wire.opened
    let waits := !line.wire.opened || !(line.use matches .idle)
    if !line.wire.closed && waits && line.wire.since_ms + allowed ≤ now then id :: slow else slow

def nextRetryAt (retries : Array (Nat × Todo Q A)) : Option Nat :=
  retries.foldl (fun earliest retry => some (min (earliest.getD retry.1) retry.1)) none

end Core

end Lanes.Postgres.Typed
