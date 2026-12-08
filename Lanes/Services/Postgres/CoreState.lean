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
public import Lanes.Runtime.LoopPlace
public import Lanes.Db.LiveCodec

/-! Pure state types, retry decisions, deadline/cancel/stop planners, and schema DDL builders for
the typed `DbM` PostgreSQL driver (`Lanes/Services/Postgres/IO/Core.lean`). -/

@[expose] public section

namespace Lanes.Postgres.Typed

open Lanes.Db Lanes.Runtime

/-- The outcome of a call that ended with no answer to deliver, as its caller is told it. -/
def unanswered {E α : Type} : Outcome Empty Empty → Outcome E α
  | .ok a => nomatch a
  | .aborted e => nomatch e
  | .failed why => .failed why
  | .unknown why => .unknown why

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

/-! ## Each core's slice of the pool -/

/-- The connections of core `index` of `cores`: what `max` leaves after the runner's
`runner_max`, split evenly, rounded down, the first `(max - runner_max) % cores` cores one more
each. -/
def coreSlice (max runner_max cores index : Nat) : Nat :=
  (max - runner_max) / cores + if index < (max - runner_max) % cores then 1 else 0

/-- Why the pool's `max` cannot be split between the runner's `runner_max` and `cores` HTTP
cores with at least one connection each, if it cannot. -/
def sliceProblem (max runner_max cores : Nat) : Option String :=
  if runner_max = 0 then some "runner_max is 0: the database's runner needs a connection"
  else if max < runner_max + cores then
    some s!"Pool.Config.max is {max}: the runner's {runner_max} and one for each of {cores} cores \
      need {runner_max + cores}; raise max or lower ServerConfig.cores"
  else none

/-- A pool's `max` raised, if it must be, to the runner's `runner_max` and one for each of `cores`. -/
def fitMax (max runner_max cores : Nat) : Nat := Nat.max max (runner_max + cores)

theorem sliceProblem_fitMax {runner_max : Nat} (max cores : Nat) (h : runner_max ≠ 0) :
    sliceProblem (fitMax max runner_max cores) runner_max cores = none := by
  have : ¬ Nat.max max (runner_max + cores) < runner_max + cores := by
    simp only [Nat.max_def]; split <;> omega
  simp [sliceProblem, fitMax, h, this]

/-- The pool of core `index` of `cores`: its slice of `max`, and its share of `waiting_max`. -/
def corePool (policy : Lanes.Pool.Config) (runner_max cores index : Nat) : Lanes.Pool.Config :=
  { max := coreSlice policy.max runner_max cores index
    waiting_max := Nat.max 1 (policy.waiting_max / cores) }

/-- The pool of the database's runner: `runner_max` connections, and all of `waiting_max`. -/
def runnerPool (policy : Lanes.Pool.Config) (runner_max : Nat) : Lanes.Pool.Config :=
  { max := runner_max, waiting_max := policy.waiting_max }

private theorem sum_slices (q r : Nat) : ∀ k : Nat,
    ((List.range k).map fun i => q + if i < r then 1 else 0).sum = k * q + min k r
  | 0 => by simp
  | k + 1 => by
    rw [List.range_succ, List.map_append, List.sum_append, sum_slices q r k]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.succ_mul]
    split <;> omega

/-- The runner's connections and every core's add up to the pool's `max`. -/
theorem slices_sum (max runner_max cores : Nat) (hcores : 0 < cores) (hrunner : runner_max ≤ max) :
    runner_max + ((List.range cores).map (coreSlice max runner_max cores)).sum = max := by
  have h := sum_slices ((max - runner_max) / cores) ((max - runner_max) % cores) cores
  unfold coreSlice
  rw [h, Nat.min_eq_right (Nat.le_of_lt (Nat.mod_lt _ hcores)), Nat.div_add_mod]
  omega

/-- A pool that `sliceProblem` passes gives every core a connection. -/
theorem coreSlice_pos {max runner_max cores : Nat} (hcores : 0 < cores)
    (h : sliceProblem max runner_max cores = none) (index : Nat) :
    0 < coreSlice max runner_max cores index := by
  simp only [sliceProblem] at h
  split at h
  · cases h
  split at h
  · cases h
  have : 1 ≤ (max - runner_max) / cores := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  simp only [coreSlice]; omega

/-! ## Type-erased on-loop `DbMCore` state (`Type 0` so one core drives polymorphic `QueryM`/`TxnM`) -/

namespace DbMCore

def collectStaleCancels (now : Nat) (cancels : Std.HashMap UInt32 Wire.Cancel) : List UInt32 :=
  cancels.fold (init := []) fun acc sock c =>
    if c.timedOut now then sock :: acc else acc

/-- One type-erased step of an on-loop `DbM` attempt. Lives in `Type 0` so one `DbMCore` drives
any `QueryM S β`, `TxnM S R`, or `watchQuery` directly on the HTTP core's `Loop`. -/
inductive Step where
  | send (request : Request) (onReply : Reply → Step) (isCommit : Bool)
  | needId (slot : Nat) (onId : Int64 → Step) (inTx : Bool)
  | done (attempt : Attempt Unit Unit) (deliver : BaseIO Unit)

instance : Inhabited Step := ⟨.done .dropped (pure ())⟩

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

end DbMCore

end Lanes.Postgres.Typed
