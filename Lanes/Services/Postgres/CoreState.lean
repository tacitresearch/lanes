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

def filterTodoForCancel (reqId : ReqId) (todo : Array (Todo Q A)) :
    Array (Todo Q A) :=
  todo.filter fun item =>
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

/-! ## Pure `DbM` live tracking (`watchQuery` + `lanes_announced` via `RETURNING`) -/

def simpleSqlCond : SqlCond → Option Cond
  | .eq v => some (.eq v)
  | .gt v => some (.gt v)
  | .ge v => some (.ge v)
  | .lt v => some (.lt v)
  | .le v => some (.le v)
  | .anyOf vs => some (.mem vs)
  | .ne _ | .isNull | .isNotNull | .like _ | .ilike _ => none

def simpleSqlWhere : SqlWhere → Option (List (Nat × Cond))
  | .true_ => some []
  | .atom n c => (simpleSqlCond c).map fun c' => [(n, c')]
  | .and a b => do return (← simpleSqlWhere a) ++ (← simpleSqlWhere b)
  | .or .. | .not _ => none

/-- Read footprint `Span`s covered by a `SqlOp`. Typed reads yield exact `.key`/`.range`/`.wholeTable`
spans; `.rawRead` invalidates every declared table (or `liveTables` if empty). -/
def sqlOpSpans (liveTables : List String) : SqlOp → List Span
  | .get t k | .getForUpdate t k _ => [.key t.name k]
  | .scan s | .count s =>
    match s.keyset, s.conds.mapM (fun (n, c) => (simpleSqlCond c).map (n, ·)), simpleSqlWhere s.where_ with
    | none, some cs1, some cs2 => [.range s.table.name (cs1 ++ cs2)]
    | some _, _, _ | none, none, _ | none, some _, none => [.wholeTable s.table.name]
  | .exists_ s | .aggregate s _ _ => [.wholeTable s.table.name]
  | .rawRead tables _ _ =>
    (if tables.isEmpty then liveTables else tables).map Span.wholeTable
  | .insert .. | .upsert .. | .update .. | .patch .. | .updateWhere ..
  | .delete .. | .deleteWhere .. => []

/-- Rewrite a write `SqlOp` on a live table to include `RETURNING` columns so exact row changes
are captured for `lanes_announced` without extra round-trips. -/
def liveSqlOp (liveTables : List String) (o : SqlOp) : SqlOp :=
  if liveTables.isEmpty then o
  else match o with
    | .patch t k sets false =>
      if liveTables.contains t.name then .patch t k sets true else o
    | .updateWhere t conds sets false extra =>
      if liveTables.contains t.name then .updateWhere t conds sets true extra else o
    | .delete t k false =>
      if liveTables.contains t.name then .delete t k true else o
    | .deleteWhere t conds false extra =>
      if liveTables.contains t.name then .deleteWhere t conds true extra else o
    | .get .. | .getForUpdate .. | .scan _ | .count _ | .exists_ _ | .aggregate ..
    | .insert .. | .upsert .. | .update .. | .patch _ _ _ true
    | .updateWhere _ _ _ true _ | .delete _ _ true | .deleteWhere _ _ true _ | .rawRead .. => o

/-- Map a `SqlResult` returned by `liveSqlOp liveTables orig` back to the shape `orig` expects. -/
def projectLiveSqlResult (orig : SqlOp) (res : SqlResult) : SqlResult :=
  match orig, res with
  | .patch _ _ _ false, .row (some _) => .bool true
  | .patch _ _ _ false, .row none => .bool false
  | .delete _ _ false, .row (some _) => .bool true
  | .delete _ _ false, .row none => .bool false
  | .updateWhere _ _ _ false _, .rows rs => .count rs.length
  | .deleteWhere _ _ false _, .rows rs => .count rs.length
  | _, _ => res

/-- Update transaction `Seen` row cache after a `SqlOp` executes under `SERIALIZABLE`. -/
def seenAfterSqlOp (s : Seen) (o : SqlOp) (res : SqlResult) : Seen :=
  match o, res with
  | .get t _, .row (some r) | .getForUpdate t _ _, .row (some r) =>
    (Seen.entry t r :: s).take Seen.seen_max
  | .scan sc, .rows rs =>
    (rs.map (Seen.entry sc.table) ++ s).take Seen.seen_max
  | .insert t r, .bool true | .upsert t r, .bool true
  | .update t r _, .bool true | .update t r _, .row (some _) =>
    (Seen.entry t r :: s).take Seen.seen_max
  | .patch t _ _ _, .row (some r) =>
    (Seen.entry t r :: s).take Seen.seen_max
  | .updateWhere t _ _ _ _, .rows rs =>
    (rs.map (Seen.entry t) ++ s).take Seen.seen_max
  | _, _ => s

/-- Exact `Change`s produced by one `SqlOp` and its (possibly `RETURNING`-enriched) `SqlResult`. -/
def sqlOpChanges (seen : Option Seen) (o : SqlOp) (res : SqlResult) : List Change :=
  let before (t : Table) (k : Row) : Change :=
    Change.before t (seen.bind (·.change t k)) k
  match o, res with
  | .insert t r, .bool true => [Change.ofRow t r]
  | .upsert t r, .bool true => [Change.ofRow t r, before t (t.keyOf r)]
  | .update t r _, .bool true | .update t r _, .row (some _) =>
    [Change.ofRow t r, before t (t.keyOf r)]
  | .patch t k _ _, .row (some r) => [Change.ofRow t r, before t k]
  | .patch t k _ _, .bool true => [before t k]
  | .updateWhere t _ _ _ _, .rows rs =>
    rs.flatMap fun r => [Change.ofRow t r, before t (t.keyOf r)]
  | .updateWhere t _ _ _ _, .count n =>
    if n > 0 then [{ table := t.name, cells := [] }] else []
  | .delete t k _, .row (some r) => [Change.ofRow t r, before t k]
  | .delete t k _, .bool true => [before t k]
  | .deleteWhere t _ _ _, .rows rs => rs.map (Change.ofRow t)
  | .deleteWhere t _ _ _, .count n =>
    if n > 0 then [{ table := t.name, cells := [] }] else []
  | _, _ => []

/-- Fold a batch of `(origOp, execOp, result)` into `(projectedResults, newChanges, newSeen, newSpans)`. -/
def foldSqlBatch (liveTables : List String) (trackChanges trackSpans : Bool)
    (seen : Option Seen) (ops : List (SqlOp × SqlOp × SqlResult)) :
    List SqlResult × List Change × Option Seen × List Span :=
  let (projsRev, csRev, seen', spRev) :=
    ops.foldl (init := ([], [], seen, [])) fun (ps, cs, sn, sps) (orig, execOp, res) =>
      let proj := projectLiveSqlResult orig res
      let cs' := if trackChanges then (sqlOpChanges sn execOp res).reverse ++ cs else cs
      let sn' := sn.map (seenAfterSqlOp · execOp res)
      let sps' := if trackSpans then (sqlOpSpans liveTables orig).reverse ++ sps else sps
      (proj :: ps, cs', sn', sps')
  (projsRev.reverse, csRev.reverse, seen', spRev.reverse)

/-- Live-capable `DbM` attempt stage: supports both regular `QueryME`/`TxnME` (announcing writes
touching `liveTables` into `lanes_announced` before `COMMIT`) and `watchQuery` (capturing
`pg_current_snapshot()` at `BEGIN` and read `Span`s) with typed domain abort `E`. -/
inductive DbMLiveStage (eff : Effect) (S E α : Type) where
  | snapshot (t : DbM eff S E α)
  | single (orig execOp : SqlOp) (resume : List SqlResult → Except String (DbM eff S E α))
      (slot : Nat) (changed : List Change) (seen : Option Seen) (spans : List Span)
      (version : Option Version)
  | batch (ops : List (SqlOp × SqlOp)) (resume : List SqlResult → Except String (DbM eff S E α))
      (slot : Nat) (changed : List Change) (seen : Option Seen) (spans : List Span)
      (version : Option Version)
  | announce (a : α) (spans : List Span) (version : Option Version)
  | commit (a : α) (spans : List Span) (version : Option Version)
  | rollback (ended : TypedAttempt E (α × Option Version × List Span))

namespace DbMLiveStage

inductive Step (eff : Effect) (S E α : Type) where
  | send (request : Request) (stage : DbMLiveStage eff S E α)
  | needId (slot : Nat) (k : Int64 → DbM eff S E α) (inTx : Bool)
      (changed : List Change) (seen : Option Seen) (spans : List Span) (version : Option Version)
  | done (attempt : TypedAttempt E (α × Option Version × List Span))

def stageError {eff : Effect} {S E α : Type} :
    DbMLiveStage eff S E α → TypedAttempt E (α × Option Version × List Span)
  | .commit .. => .unknown
  | .rollback ended => ended
  | .snapshot _ | .single .. | .batch .. | .announce .. => .dropped

def isCommit {eff : Effect} {S E α : Type} : DbMLiveStage eff S E α → Bool
  | .commit .. => true
  | .snapshot _ | .single .. | .batch .. | .announce .. | .rollback _ => false

def stopped {eff : Effect} {S E α : Type} (inTx : Bool)
    (ended : TypedAttempt E (α × Option Version × List Span)) : Step eff S E α :=
  if !inTx then .done ended
  else match ended with
    | .dropped => .done .dropped
    | ended => .send .rollback (.rollback ended)

def advance {eff : Effect} {S E α : Type} (iso : Isolation) (m : Moment)
    (liveTables : List String) (trackChanges : Bool) (inTx : Bool) (slot : Nat)
    (changed : List Change) (seen : Option Seen) (spans : List Span) (version : Option Version)
    (t : DbM eff S E α) : Step eff S E α :=
  match DbFrontier.collect m t with
  | .done (.ok a) =>
    if !inTx then .done (.committed (a, version, spans))
    else
      match if trackChanges then Live.announcement liveTables changed else none with
      | some stmt => .send (.statement stmt) (.announce a spans version)
      | none => .send .commit (.commit a spans version)
  | .done (.error e) => stopped inTx (.abortedE e)
  | .needId k => .needId slot k inTx changed seen spans version
  | .batch ops resume =>
    match ops.find? (!·.valid) with
    | some bad =>
      stopped inTx (.aborted s!"a SQL operation on {bad.table.name} that the schema does not admit")
    | none =>
      let pairs := ops.map fun o => (o, if trackChanges then liveSqlOp liveTables o else o)
      match pairs with
      | [] => stopped inTx (.error "")
      | [(orig, execOp)] =>
        let req := if inTx then .statement (Sql.sqlOpStatement execOp)
          else .beginThen iso (Sql.sqlOpStatement execOp)
        .send req (.single orig execOp resume slot changed seen spans version)
      | _ :: _ :: _ =>
        let req := .batch (if inTx then none else some iso) (pairs.map fun (_, e) => Sql.sqlOpStatement e)
        .send req (.batch pairs resume slot changed seen spans version)

def begin {eff : Effect} {S E α : Type} (iso : Isolation) (m : Moment)
    (liveTables : List String) (t : DbM eff S E α) : Step eff S E α :=
  let trackChanges := iso == .serializable && !liveTables.isEmpty
  let seen : Option Seen := if trackChanges then some [] else none
  advance iso m liveTables trackChanges false 0 [] seen [] none t

def beginWatch {S E α : Type} (t : QueryME S E α) : Step .read S E α :=
  .send (.beginThen .serializableReadOnly Live.snapshot) (.snapshot t)

def next {eff : Effect} {S E α : Type} (iso : Isolation) (m : Moment)
    (liveTables : List String) (trackChanges trackSpans : Bool) :
    DbMLiveStage eff S E α → Reply → Step eff S E α
  | .snapshot t, reply =>
    match Stage.oneText (A := α × Option Version × List Span) reply with
    | .ok snap =>
      match Http.Live.version? snap with
      | some ver => advance iso m liveTables false true 0 [] none [] (some ver) t
      | none => stopped true (.aborted s!"the snapshot {snap} does not read")
    | .error ended => stopped true (TypedAttempt.ofAttempt ended)
  | .single orig execOp resume slot changed seen spans version, reply =>
    match Sql.replySqlOp (A := α × Option Version × List Span) execOp reply with
    | .ok res =>
      let (projs, newCs, seen', newSps) :=
        foldSqlBatch liveTables trackChanges trackSpans seen [(orig, execOp, res)]
      match resume projs with
      | .ok t' =>
        advance iso m liveTables trackChanges true slot (changed ++ newCs) seen' (spans ++ newSps) version t'
      | .error why => stopped true (.aborted why)
    | .error ended => stopped true (TypedAttempt.ofAttempt ended)
  | .batch pairs resume slot changed seen spans version, reply =>
    match Sql.replyBatch (A := α × Option Version × List Span) (pairs.map (·.2)) reply with
    | .ok ress =>
      let zipped := (pairs.zip ress).map fun ((orig, execOp), res) => (orig, execOp, res)
      let (projs, newCs, seen', newSps) :=
        foldSqlBatch liveTables trackChanges trackSpans seen zipped
      match resume projs with
      | .ok t' =>
        advance iso m liveTables trackChanges true slot (changed ++ newCs) seen' (spans ++ newSps) version t'
      | .error why => stopped true (.aborted why)
    | .error ended => stopped true (TypedAttempt.ofAttempt ended)
  | .announce a spans version, reply =>
    match Stage.through (A := α × Option Version × List Span) reply with
    | .ok () => .send .commit (.commit a spans version)
    | .error ended => stopped true (TypedAttempt.ofAttempt ended)
  | .commit a spans version, reply =>
    .done (TypedAttempt.ofAttempt (Sql.committed (a, version, spans) reply))
  | .rollback ended, _ => .done ended

end DbMLiveStage

/-! ## Type-erased on-loop `DbMCore` state (`Type 0` so one core drives polymorphic `QueryM`/`TxnM`) -/

namespace DbMCore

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
