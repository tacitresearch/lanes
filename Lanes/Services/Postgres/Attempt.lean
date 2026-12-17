/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Services.Postgres.Sql
public import Lanes.Services.Postgres.Live
public import Lanes.Db.Footprint
public import Lanes.Db.DbM
public import Lanes.Db.Version
public import Lanes.Db.LiveCodec

/-! One attempt of a `DbM` transaction on a PostgreSQL connection (`Postgres.LiveStage`), which
the typed store's driver, `Postgres.Core` in `Lanes/Services/Postgres/IO/Core.lean`, runs. -/

@[expose] public section

namespace Lanes.Postgres

open Lanes.Db

namespace Stage

variable {E A : Type}

/-- The one text of a reply, or how the attempt ends. -/
def oneText (r : Reply) : Except (Attempt E A) String :=
  match Sql.classify r with
  | .rows { rows := [[some v]], .. } => .ok v
  | .rows _ => .error (.error "not one text")
  | .conflict => .error .conflict
  | .dropped => .error .dropped
  | .error code => .error (.error code)

/-- Whether the statement before `COMMIT` went through, or how the attempt ends. -/
def through (r : Reply) : Except (Attempt E A) Unit :=
  match Sql.classify r with
  | .rows _ => .ok ()
  | .conflict => .error .conflict
  | .dropped => .error .dropped
  | .error code => .error (.error code)

end Stage

/-- Maximum independent SQL operations coalesced into one 1-RTT `Request.batch`. -/
def DbFrontier.batch_max : Nat := 16

/-- The next executable frontier of a `DbM` computation at a given `Moment`.
`finalBatch` marks a terminal batch whose continuation performs no further SQL steps, no `freshId`
draws, and no domain aborts, enabling both write pipelining in `DbM.both` and 1-RTT tail `COMMIT`
coalescing. -/
inductive DbFrontier (eff : Effect) (S E α : Type) [DbState S] where
  | done (res : Except E α)
  | needId (k : Int64 → DbM eff S E α)
  | batch (ops : List Sql.Op) (resume : List Sql.Result → Except String (DbM eff S E α))
  | finalBatch (ops : List Sql.Op) (finish : List Sql.Result → Except String α)

/-- Collect the next independent SQL batch from a `DbM` tree, coalescing nested `bothK`/`bothPure`
branches up to `DbFrontier.batch_max` operations for 1-RTT extended-query pipelining while
preserving exact left-to-right semantics, `freshId` slot ordering, and abort precedence:
- when the left branch is a terminal batch (`finalBatch`), its SQL runs completely before the right
  branch, so reads and writes in both branches coalesce in wire order;
- when the left branch is a multi-step `batch` in `QueryM` (`eff = .read`), neither branch can
  write, so read batches coalesce across multi-step queries too. -/
def DbFrontier.collect {eff : Effect} {S E α : Type} [DbState S] (m : Moment) :
    DbM eff S E α → DbFrontier eff S E α
  | .pure a => .done (.ok a)
  | .abort e => .done (.error e)
  | .moment k => collect m (k m)
  | .freshIdK _ k => .needId k
  | .read op k => .batch [op.sql] fun
      | [res] => (op.decode res).map k
      | _ => .error "unexpected SQL result count"
  | .readPure op f => .finalBatch [op.sql] fun
      | [res] => (op.decode res).map f
      | _ => .error "unexpected SQL result count"
  | .write _ op k => .batch [op.sql] fun
      | [res] => (op.decode res).map k
      | _ => .error "unexpected SQL result count"
  | .writePure _ op f => .finalBatch [op.sql] fun
      | [res] => (op.decode res).map f
      | _ => .error "unexpected SQL result count"
  | .bothK l r k =>
    match collect m l with
    | .done (.error e) => .done (.error e)
    | .done (.ok a) =>
      match collect m r with
      | .done (.error e) => .done (.error e)
      | .done (.ok b) => collect m (k (a, b))
      | .needId kr => .needId fun id => .bothK (.pure a) (kr id) k
      | .batch opsR resR => .batch opsR fun rs => (resR rs).map fun r' => .bothK (.pure a) r' k
      | .finalBatch opsR finR => .batch opsR fun rs => (finR rs).map fun b => k (a, b)
    | .needId kl => .needId fun id => .bothK (kl id) r k
    | .finalBatch opsL finL =>
      match collect m r with
      | .finalBatch opsR finR =>
        if opsL.length + opsR.length ≤ DbFrontier.batch_max then
          .batch (opsL ++ opsR) fun rs =>
            match finL (rs.take opsL.length), finR (rs.drop opsL.length) with
            | .ok a, .ok b => .ok (k (a, b))
            | .error e, _ | _, .error e => .error e
        else
          .batch opsL fun rs => (finL rs).map fun a => .bothK (.pure a) r k
      | .batch opsR resR =>
        if opsL.length + opsR.length ≤ DbFrontier.batch_max then
          .batch (opsL ++ opsR) fun rs =>
            match finL (rs.take opsL.length), resR (rs.drop opsL.length) with
            | .ok a, .ok r' => .ok (.bothK (.pure a) r' k)
            | .error e, _ | _, .error e => .error e
        else
          .batch opsL fun rs => (finL rs).map fun a => .bothK (.pure a) r k
      | .done (.ok b) => .batch opsL fun rs => (finL rs).map fun a => k (a, b)
      | .done (.error _) | .needId _ =>
        .batch opsL fun rs => (finL rs).map fun a => .bothK (.pure a) r k
    | .batch opsL resL =>
      match collect m r with
      | .batch opsR resR =>
        if eff == .read && opsL.length + opsR.length ≤ DbFrontier.batch_max then
          .batch (opsL ++ opsR) fun rs =>
            match resL (rs.take opsL.length), resR (rs.drop opsL.length) with
            | .ok l', .ok r' => .ok (.bothK l' r' k)
            | .error e, _ | _, .error e => .error e
        else
          .batch opsL fun rs => (resL rs).map fun l' => .bothK l' r k
      | .finalBatch opsR finR =>
        if eff == .read && opsL.length + opsR.length ≤ DbFrontier.batch_max then
          .batch (opsL ++ opsR) fun rs =>
            match resL (rs.take opsL.length), finR (rs.drop opsL.length) with
            | .ok l', .ok b => .ok (.bothK l' (.pure b) k)
            | .error e, _ | _, .error e => .error e
        else
          .batch opsL fun rs => (resL rs).map fun l' => .bothK l' r k
      | .done (.ok b) => .batch opsL fun rs => (resL rs).map fun l' => .bothK l' (.pure b) k
      | .done (.error _) | .needId _ =>
        .batch opsL fun rs => (resL rs).map fun l' => .bothK l' r k
  | .bothPure l r f =>
    match collect m l with
    | .done (.error e) => .done (.error e)
    | .done (.ok a) =>
      match collect m r with
      | .done (.error e) => .done (.error e)
      | .done (.ok b) => .done (.ok (f (a, b)))
      | .needId kr => .needId fun id => .bothPure (.pure a) (kr id) f
      | .batch opsR resR => .batch opsR fun rs => (resR rs).map fun r' => .bothPure (.pure a) r' f
      | .finalBatch opsR finR => .finalBatch opsR fun rs => (finR rs).map fun b => f (a, b)
    | .needId kl => .needId fun id => .bothPure (kl id) r f
    | .finalBatch opsL finL =>
      match collect m r with
      | .finalBatch opsR finR =>
        if opsL.length + opsR.length ≤ DbFrontier.batch_max then
          .finalBatch (opsL ++ opsR) fun rs =>
            match finL (rs.take opsL.length), finR (rs.drop opsL.length) with
            | .ok a, .ok b => .ok (f (a, b))
            | .error e, _ | _, .error e => .error e
        else
          .batch opsL fun rs => (finL rs).map fun a => .bothPure (.pure a) r f
      | .batch opsR resR =>
        if opsL.length + opsR.length ≤ DbFrontier.batch_max then
          .batch (opsL ++ opsR) fun rs =>
            match finL (rs.take opsL.length), resR (rs.drop opsL.length) with
            | .ok a, .ok r' => .ok (.bothPure (.pure a) r' f)
            | .error e, _ | _, .error e => .error e
        else
          .batch opsL fun rs => (finL rs).map fun a => .bothPure (.pure a) r f
      | .done (.ok b) => .finalBatch opsL fun rs => (finL rs).map fun a => f (a, b)
      | .done (.error _) | .needId _ =>
        .batch opsL fun rs => (finL rs).map fun a => .bothPure (.pure a) r f
    | .batch opsL resL =>
      match collect m r with
      | .batch opsR resR =>
        if eff == .read && opsL.length + opsR.length ≤ DbFrontier.batch_max then
          .batch (opsL ++ opsR) fun rs =>
            match resL (rs.take opsL.length), resR (rs.drop opsL.length) with
            | .ok l', .ok r' => .ok (.bothPure l' r' f)
            | .error e, _ | _, .error e => .error e
        else
          .batch opsL fun rs => (resL rs).map fun l' => .bothPure l' r f
      | .finalBatch opsR finR =>
        if eff == .read && opsL.length + opsR.length ≤ DbFrontier.batch_max then
          .batch (opsL ++ opsR) fun rs =>
            match resL (rs.take opsL.length), finR (rs.drop opsL.length) with
            | .ok l', .ok b => .ok (.bothPure l' (.pure b) f)
            | .error e, _ | _, .error e => .error e
        else
          .batch opsL fun rs => (resL rs).map fun l' => .bothPure l' r f
      | .done (.ok b) => .batch opsL fun rs => (resL rs).map fun l' => .bothPure l' (.pure b) f
      | .done (.error _) | .needId _ =>
        .batch opsL fun rs => (resL rs).map fun l' => .bothPure l' r f

/-- Two terminal batches (reads or writes) side by side go out as one terminal batch when together
they are at most `batch_max` operations. -/
theorem DbFrontier.collect_both_fits {eff : Effect} {S E α β γ : Type} [DbState S] (m : Moment)
    {l : DbM eff S E β} {r : DbM eff S E γ} (f : β × γ → α)
    {opsL opsR : List Sql.Op} {finL : List Sql.Result → Except String β}
    {finR : List Sql.Result → Except String γ}
    (hl : collect m l = .finalBatch opsL finL) (hrt : collect m r = .finalBatch opsR finR)
    (hfit : opsL.length + opsR.length ≤ batch_max) :
    ∃ finish, collect m (.bothPure l r f) = .finalBatch (opsL ++ opsR) finish := by
  simp only [collect, hl, hrt, hfit, ↓reduceIte]
  exact ⟨_, rfl⟩

/-- Two terminal batches inside `bothK` (followed by a continuation) also coalesce into one batch
when together they are at most `batch_max` operations. -/
theorem DbFrontier.collect_bothK_final_fits {eff : Effect} {S E α β γ : Type} [DbState S]
    (m : Moment) {l : DbM eff S E β} {r : DbM eff S E γ} (k : β × γ → DbM eff S E α)
    {opsL opsR : List Sql.Op} {finL : List Sql.Result → Except String β}
    {finR : List Sql.Result → Except String γ}
    (hl : collect m l = .finalBatch opsL finL) (hrt : collect m r = .finalBatch opsR finR)
    (hfit : opsL.length + opsR.length ≤ batch_max) :
    ∃ resume, collect m (.bothK l r k) = .batch (opsL ++ opsR) resume := by
  simp only [collect, hl, hrt, hfit, ↓reduceIte]
  exact ⟨_, rfl⟩

/-- Past `batch_max` operations together, the left batch goes out alone. -/
theorem DbFrontier.collect_both_over {eff : Effect} {S E α β γ : Type} [DbState S] (m : Moment)
    {l : DbM eff S E β} {r : DbM eff S E γ} (f : β × γ → α)
    {opsL opsR : List Sql.Op} {finL : List Sql.Result → Except String β}
    {finR : List Sql.Result → Except String γ}
    (hl : collect m l = .finalBatch opsL finL) (hrt : collect m r = .finalBatch opsR finR)
    (hover : batch_max < opsL.length + opsR.length) :
    ∃ resume, collect m (.bothPure l r f) = .batch opsL resume := by
  simp only [collect, hl, hrt, Nat.not_le.mpr hover, ↓reduceIte]
  exact ⟨_, rfl⟩

/-! ## Live tracking (`watchQuery` + `lanes_announced` via `RETURNING`) -/

/-- Rewrite a write `Sql.Op` on a live table to include `RETURNING` columns so exact row changes
are captured for `lanes_announced` without extra round-trips. -/
def liveSqlOp (liveTables : List String) (o : Sql.Op) : Sql.Op :=
  if liveTables.isEmpty then o
  else match o with
    | .patch t k sets false =>
      if liveTables.contains t.name then .patch t k sets true else o
    | .updateWhere t sets false where_ =>
      if liveTables.contains t.name then .updateWhere t sets true where_ else o
    | .delete t k false =>
      if liveTables.contains t.name then .delete t k true else o
    | .deleteWhere t false where_ =>
      if liveTables.contains t.name then .deleteWhere t true where_ else o
    | .get .. | .scan _ | .count _ | .exists_ _
    | .scanFilter _ _ | .countFilter _ _ | .existsFilter _ _ | .aggregate .. | .countBy ..
    | .insert .. | .upsert .. | .update .. | .patch _ _ _ true
    | .updateWhere _ _ true _ | .delete _ _ true | .deleteWhere _ true _ => o

/-- Map a `Sql.Result` returned by `liveSqlOp liveTables orig` back to the shape `orig` expects. -/
private def projectLiveSqlResult (orig : Sql.Op) (res : Sql.Result) : Sql.Result :=
  match orig, res with
  | .patch _ _ _ false, .row (some _) => .bool true
  | .patch _ _ _ false, .row none => .bool false
  | .delete _ _ false, .row (some _) => .bool true
  | .delete _ _ false, .row none => .bool false
  | .updateWhere _ _ false _, .rows rs => .count rs.length
  | .deleteWhere _ false _, .rows rs => .count rs.length
  | _, _ => res

/-- Fold a batch of `(origOp, execOp, result)` into `(projectedResults, newChanges, newSeen, newSpans)`. -/
@[no_expose] def foldSqlBatch (trackChanges trackSpans : Bool)
    (seen : Option Seen) (ops : List (Sql.Op × Sql.Op × Sql.Result)) :
    List Sql.Result × List Change × Option Seen × List Span :=
  let (projsRev, csRev, seen', spRev) :=
    ops.foldl (init := ([], [], seen, [])) fun (ps, cs, sn, sps) (orig, execOp, res) =>
      let proj := projectLiveSqlResult orig res
      let old (t : Sql.Table) (key : Sql.Row) := sn.bind (·.change t key)
      let cs' := if trackChanges then (execOp.changes old res res.returned).reverse ++ cs else cs
      let sn' := sn.map (·.after execOp res res.returned)
      let sps' := if trackSpans then orig.spans.reverse ++ sps else sps
      (proj :: ps, cs', sn', sps')
  (projsRev.reverse, csRev.reverse, seen', spRev.reverse)

/-- Live-capable `DbM` attempt stage: supports both regular `QueryM`/`TxnM` (announcing writes
touching `liveTables` into `lanes_announced` coalesced with `COMMIT`, and coalescing tail `COMMIT`
onto terminal batches) and `watchQuery` (capturing `pg_current_snapshot()` at `BEGIN` and read
`Span`s) with typed domain abort `E`. -/
inductive LiveStage (eff : Effect) (S E α : Type) [DbState S] where
  | snapshot (t : DbM eff S E α)
  | single (orig execOp : Sql.Op) (resume : List Sql.Result → Except String (DbM eff S E α))
      (slot : Nat) (changed : List Change) (seen : Option Seen) (spans : List Span)
      (version : Option Version)
  | batch (ops : List (Sql.Op × Sql.Op)) (resume : List Sql.Result → Except String (DbM eff S E α))
      (slot : Nat) (changed : List Change) (seen : Option Seen) (spans : List Span)
      (version : Option Version)
  | batchCommit (ops : List (Sql.Op × Sql.Op)) (finish : List Sql.Result → Except String α)
      (spans : List Span) (version : Option Version)
  | announce (a : α) (spans : List Span) (version : Option Version)
  | commit (a : α) (spans : List Span) (version : Option Version)
  | rollback (ended : Attempt E (α × Option Version × List Span))

namespace LiveStage

inductive Step (eff : Effect) (S E α : Type) [DbState S] where
  | send (request : Request) (stage : LiveStage eff S E α)
  | needId (slot : Nat) (k : Int64 → DbM eff S E α) (inTx : Bool)
      (changed : List Change) (seen : Option Seen) (spans : List Span) (version : Option Version)
  | done (attempt : Attempt E (α × Option Version × List Span))

def stageError {eff : Effect} {S E α : Type} [DbState S] :
    LiveStage eff S E α → Attempt E (α × Option Version × List Span)
  | .commit .. | .batchCommit .. | .announce .. => .unknown
  | .rollback ended => ended
  | .snapshot _ | .single .. | .batch .. => .dropped

def isCommit {eff : Effect} {S E α : Type} [DbState S] : LiveStage eff S E α → Bool
  | .commit .. | .batchCommit .. | .announce .. => true
  | .snapshot _ | .single .. | .batch .. | .rollback _ => false

def stopped {eff : Effect} {S E α : Type} [DbState S] (inTx : Bool)
    (ended : Attempt E (α × Option Version × List Span)) : Step eff S E α :=
  if !inTx then .done ended
  else match ended with
    | .dropped => .done .dropped
    | ended => .send .rollback (.rollback ended)

/-- Send `pairs` as one request, which opens the transaction at `iso` unless `inTx`. -/
def sendOps {eff : Effect} {S E α : Type} [DbState S] (iso : Isolation) (inTx : Bool)
    (pairs : List (Sql.Op × Sql.Op)) (resume : List Sql.Result → Except String (DbM eff S E α))
    (slot : Nat) (changed : List Change) (seen : Option Seen) (spans : List Span)
    (version : Option Version) : Step eff S E α :=
  match pairs with
  | [] => stopped inTx (.error "")
  | [(orig, execOp)] =>
    let req := if inTx then .statement (Sql.sqlOpStatement execOp)
      else .beginThen iso (Sql.sqlOpStatement execOp)
    .send req (.single orig execOp resume slot changed seen spans version)
  | _ :: _ :: _ =>
    let req := .batch (if inTx then .continueTx else .begin iso) (pairs.map fun (_, e) => Sql.sqlOpStatement e)
    .send req (.batch pairs resume slot changed seen spans version)

/-- Send a terminal batch coalesced with `COMMIT` (and `BEGIN` if not yet `inTx`) in 1 RTT. -/
def sendFinalOps {eff : Effect} {S E α : Type} [DbState S] (iso : Isolation) (inTx : Bool)
    (pairs : List (Sql.Op × Sql.Op)) (finish : List Sql.Result → Except String α)
    (spans : List Span) (version : Option Version) : Step eff S E α :=
  match pairs with
  | [] => stopped inTx (.error "")
  | _ :: _ =>
    let req := .batch (if inTx then .commit else .beginCommit iso)
      (pairs.map fun (_, e) => Sql.sqlOpStatement e)
    .send req (.batchCommit pairs finish spans version)

def canCoalesceCommit (trackChanges : Bool) (liveTables : List String)
    (changed : List Change) (ops : List Sql.Op) : Bool :=
  !trackChanges || (changed.isEmpty && ops.all fun o => !o.writes || !liveTables.contains o.table.name)

def advance {eff : Effect} {S E α : Type} [DbState S] (iso : Isolation) (m : Moment)
    (liveTables : List String) (trackChanges : Bool) (inTx : Bool) (slot : Nat)
    (changed : List Change) (seen : Option Seen) (spans : List Span) (version : Option Version)
    (t : DbM eff S E α) : Step eff S E α :=
  match DbFrontier.collect m t with
  | .done (.ok a) =>
    if !inTx then .done (.committed (a, version, spans))
    else
      match if trackChanges then Live.announcement liveTables changed else none with
      | some stmt => .send (.batch .commit [stmt]) (.announce a spans version)
      | none => .send .commit (.commit a spans version)
  | .done (.error e) => stopped inTx (.aborted e)
  | .needId k => .needId slot k inTx changed seen spans version
  | .batch ops resume =>
    match ops.find? (!·.valid) with
    | some bad =>
      stopped inTx (.refused s!"a SQL operation on {bad.table.name} that the schema does not admit")
    | none =>
      sendOps iso inTx (ops.map fun o => (o, if trackChanges then liveSqlOp liveTables o else o))
        resume slot changed seen spans version
  | .finalBatch ops finish =>
    match ops.find? (!·.valid) with
    | some bad =>
      stopped inTx (.refused s!"a SQL operation on {bad.table.name} that the schema does not admit")
    | none =>
      let pairs := ops.map fun o => (o, if trackChanges then liveSqlOp liveTables o else o)
      if canCoalesceCommit trackChanges liveTables changed ops then
        sendFinalOps iso inTx pairs finish spans version
      else
        sendOps iso inTx pairs (fun rs => (finish rs).map DbM.pure) slot changed seen spans version

def begin {eff : Effect} {S E α : Type} [DbState S] (iso : Isolation) (m : Moment)
    (liveTables : List String) (t : DbM eff S E α) : Step eff S E α :=
  let trackChanges := iso == .serializable && !liveTables.isEmpty
  let seen : Option Seen := if trackChanges then some [] else none
  advance iso m liveTables trackChanges false 0 [] seen [] none t

def beginWatch {S E α : Type} [DbState S] (t : QueryM S E α) : Step .read S E α :=
  .send (.beginThen .serializableReadOnly Live.snapshot) (.snapshot t)

def next {eff : Effect} {S E α : Type} [DbState S] (iso : Isolation) (m : Moment)
    (liveTables : List String) (trackChanges trackSpans : Bool) :
    LiveStage eff S E α → Reply → Step eff S E α
  | .snapshot t, reply =>
    match Stage.oneText (A := α × Option Version × List Span) reply with
    | .ok snap =>
      match Db.Live.version? snap with
      | some ver => advance iso m liveTables false true 0 [] none [] (some ver) t
      | none => stopped true (.refused s!"the snapshot {snap} does not read")
    | .error ended => stopped true ended
  | .single orig execOp resume slot changed seen spans version, reply =>
    match Sql.replySqlOp (A := α × Option Version × List Span) execOp reply with
    | .ok res =>
      let (projs, newCs, seen', newSps) :=
        foldSqlBatch trackChanges trackSpans seen [(orig, execOp, res)]
      match resume projs with
      | .ok t' =>
        advance iso m liveTables trackChanges true slot (changed ++ newCs) seen' (spans ++ newSps) version t'
      | .error why => stopped true (.refused why)
    | .error ended => stopped true ended
  | .batch pairs resume slot changed seen spans version, reply =>
    match Sql.replyBatch (A := α × Option Version × List Span) (pairs.map (·.2)) reply with
    | .ok ress =>
      let zipped := (pairs.zip ress).map fun ((orig, execOp), res) => (orig, execOp, res)
      let (projs, newCs, seen', newSps) :=
        foldSqlBatch trackChanges trackSpans seen zipped
      match resume projs with
      | .ok t' =>
        advance iso m liveTables trackChanges true slot (changed ++ newCs) seen' (spans ++ newSps) version t'
      | .error why => stopped true (.refused why)
    | .error ended => stopped true ended
  | .batchCommit pairs finish spans version, reply =>
    match Sql.replyBatchCommitted (A := α × Option Version × List Span) (pairs.map (·.2)) reply with
    | .ok ress =>
      let zipped := (pairs.zip ress).map fun ((orig, execOp), res) => (orig, execOp, res)
      let (projs, _, _, newSps) := foldSqlBatch false trackSpans none zipped
      match finish projs with
      | .ok a => .done (.committed (a, version, spans ++ newSps))
      | .error _ => .done .unknown
    | .error .conflict => stopped true .conflict
    | .error (.error code) => stopped true (.error code)
    | .error ended => .done ended
  | .announce a spans version, reply =>
    match reply with
    | .batchCommitted [_] => .done (.committed (a, version, spans))
    | .error fields =>
      if Sql.retryable (Sql.sqlstate fields) then stopped true .conflict
      else if Sql.unavailable (Sql.sqlstate fields) then .done .unknown
      else stopped true (.error (Sql.sqlstate fields))
    | .refused .notReady | .refused .busy | .stale _ => .done .dropped
    | .refused .invalid => stopped true (.error "54000")
    | .unknown | .tooLarge | .rows _ | .batchRows _ | .batchCommitted _ | .committed | .rolledBack =>
      .done .unknown
  | .commit a spans version, reply =>
    .done (Sql.committed (a, version, spans) reply)
  | .rollback ended, _ => .done ended

/-- No stage waits for the `ROLLBACK` of an attempt that committed. -/
def Open {eff : Effect} {S E α : Type} [DbState S] : LiveStage eff S E α → Prop
  | .rollback (.committed _) => False
  | _ => True

def Step.Open {eff : Effect} {S E α : Type} [DbState S] : Step eff S E α → Prop
  | .send _ stage => stage.Open
  | .needId .. | .done _ => True

/-- The request opens a transaction at `iso`. -/
def Begins (iso : Isolation) : Request → Prop
  | .beginThen i _ => i = iso
  | .batch tx _ => tx.isolation? = some iso
  | .begin _ | .statement _ | .commit | .rollback => False

variable {eff : Effect} {S E α : Type} [DbState S]

theorem stopped_open {inTx : Bool} {ended : Attempt E (α × Option Version × List Span)}
    (h : ∀ v, ended ≠ .committed v) : (stopped (eff := eff) (S := S) inTx ended).Open := by
  unfold stopped
  split
  · trivial
  · cases ended <;> simp_all [Step.Open, Open]

theorem sendOps_open (iso : Isolation) (inTx : Bool) (pairs : List (Sql.Op × Sql.Op))
    (resume : List Sql.Result → Except String (DbM eff S E α)) (slot : Nat) (changed : List Change)
    (seen : Option Seen) (spans : List Span) (version : Option Version) :
    (sendOps iso inTx pairs resume slot changed seen spans version).Open := by
  unfold sendOps
  split
  · exact stopped_open (by simp)
  · simp [Step.Open, Open]
  · simp [Step.Open, Open]

theorem sendFinalOps_open (iso : Isolation) (inTx : Bool) (pairs : List (Sql.Op × Sql.Op))
    (finish : List Sql.Result → Except String α) (spans : List Span) (version : Option Version) :
    (sendFinalOps (eff := eff) (S := S) (E := E) iso inTx pairs finish spans version).Open := by
  unfold sendFinalOps
  split
  · exact stopped_open (by simp)
  · simp [Step.Open, Open]

theorem advance_open (iso : Isolation) (m : Moment) (liveTables : List String)
    (trackChanges inTx : Bool) (slot : Nat) (changed : List Change) (seen : Option Seen)
    (spans : List Span) (version : Option Version) (t : DbM eff S E α) :
    (advance iso m liveTables trackChanges inTx slot changed seen spans version t).Open := by
  unfold advance
  split
  · split
    · trivial
    · split <;> simp [Step.Open, Open]
  · exact stopped_open (by simp)
  · trivial
  · split
    · exact stopped_open (by simp)
    · exact sendOps_open ..
  · split
    · exact stopped_open (by simp)
    · dsimp only
      cases canCoalesceCommit trackChanges liveTables changed ‹List Sql.Op›
      · exact sendOps_open ..
      · exact sendFinalOps_open ..

private theorem stopped_ne_committed {ended : Attempt E (α × Option Version × List Span)}
    (h : ∀ v, ended ≠ .committed v) {v : α × Option Version × List Span} :
    stopped (eff := eff) (S := S) true ended ≠ .done (.committed v) := by
  cases ended <;> simp_all [stopped]

/-- Inside a transaction an attempt never ends committed without a reply: only one that sent
nothing ends committed by `advance`. -/
theorem advance_committed {iso : Isolation} {m : Moment} {liveTables : List String}
    {trackChanges inTx : Bool} {slot : Nat} {changed : List Change} {seen : Option Seen}
    {spans : List Span} {version : Option Version} {t : DbM eff S E α}
    {v : α × Option Version × List Span}
    (h : advance iso m liveTables trackChanges inTx slot changed seen spans version t
      = .done (.committed v)) : inTx = false := by
  cases inTx with
  | false => rfl
  | true =>
    exfalso
    revert h
    unfold advance
    split
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      split <;> simp
    · exact stopped_ne_committed (by simp)
    · simp
    · split
      · exact stopped_ne_committed (by simp)
      · unfold sendOps
        split
        · exact stopped_ne_committed (by simp)
        · simp
        · simp
    · split
      · exact stopped_ne_committed (by simp)
      · dsimp only
        cases canCoalesceCommit trackChanges liveTables changed ‹List Sql.Op›
        · simp only [Bool.false_eq_true, ↓reduceIte]
          unfold sendOps
          split
          · exact stopped_ne_committed (by simp)
          · simp
          · simp
        · simp only [↓reduceIte]
          unfold sendFinalOps
          split
          · exact stopped_ne_committed (by simp)
          · simp

/-- The first request of an attempt opens its transaction at `iso`. -/
theorem advance_begins {iso : Isolation} {m : Moment} {liveTables : List String}
    {trackChanges : Bool} {slot : Nat} {changed : List Change} {seen : Option Seen}
    {spans : List Span} {version : Option Version} {t : DbM eff S E α}
    {request : Request} {stage : LiveStage eff S E α}
    (h : advance iso m liveTables trackChanges false slot changed seen spans version t
      = .send request stage) : Begins iso request := by
  revert h
  unfold advance stopped
  split
  · simp
  · simp
  · simp
  · split
    · simp
    · unfold sendOps stopped
      split
      · simp
      · simp only [Bool.false_eq_true, ↓reduceIte, Step.send.injEq, and_imp]
        rintro rfl _
        rfl
      · simp only [Bool.false_eq_true, ↓reduceIte, Step.send.injEq, and_imp]
        rintro rfl _
        rfl
  · split
    · simp
    · dsimp only
      cases canCoalesceCommit trackChanges liveTables changed ‹List Sql.Op›
      · simp only [Bool.false_eq_true, ↓reduceIte]
        unfold sendOps stopped
        split
        · simp
        · simp only [Bool.false_eq_true, ↓reduceIte, Step.send.injEq, and_imp]
          rintro rfl _
          rfl
        · simp only [Bool.false_eq_true, ↓reduceIte, Step.send.injEq, and_imp]
          rintro rfl _
          rfl
      · simp only [↓reduceIte]
        unfold sendFinalOps stopped
        split
        · simp
        · simp only [Bool.false_eq_true, ↓reduceIte, Step.send.injEq, and_imp]
          rintro rfl _
          rfl

private theorem oneText_error {E A : Type} {r : Reply} {ended : Attempt E A}
    (h : Stage.oneText r = .error ended) : ∀ a, ended ≠ .committed a := by
  intro a
  simp only [Stage.oneText] at h
  split at h <;> cases h <;> simp

private theorem replySqlOp_error {E A : Type} {o : Sql.Op} {r : Reply} {ended : Attempt E A}
    (h : Sql.replySqlOp o r = .error ended) : ∀ a, ended ≠ .committed a := by
  intro a
  simp only [Sql.replySqlOp] at h
  split at h
  · split at h
    · cases h
    · cases h; simp
  all_goals (cases h; simp)

private theorem replyBatch_error {E A : Type} {ops : List Sql.Op} {r : Reply} {ended : Attempt E A}
    (h : Sql.replyBatch ops r = .error ended) : ∀ a, ended ≠ .committed a := by
  intro a
  simp only [Sql.replyBatch] at h
  split at h
  · split at h
    · cases h; simp
    · split at h
      · cases h
      · cases h; simp
  · split at h
    · cases h; simp
    · split at h <;> (cases h; simp)
  all_goals (cases h; simp)

private theorem replyBatchCommitted_error {E A : Type} {ops : List Sql.Op} {r : Reply}
    {ended : Attempt E A} (h : Sql.replyBatchCommitted ops r = .error ended) :
    ∀ a, ended ≠ .committed a := by
  intro a
  simp only [Sql.replyBatchCommitted] at h
  split at h
  · split at h
    · cases h; simp
    · split at h
      · cases h
      · cases h; simp
  · split at h
    · cases h; simp
    · split at h <;> (cases h; simp)
  all_goals (cases h; simp)

private theorem replyBatchCommitted_ok {E A : Type} {ops : List Sql.Op} {r : Reply}
    {ress : List Sql.Result} (h : Sql.replyBatchCommitted (E := E) (A := A) ops r = .ok ress) :
    ∃ rss, r = .batchCommitted rss := by
  cases r with
  | batchCommitted rss => exact ⟨rss, rfl⟩
  | error fields =>
    simp only [Sql.replyBatchCommitted] at h
    split at h
    · cases h
    · split at h <;> cases h
  | refused why => cases why <;> simp [Sql.replyBatchCommitted] at h
  | rows _ | batchRows _ | committed | rolledBack | tooLarge | stale _ | unknown =>
    simp [Sql.replyBatchCommitted] at h

theorem next_open (iso : Isolation) (m : Moment) (liveTables : List String)
    (trackChanges trackSpans : Bool) (stage : LiveStage eff S E α) (reply : Reply) :
    (stage.next iso m liveTables trackChanges trackSpans reply).Open := by
  cases stage with
  | snapshot t =>
    simp only [next]
    split
    · split
      · exact advance_open ..
      · exact stopped_open (by simp)
    · next herr => exact stopped_open (oneText_error herr)
  | single orig execOp resume slot changed seen spans version =>
    simp only [next]
    split
    · split
      · exact advance_open ..
      · exact stopped_open (by simp)
    · next herr => exact stopped_open (replySqlOp_error herr)
  | batch pairs resume slot changed seen spans version =>
    simp only [next]
    split
    · split
      · exact advance_open ..
      · exact stopped_open (by simp)
    · next herr => exact stopped_open (replyBatch_error herr)
  | batchCommit pairs finish spans version =>
    simp only [next]
    split
    · split <;> simp [Step.Open]
    · exact stopped_open (by simp)
    · exact stopped_open (by simp)
    · simp [Step.Open]
  | announce a spans version =>
    simp only [next]
    cases reply with
    | batchCommitted rss =>
      cases rss with
      | nil => simp [Step.Open]
      | cons _ rest => cases rest <;> simp [Step.Open]
    | error fields =>
      dsimp only
      split
      · exact stopped_open (by simp)
      · split
        · simp [Step.Open]
        · exact stopped_open (by simp)
    | refused why =>
      cases why with
      | invalid => exact stopped_open (by simp)
      | notReady | busy => simp [Step.Open]
    | stale _ | unknown | tooLarge | rows _ | batchRows _ | committed | rolledBack =>
      simp [Step.Open]
  | commit a spans version => simp [next, Step.Open]
  | rollback ended => simp [next, Step.Open]

/-- An attempt in a transaction ends committed only on a commit reply (`committed` to `COMMIT`,
or `batchCommitted` to a commit-coalesced batch / announcement). -/
theorem next_committed {iso : Isolation} {m : Moment} {liveTables : List String}
    {trackChanges trackSpans : Bool} {stage : LiveStage eff S E α} {reply : Reply}
    {v : α × Option Version × List Span} (hopen : stage.Open)
    (h : stage.next iso m liveTables trackChanges trackSpans reply = .done (.committed v)) :
    stage.isCommit = true ∧ (reply = .committed ∨ ∃ rss, reply = .batchCommitted rss) := by
  cases stage with
  | snapshot t =>
    simp only [next] at h
    split at h
    · split at h
      · exact absurd (advance_committed h) (by simp)
      · exact absurd h (stopped_ne_committed (by simp))
    · next herr => exact absurd h (stopped_ne_committed (oneText_error herr))
  | single orig execOp resume slot changed seen spans version =>
    simp only [next] at h
    split at h
    · split at h
      · exact absurd (advance_committed h) (by simp)
      · exact absurd h (stopped_ne_committed (by simp))
    · next herr => exact absurd h (stopped_ne_committed (replySqlOp_error herr))
  | batch pairs resume slot changed seen spans version =>
    simp only [next] at h
    split at h
    · split at h
      · exact absurd (advance_committed h) (by simp)
      · exact absurd h (stopped_ne_committed (by simp))
    · next herr => exact absurd h (stopped_ne_committed (replyBatch_error herr))
  | batchCommit pairs finish spans version =>
    simp only [next] at h
    split at h
    · next hok =>
      exact ⟨rfl, .inr (replyBatchCommitted_ok hok)⟩
    · exact absurd h (stopped_ne_committed (by simp))
    · exact absurd h (stopped_ne_committed (by simp))
    · next herr =>
      simp only [Step.done.injEq] at h
      exact absurd h (replyBatchCommitted_error herr v)
  | announce a spans version =>
    simp only [next] at h
    cases reply with
    | batchCommitted rss =>
      exact ⟨rfl, .inr ⟨rss, rfl⟩⟩
    | error fields =>
      dsimp only at h
      split at h
      · exact absurd h (stopped_ne_committed (by simp))
      · split at h
        · simp at h
        · exact absurd h (stopped_ne_committed (by simp))
    | refused why =>
      cases why with
      | invalid => exact absurd h (stopped_ne_committed (by simp))
      | notReady | busy => simp at h
    | stale _ | unknown | tooLarge | rows _ | batchRows _ | committed | rolledBack =>
      simp at h
  | commit a spans version =>
    simp only [next, Step.done.injEq] at h
    cases reply with
    | committed => exact ⟨rfl, .inl rfl⟩
    | error fields =>
      simp only [Sql.committed] at h
      split at h
      · simp at h
      · split at h <;> simp at h
    | rows _ | batchRows _ | batchCommitted _ | rolledBack | tooLarge | unknown | stale _ | refused _ =>
      simp [Sql.committed] at h
  | rollback ended =>
    simp only [next, Step.done.injEq] at h
    subst h
    exact absurd hopen (by simp [Open])

/-- A `COMMIT` that is answered `committed` ends the attempt committed. -/
theorem next_commit (iso : Isolation) (m : Moment) (liveTables : List String)
    (trackChanges trackSpans : Bool) (a : α) (spans : List Span) (version : Option Version) :
    (LiveStage.commit (eff := eff) (S := S) (E := E) a spans version).next iso m liveTables
      trackChanges trackSpans .committed = .done (.committed (a, version, spans)) := rfl

/-- A commit-coalesced final batch answered `batchCommitted` ends the attempt committed when
its result rows validate and decode via `Sql.replyBatchCommitted` and `finish` succeeds. -/
theorem next_batchCommit (iso : Isolation) (m : Moment) (liveTables : List String)
    (trackChanges trackSpans : Bool)
    (pairs : List (Sql.Op × Sql.Op)) (finish : List Sql.Result → Except String α)
    (spans : List Span) (version : Option Version) (rss : List Rows)
    {ress : List Sql.Result} {a : α}
    (hdec : Sql.replyBatchCommitted (E := E) (A := α × Option Version × List Span)
      (pairs.map (·.2)) (.batchCommitted rss) = .ok ress)
    (hfin :
      let zipped := (pairs.zip ress).map fun ((orig, execOp), res) => (orig, execOp, res)
      let (projs, _, _, _) := foldSqlBatch false trackSpans none zipped
      finish projs = .ok a) :
    let zipped := (pairs.zip ress).map fun ((orig, execOp), res) => (orig, execOp, res)
    let (_, _, _, newSps) := foldSqlBatch false trackSpans none zipped
    (LiveStage.batchCommit (eff := eff) (S := S) (E := E) pairs finish spans version).next iso m
      liveTables trackChanges trackSpans (.batchCommitted rss) =
      .done (.committed (a, version, spans ++ newSps)) := by
  simp only [next, hdec]
  dsimp only at hfin ⊢
  rw [hfin]

/-- A commit-coalesced announcement answered `batchCommitted [r]` (one result set for the
single `lanes_announced` insert) ends the attempt committed. -/
theorem next_announce_commit (iso : Isolation) (m : Moment) (liveTables : List String)
    (trackChanges trackSpans : Bool) (a : α) (spans : List Span) (version : Option Version)
    (r : Rows) :
    (LiveStage.announce (eff := eff) (S := S) (E := E) a spans version).next iso m liveTables
      trackChanges trackSpans (.batchCommitted [r]) = .done (.committed (a, version, spans)) := rfl

end LiveStage

end Lanes.Postgres
