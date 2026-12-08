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

/-! One attempt of a `DbM` transaction on a PostgreSQL connection (`Typed.DbMLiveStage`), which
the typed store's driver, `DbMCore` in `Lanes/Services/Postgres/IO/Core.lean`, runs. -/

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

/-- The next executable frontier of a `DbM` computation at a given `Moment`. -/
inductive DbFrontier (eff : Effect) (S E α : Type) [Tables S] where
  | done (res : Except E α)
  | needId (k : Int64 → DbM eff S E α)
  | batch (ops : List SqlOp) (resume : List SqlResult → Except String (DbM eff S E α))

/-- Collect the next independent SQL batch from a `DbM` tree, coalescing nested read-only `bothK`
branches up to `DbFrontier.batch_max` operations for 1-RTT extended-query pipelining while preserving
exact left-to-right `freshId` slot ordering and abort precedence. `bothK` is statically restricted
to `eff = .read`, and batching additionally checks that every op in both branches is read-only. -/
def DbFrontier.collect {eff : Effect} {S E α : Type} [Tables S] (m : Moment) :
    DbM eff S E α → DbFrontier eff S E α
  | .pure a => .done (.ok a)
  | .abort e => .done (.error e)
  | .moment k => collect m (k m)
  | .freshIdK _ k => .needId k
  | .read op k => .batch [op.sql] fun
      | [res] => (op.decode res).map k
      | _ => .error "unexpected SQL result count"
  | .write _ op k => .batch [op.sql] fun
      | [res] => (op.decode res).map k
      | _ => .error "unexpected SQL result count"
  | .bothK hr l r k =>
    match collect m l with
    | .done (.error e) => .done (.error e)
    | .done (.ok a) =>
      match collect m r with
      | .done (.error e) => .done (.error e)
      | .done (.ok b) => collect m (k (a, b))
      | .needId kr => .needId fun id => .bothK hr (.pure a) (kr id) k
      | .batch opsR resR => .batch opsR fun rs => (resR rs).map fun r' => .bothK hr (.pure a) r' k
    | .needId kl => .needId fun id => .bothK hr (kl id) r k
    | .batch opsL resL =>
      match collect m r with
      | .batch opsR resR =>
        if opsL.all (!·.writes) && opsR.all (!·.writes) && opsL.length + opsR.length ≤ DbFrontier.batch_max then
          .batch (opsL ++ opsR) fun rs => do
            let l' ← resL (rs.take opsL.length)
            let r' ← resR (rs.drop opsL.length)
            pure (.bothK hr l' r' k)
        else
          .batch opsL fun rs => (resL rs).map fun l' => .bothK hr l' r k
      | .done (.ok b) => .batch opsL fun rs => (resL rs).map fun l' => .bothK hr l' (.pure b) k
      | .done (.error _) | .needId _ =>
        .batch opsL fun rs => (resL rs).map fun l' => .bothK hr l' r k

/-- Two batches of reads side by side go out as one batch when together they are at most
`batch_max` operations. -/
theorem DbFrontier.collect_both_fits {eff : Effect} {S E α β γ : Type} [Tables S] (m : Moment)
    (hr : eff = .read) {l : DbM eff S E β} {r : DbM eff S E γ} (k : β × γ → DbM eff S E α)
    {opsL opsR : List SqlOp} {resL : List SqlResult → Except String (DbM eff S E β)}
    {resR : List SqlResult → Except String (DbM eff S E γ)}
    (hl : collect m l = .batch opsL resL) (hrt : collect m r = .batch opsR resR)
    (hreadsL : opsL.all (!·.writes) = true) (hreadsR : opsR.all (!·.writes) = true)
    (hfit : opsL.length + opsR.length ≤ batch_max) :
    ∃ resume, collect m (.bothK hr l r k) = .batch (opsL ++ opsR) resume := by
  simp only [collect, hl, hrt, hreadsL, hreadsR, Bool.and_self, decide_eq_true hfit, ite_true]
  exact ⟨_, rfl⟩

/-- Past `batch_max` operations together, the left batch goes out alone. -/
theorem DbFrontier.collect_both_over {eff : Effect} {S E α β γ : Type} [Tables S] (m : Moment)
    (hr : eff = .read) {l : DbM eff S E β} {r : DbM eff S E γ} (k : β × γ → DbM eff S E α)
    {opsL opsR : List SqlOp} {resL : List SqlResult → Except String (DbM eff S E β)}
    {resR : List SqlResult → Except String (DbM eff S E γ)}
    (hl : collect m l = .batch opsL resL) (hrt : collect m r = .batch opsR resR)
    (hover : batch_max < opsL.length + opsR.length) :
    ∃ resume, collect m (.bothK hr l r k) = .batch opsL resume := by
  simp only [collect, hl, hrt, decide_eq_false (Nat.not_le.mpr hover), Bool.and_false]
  exact ⟨_, rfl⟩

namespace Typed


/-! ## Live tracking (`watchQuery` + `lanes_announced` via `RETURNING`) -/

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
    | .get .. | .scan _ | .count _ | .exists_ _ | .aggregate ..
    | .insert .. | .upsert .. | .update .. | .patch _ _ _ true
    | .updateWhere _ _ _ true _ | .delete _ _ true | .deleteWhere _ _ true _ | .rawRead .. => o

/-- Map a `SqlResult` returned by `liveSqlOp liveTables orig` back to the shape `orig` expects. -/
private def projectLiveSqlResult (orig : SqlOp) (res : SqlResult) : SqlResult :=
  match orig, res with
  | .patch _ _ _ false, .row (some _) => .bool true
  | .patch _ _ _ false, .row none => .bool false
  | .delete _ _ false, .row (some _) => .bool true
  | .delete _ _ false, .row none => .bool false
  | .updateWhere _ _ _ false _, .rows rs => .count rs.length
  | .deleteWhere _ _ false _, .rows rs => .count rs.length
  | _, _ => res

/-- Fold a batch of `(origOp, execOp, result)` into `(projectedResults, newChanges, newSeen, newSpans)`. -/
@[no_expose] def foldSqlBatch (liveTables : List String) (trackChanges trackSpans : Bool)
    (seen : Option Seen) (ops : List (SqlOp × SqlOp × SqlResult)) :
    List SqlResult × List Change × Option Seen × List Span :=
  let (projsRev, csRev, seen', spRev) :=
    ops.foldl (init := ([], [], seen, [])) fun (ps, cs, sn, sps) (orig, execOp, res) =>
      let proj := projectLiveSqlResult orig res
      let old (t : Table) (key : Row) := sn.bind (·.change t key)
      let cs' := if trackChanges then (execOp.changes old res res.returned).reverse ++ cs else cs
      let sn' := sn.map (·.after execOp res res.returned)
      let sps' := if trackSpans then (SqlOp.spans liveTables orig).reverse ++ sps else sps
      (proj :: ps, cs', sn', sps')
  (projsRev.reverse, csRev.reverse, seen', spRev.reverse)

/-- Live-capable `DbM` attempt stage: supports both regular `QueryM`/`TxnM` (announcing writes
touching `liveTables` into `lanes_announced` before `COMMIT`) and `watchQuery` (capturing
`pg_current_snapshot()` at `BEGIN` and read `Span`s) with typed domain abort `E`. -/
inductive DbMLiveStage (eff : Effect) (S E α : Type) [Tables S] where
  | snapshot (t : DbM eff S E α)
  | single (orig execOp : SqlOp) (resume : List SqlResult → Except String (DbM eff S E α))
      (slot : Nat) (changed : List Change) (seen : Option Seen) (spans : List Span)
      (version : Option Version)
  | batch (ops : List (SqlOp × SqlOp)) (resume : List SqlResult → Except String (DbM eff S E α))
      (slot : Nat) (changed : List Change) (seen : Option Seen) (spans : List Span)
      (version : Option Version)
  | announce (a : α) (spans : List Span) (version : Option Version)
  | commit (a : α) (spans : List Span) (version : Option Version)
  | rollback (ended : Attempt E (α × Option Version × List Span))

namespace DbMLiveStage

inductive Step (eff : Effect) (S E α : Type) [Tables S] where
  | send (request : Request) (stage : DbMLiveStage eff S E α)
  | needId (slot : Nat) (k : Int64 → DbM eff S E α) (inTx : Bool)
      (changed : List Change) (seen : Option Seen) (spans : List Span) (version : Option Version)
  | done (attempt : Attempt E (α × Option Version × List Span))

def stageError {eff : Effect} {S E α : Type} [Tables S] :
    DbMLiveStage eff S E α → Attempt E (α × Option Version × List Span)
  | .commit .. => .unknown
  | .rollback ended => ended
  | .snapshot _ | .single .. | .batch .. | .announce .. => .dropped

def isCommit {eff : Effect} {S E α : Type} [Tables S] : DbMLiveStage eff S E α → Bool
  | .commit .. => true
  | .snapshot _ | .single .. | .batch .. | .announce .. | .rollback _ => false

def stopped {eff : Effect} {S E α : Type} [Tables S] (inTx : Bool)
    (ended : Attempt E (α × Option Version × List Span)) : Step eff S E α :=
  if !inTx then .done ended
  else match ended with
    | .dropped => .done .dropped
    | ended => .send .rollback (.rollback ended)

/-- Send `pairs` as one request, which opens the transaction at `iso` unless `inTx`. -/
def sendOps {eff : Effect} {S E α : Type} [Tables S] (iso : Isolation) (inTx : Bool)
    (pairs : List (SqlOp × SqlOp)) (resume : List SqlResult → Except String (DbM eff S E α))
    (slot : Nat) (changed : List Change) (seen : Option Seen) (spans : List Span)
    (version : Option Version) : Step eff S E α :=
  match pairs with
  | [] => stopped inTx (.error "")
  | [(orig, execOp)] =>
    let req := if inTx then .statement (Sql.sqlOpStatement execOp)
      else .beginThen iso (Sql.sqlOpStatement execOp)
    .send req (.single orig execOp resume slot changed seen spans version)
  | _ :: _ :: _ =>
    let req := .batch (if inTx then none else some iso) (pairs.map fun (_, e) => Sql.sqlOpStatement e)
    .send req (.batch pairs resume slot changed seen spans version)

def advance {eff : Effect} {S E α : Type} [Tables S] (iso : Isolation) (m : Moment)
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
  | .done (.error e) => stopped inTx (.aborted e)
  | .needId k => .needId slot k inTx changed seen spans version
  | .batch ops resume =>
    match ops.find? (!·.valid) with
    | some bad =>
      stopped inTx (.refused s!"a SQL operation on {bad.table.name} that the schema does not admit")
    | none =>
      sendOps iso inTx (ops.map fun o => (o, if trackChanges then liveSqlOp liveTables o else o))
        resume slot changed seen spans version

def begin {eff : Effect} {S E α : Type} [Tables S] (iso : Isolation) (m : Moment)
    (liveTables : List String) (t : DbM eff S E α) : Step eff S E α :=
  let trackChanges := iso == .serializable && !liveTables.isEmpty
  let seen : Option Seen := if trackChanges then some [] else none
  advance iso m liveTables trackChanges false 0 [] seen [] none t

def beginWatch {S E α : Type} [Tables S] (t : QueryM S E α) : Step .read S E α :=
  .send (.beginThen .serializableReadOnly Live.snapshot) (.snapshot t)

def next {eff : Effect} {S E α : Type} [Tables S] (iso : Isolation) (m : Moment)
    (liveTables : List String) (trackChanges trackSpans : Bool) :
    DbMLiveStage eff S E α → Reply → Step eff S E α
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
        foldSqlBatch liveTables trackChanges trackSpans seen [(orig, execOp, res)]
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
        foldSqlBatch liveTables trackChanges trackSpans seen zipped
      match resume projs with
      | .ok t' =>
        advance iso m liveTables trackChanges true slot (changed ++ newCs) seen' (spans ++ newSps) version t'
      | .error why => stopped true (.refused why)
    | .error ended => stopped true ended
  | .announce a spans version, reply =>
    match Stage.through (A := α × Option Version × List Span) reply with
    | .ok () => .send .commit (.commit a spans version)
    | .error ended => stopped true ended
  | .commit a spans version, reply =>
    .done (Sql.committed (a, version, spans) reply)
  | .rollback ended, _ => .done ended

/-- No stage waits for the `ROLLBACK` of an attempt that committed. -/
def Open {eff : Effect} {S E α : Type} [Tables S] : DbMLiveStage eff S E α → Prop
  | .rollback (.committed _) => False
  | _ => True

def Step.Open {eff : Effect} {S E α : Type} [Tables S] : Step eff S E α → Prop
  | .send _ stage => stage.Open
  | .needId .. | .done _ => True

/-- The request opens a transaction at `iso`. -/
def Begins (iso : Isolation) : Request → Prop
  | .beginThen i _ => i = iso
  | .batch i _ => i = some iso
  | .begin _ | .statement _ | .commit | .rollback => False

variable {eff : Effect} {S E α : Type} [Tables S]

theorem stopped_open {inTx : Bool} {ended : Attempt E (α × Option Version × List Span)}
    (h : ∀ v, ended ≠ .committed v) : (stopped (eff := eff) (S := S) inTx ended).Open := by
  unfold stopped
  split
  · trivial
  · cases ended <;> simp_all [Step.Open, Open]

theorem sendOps_open (iso : Isolation) (inTx : Bool) (pairs : List (SqlOp × SqlOp))
    (resume : List SqlResult → Except String (DbM eff S E α)) (slot : Nat) (changed : List Change)
    (seen : Option Seen) (spans : List Span) (version : Option Version) :
    (sendOps iso inTx pairs resume slot changed seen spans version).Open := by
  unfold sendOps
  split
  · exact stopped_open (by simp)
  · simp [Step.Open, Open]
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

/-- The first request of an attempt opens its transaction at `iso`. -/
theorem advance_begins {iso : Isolation} {m : Moment} {liveTables : List String}
    {trackChanges : Bool} {slot : Nat} {changed : List Change} {seen : Option Seen}
    {spans : List Span} {version : Option Version} {t : DbM eff S E α}
    {request : Request} {stage : DbMLiveStage eff S E α}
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

private theorem oneText_error {E A : Type} {r : Reply} {ended : Attempt E A}
    (h : Stage.oneText r = .error ended) : ∀ a, ended ≠ .committed a := by
  intro a
  simp only [Stage.oneText] at h
  split at h <;> cases h <;> simp

private theorem through_error {E A : Type} {r : Reply} {ended : Attempt E A}
    (h : Stage.through r = .error ended) : ∀ a, ended ≠ .committed a := by
  intro a
  simp only [Stage.through] at h
  split at h <;> cases h <;> simp

private theorem replySqlOp_error {E A : Type} {o : SqlOp} {r : Reply} {ended : Attempt E A}
    (h : Sql.replySqlOp o r = .error ended) : ∀ a, ended ≠ .committed a := by
  intro a
  simp only [Sql.replySqlOp] at h
  split at h
  · split at h
    · cases h
    · cases h; simp
  all_goals (cases h; simp)

private theorem replyBatch_error {E A : Type} {ops : List SqlOp} {r : Reply} {ended : Attempt E A}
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

theorem next_open (iso : Isolation) (m : Moment) (liveTables : List String)
    (trackChanges trackSpans : Bool) (stage : DbMLiveStage eff S E α) (reply : Reply) :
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
  | announce a spans version =>
    simp only [next]
    split
    · simp [Step.Open, Open]
    · next herr => exact stopped_open (through_error herr)
  | commit a spans version => simp [next, Step.Open]
  | rollback ended => simp [next, Step.Open]

/-- An attempt in a transaction ends committed only on reply `committed` to its `COMMIT`. -/
theorem next_committed {iso : Isolation} {m : Moment} {liveTables : List String}
    {trackChanges trackSpans : Bool} {stage : DbMLiveStage eff S E α} {reply : Reply}
    {v : α × Option Version × List Span} (hopen : stage.Open)
    (h : stage.next iso m liveTables trackChanges trackSpans reply = .done (.committed v)) :
    stage = .commit v.1 v.2.2 v.2.1 ∧ reply = .committed := by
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
  | announce a spans version =>
    simp only [next] at h
    split at h
    · simp at h
    · next herr => exact absurd h (stopped_ne_committed (through_error herr))
  | commit a spans version =>
    simp only [next, Step.done.injEq] at h
    cases reply with
    | committed =>
      simp only [Sql.committed, Attempt.committed.injEq] at h
      subst h
      exact ⟨rfl, rfl⟩
    | error fields =>
      simp only [Sql.committed] at h
      split at h
      · simp at h
      · split at h <;> simp at h
    | rows _ | batchRows _ | rolledBack | tooLarge | unknown | stale _ | refused _ =>
      simp [Sql.committed] at h
  | rollback ended =>
    simp only [next, Step.done.injEq] at h
    subst h
    exact absurd hopen (by simp [Open])

/-- A `COMMIT` that is answered `committed` ends the attempt committed. -/
theorem next_commit (iso : Isolation) (m : Moment) (liveTables : List String)
    (trackChanges trackSpans : Bool) (a : α) (spans : List Span) (version : Option Version) :
    (DbMLiveStage.commit (eff := eff) (S := S) (E := E) a spans version).next iso m liveTables
      trackChanges trackSpans .committed = .done (.committed (a, version, spans)) := rfl

end DbMLiveStage

end Typed

end Lanes.Postgres
