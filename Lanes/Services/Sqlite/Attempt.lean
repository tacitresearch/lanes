/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Services.Sqlite.Sql
public import Lanes.Db.DbM
public import Lanes.Web.Http.Offload
public import Std.Data.HashMap

/-!
One attempt of a transaction on a connection, as a value: what it waits for, and what it does
with the answer. An attempt sends `BEGIN IMMEDIATE`, or `BEGIN DEFERRED` for a query
(`Stage.begin`), then a statement an operation, then `COMMIT`. One that does not commit after
its `BEGIN` was answered sends `ROLLBACK`, whatever ended it: SQLite keeps a transaction open
after an error, and after a `COMMIT` answered busy. On a core's loop an attempt runs off the
core's thread (`Offload`), and how it ended is `Offloaded.classify`'s.
-/

@[expose] public section

namespace Lanes.Sqlite

open Lanes.Db

/-- What an attempt sends. -/
inductive Request where
  /-- `BEGIN IMMEDIATE`, which takes the lock to write, or `BEGIN DEFERRED` for a query. -/
  | begin (query : Bool)
  | statement (s : Sql.Statement)
  | commit
  | rollback
  deriving Inhabited

def Request.sql : Request → String
  | .begin true => "BEGIN DEFERRED"
  | .begin false => "BEGIN IMMEDIATE"
  | .statement s => s.sql
  | .commit => "COMMIT"
  | .rollback => "ROLLBACK"

def Request.params : Request → Array Value
  | .statement s => s.params
  | _ => #[]

def Request.prepare : Request → Bool
  | .statement s => s.prepare
  | .begin _ | .commit | .rollback => true

/-- What an attempt waits for. -/
inductive Stage (A : Type) where
  /-- The answer to `BEGIN`, before the statement of `o`, which `k` takes. -/
  | begun (o : Op) (k : o.Ret → Txn A)
  /-- The answer to the statement of `o`, which `k` takes. -/
  | op (o : Op) (k : o.Ret → Txn A)
  /-- The answer to `COMMIT`, of a transaction that answered `a`. -/
  | commit (a : A)
  /-- The answer to `ROLLBACK`, of an attempt that ended so. -/
  | rollback (ended : Attempt A)

namespace Stage

variable {A : Type}

/-- What an attempt does next: send a request and wait at a stage, or end. -/
inductive Next (A : Type) where
  | send (request : Request) (stage : Stage A)
  | done (attempt : Attempt A)

/-- An attempt that did not commit, inside its transaction: it is rolled back. -/
def stopped (ended : Attempt A) : Next A := .send .rollback (.rollback ended)

/-- What is left of the transaction is sent an operation at a time, then `COMMIT`. -/
def advance : Txn A → Next A
  | .pure a => .send .commit (.commit a)
  | .abort why => stopped (.aborted why)
  | .op o k =>
    if o.valid then .send (.statement (Sql.statement o)) (.op o k)
    else stopped (.aborted s!"an operation on {o.table.name} that the schema does not admit")

/-- How an attempt ends when its `BEGIN` was not answered so: no transaction is open. -/
def refused : Sql.Verdict → Attempt A
  | .rows _ => .error ""
  | .conflict => .conflict
  | .dropped => .dropped
  | .error code => .error code

def next : Stage A → Answer → Next A
  | .begun o k, answer =>
    match Sql.classify answer with
    | .rows _ => .send (.statement (Sql.statement o)) (.op o k)
    | verdict => .done (refused verdict)
  | .op o k, answer =>
    match Sql.reply o answer with
    | .ok ret => advance (k ret)
    | .error ended => stopped ended
  | .commit a, answer =>
    match Sql.committed a answer with
    | .committed a => .done (.committed a)
    | ended => stopped ended
  | .rollback ended, _ => .done ended

/-- How an attempt of `t` begins: a transaction with no operation sends nothing. -/
def begin (query : Bool) (t : Txn A) : Next A :=
  match Sql.start t with
  | .done attempt => .done attempt
  | .first o k => .send (.begin query) (.begun o k)

/-- A stage a driver reaches: one that waits for `ROLLBACK` did not commit. -/
def Open : Stage A → Prop
  | .rollback (.committed _) => False
  | _ => True

/-- What `next` or `begin` gave is a stage a driver reaches. -/
def Next.Open : Next A → Prop
  | .send _ stage => stage.Open
  | .done _ => True

theorem stopped_open {ended : Attempt A} (h : ∀ a, ended ≠ .committed a) : (stopped ended).Open := by
  cases ended <;> simp_all [stopped, Next.Open, Open]

theorem advance_open (t : Txn A) : (advance t).Open := by
  cases t with
  | pure a => simp [advance, Next.Open, Open]
  | abort why => exact stopped_open (ended := .aborted why) (by simp)
  | op o k =>
    simp only [advance]
    split
    · simp [Next.Open, Open]
    · exact stopped_open (ended := .aborted _) (by simp)

theorem reply_error {o : Op} {r : Answer} {ended : Attempt A} (h : Sql.reply o r = .error ended) :
    ∀ a, ended ≠ .committed a := by
  intro a
  simp only [Sql.reply] at h
  split at h
  · split at h
    · cases h
    · cases h; simp
  all_goals (cases h; simp)

theorem next_open (stage : Stage A) (answer : Answer) : (stage.next answer).Open := by
  cases stage with
  | begun o k =>
    simp only [next]
    split <;> simp [Next.Open, Open]
  | op o k =>
    simp only [next]
    split
    · exact advance_open _
    · next h => exact stopped_open (reply_error h)
  | commit a =>
    simp only [next]
    split
    · simp [Next.Open]
    · next ended h => exact stopped_open (fun b => by intro he; exact h b he)
  | rollback ended => simp [next, Next.Open]

theorem begin_open (query : Bool) (t : Txn A) : (begin query t).Open := by
  simp only [begin]
  split <;> simp [Next.Open, Open]

/-- An attempt ends committed only by an answer of rows to its `COMMIT`. -/
theorem next_committed {stage : Stage A} {answer : Answer} {a : A} (hopen : stage.Open)
    (h : stage.next answer = .done (.committed a)) :
    stage = .commit a ∧ ∃ rows, answer = .rows rows := by
  cases stage with
  | begun o k =>
    simp only [next] at h
    split at h
    · cases h
    · simp only [Next.done.injEq, refused] at h
      split at h <;> cases h
  | op o k =>
    simp only [next] at h
    split at h
    · generalize k _ = t at h
      cases t with
      | pure b => simp [advance] at h
      | abort why => simp [advance, stopped] at h
      | op o' k' =>
        simp only [advance] at h
        split at h
        · simp at h
        · simp [stopped] at h
    · simp [stopped] at h
  | commit b =>
    simp only [next] at h
    split at h
    · next b' hc =>
      simp only [Next.done.injEq, Attempt.committed.injEq] at h
      subst h
      cases answer with
      | rows rows =>
        simp only [Sql.committed, Attempt.committed.injEq] at hc
        exact ⟨by rw [hc], rows, rfl⟩
      | error message code =>
        simp only [Sql.committed] at hc
        split at hc <;> cases hc
    · simp [stopped] at h
  | rollback ended =>
    simp only [next, Next.done.injEq] at h
    subst h
    exact absurd hopen (by simp [Open])

/-- An attempt that waits for the answer to `ROLLBACK` sends nothing after it. -/
theorem next_rollback (ended : Attempt A) (answer : Answer) :
    (Stage.rollback ended).next answer = .done ended := rfl

end Stage

/-- How an attempt run off a core's thread ended, by what the core was told of it and `ran`, what
it gave if it ran to its end. One whose deadline passed or whose server stopped may still run,
and commit. -/
def Offloaded.classify {A : Type} (ran : Attempt A) : Http.Offload.Told Unit → Attempt A
  | .done () => ran
  | .failed => .dropped
  | .expired => .unknown
  | .stopped => .unknown
  | .refused => .dropped

/-- An attempt run off the core ends committed only when it ran to its end and committed. -/
theorem Offloaded.classify_committed {A : Type} {ran : Attempt A} {told : Http.Offload.Told Unit}
    {a : A} (h : Offloaded.classify ran told = .committed a) : told = .done () ∧ ran = .committed a := by
  cases told <;> simp_all [Offloaded.classify]

/-- An attempt run off the core is tried again (`dropped`) only when it was refused, threw, or ran
to its end dropped: never while it may still run. -/
theorem Offloaded.classify_dropped {A : Type} {ran : Attempt A} {told : Http.Offload.Told Unit}
    (h : Offloaded.classify ran told = .dropped) :
    told = .refused ∨ told = .failed ∨ (told = .done () ∧ ran = .dropped) := by
  cases told <;> simp_all [Offloaded.classify]

/-- The statements a session keeps once `sql` is prepared: those it kept and `sql`, or `sql` alone
when `statements_max` are kept already. -/
def kept {β : Type} (statements_max : Nat) (m : Std.HashMap String β) (sql : String) (stmt : β) :
    Std.HashMap String β :=
  (if m.size < statements_max then m else {}).insert sql stmt

/-! ## Live-tracked legacy `Txn` attempt (`TrackedStage`) -/

/-- A legacy `Txn` attempt that tracks `Seen` and exact live `Change`s (using `RETURNING` on
`DELETE`). -/
inductive TrackedStage (A : Type) where
  | begun (o : Op) (k : o.Ret → Txn A)
  | op (o : Op) (k : o.Ret → Txn A) (seen : Seen) (changes : List Change)
  | commit (a : A) (changes : List Change)
  | rollback (ended : Attempt (A × List Change))

namespace TrackedStage

variable {A : Type}

inductive Next (A : Type) where
  | send (request : Request) (stage : TrackedStage A)
  | done (attempt : Attempt (A × List Change))

def stopped (ended : Attempt (A × List Change)) : Next A :=
  .send .rollback (.rollback ended)

def advance (seen : Seen) (changes : List Change) : Txn A → Next A
  | .pure a => .send .commit (.commit a changes)
  | .abort why => stopped (.aborted why)
  | .op o k =>
    if o.valid then .send (.statement (Sql.statementForLive o)) (.op o k seen changes)
    else stopped (.aborted s!"an operation on {o.table.name} that the schema does not admit")

def next : TrackedStage A → Answer → Next A
  | .begun o k, answer =>
    match Sql.classify answer with
    | .rows _ => .send (.statement (Sql.statementForLive o)) (.op o k [] [])
    | verdict => .done (Stage.refused verdict)
  | .op o k seen changes, answer =>
    match Sql.replyLive o answer with
    | .ok (ret, oldRows?) =>
      let changes' := changes ++ o.changesReturning oldRows? (seen.change o.table) ret
      let seen' := seen.after o ret
      advance seen' changes' (k ret)
    | .error ended => stopped ended
  | .commit a changes, answer =>
    match Sql.committed (a, changes) answer with
    | .committed p => .done (.committed p)
    | ended => stopped ended
  | .rollback ended, _ => .done ended

def begin (query : Bool) (t : Txn A) : Next A :=
  match Sql.start t with
  | .done (.committed a) => .done (.committed (a, []))
  | .done (.aborted why) => .done (.aborted why)
  | .done .conflict => .done .conflict
  | .done .dropped => .done .dropped
  | .done (.error code) => .done (.error code)
  | .done .unknown => .done .unknown
  | .first o k => .send (.begin query) (.begun o k)

def Open : TrackedStage A → Prop
  | .rollback (.committed _) => False
  | _ => True

def Next.Open : Next A → Prop
  | .send _ stage => stage.Open
  | .done _ => True

theorem stopped_open {ended : Attempt (A × List Change)} (h : ∀ p, ended ≠ .committed p) :
    (stopped ended).Open := by
  cases ended <;> simp_all [stopped, Next.Open, Open]

theorem advance_open (seen : Seen) (changes : List Change) (t : Txn A) :
    (advance seen changes t).Open := by
  cases t with
  | pure a => simp [advance, Next.Open, Open]
  | abort why => exact stopped_open (ended := .aborted why) (by simp)
  | op o k =>
    simp only [advance]
    split
    · simp [Next.Open, Open]
    · exact stopped_open (ended := .aborted _) (by simp)

theorem replyLive_error {o : Op} {r : Answer} {ended : Attempt (A × List Change)}
    (h : Sql.replyLive o r = .error ended) : ∀ p, ended ≠ .committed p := by
  intro p
  cases o with
  | delete t k =>
    simp only [Sql.replyLive] at h
    split at h
    · split at h
      · cases h
      · split at h
        · cases h
        · cases h; simp
      · cases h; simp
    all_goals (cases h; simp)
  | get _ _ | getForUpdate _ _ | scan _ | count _ | scanCols _ _
  | insert _ _ | update _ _ | upsert _ _ =>
    simp only [Sql.replyLive, Except.map] at h
    cases hr : Sql.reply _ r with
    | ok _ => rw [hr] at h; cases h
    | error e =>
      rw [hr] at h
      cases h
      exact Stage.reply_error hr p

theorem next_open (stage : TrackedStage A) (answer : Answer) : (stage.next answer).Open := by
  cases stage with
  | begun o k =>
    simp only [next]
    split <;> simp [Next.Open, Open]
  | op o k seen changes =>
    simp only [next]
    split
    · exact advance_open _ _ _
    · next h => exact stopped_open (replyLive_error h)
  | commit a changes =>
    simp only [next]
    split
    · simp [Next.Open]
    · next ended h => exact stopped_open (fun p => by intro he; exact h p he)
  | rollback ended => simp [next, Next.Open]

theorem begin_open (query : Bool) (t : Txn A) : (begin query t).Open := by
  simp only [begin]
  split <;> simp [Next.Open, Open]

theorem next_committed {stage : TrackedStage A} {answer : Answer} {p : A × List Change}
    (hopen : stage.Open) (h : stage.next answer = .done (.committed p)) :
    stage = .commit p.1 p.2 ∧ ∃ rows, answer = .rows rows := by
  cases stage with
  | begun o k =>
    simp only [next] at h
    split at h
    · cases h
    · simp only [Next.done.injEq, Stage.refused] at h
      split at h <;> cases h
  | op o k seen changes =>
    simp only [next] at h
    split at h
    · generalize k _ = t at h
      cases t with
      | pure b => simp [advance] at h
      | abort why => simp [advance, stopped] at h
      | op o' k' =>
        simp only [advance] at h
        split at h
        · simp at h
        · simp [stopped] at h
    · simp [stopped] at h
  | commit b cs =>
    simp only [next] at h
    split at h
    · next p' hc =>
      simp only [Next.done.injEq, Attempt.committed.injEq] at h
      subst h
      cases answer with
      | rows rows =>
        simp only [Sql.committed, Attempt.committed.injEq] at hc
        cases hc
        exact ⟨rfl, rows, rfl⟩
      | error message code =>
        simp only [Sql.committed] at hc
        split at hc <;> cases hc
    · simp [stopped] at h
  | rollback ended =>
    simp only [next, Next.done.injEq] at h
    subst h
    exact absurd hopen (by simp [Open])

end TrackedStage

/-! ## Typed `DbM` attempt (`DbMStage`) -/

/-- Eliminate `.bothK` structurally into sequential `DbM.bind` steps for local SQLite execution. -/
def flattenDbM {eff : Effect} {S E α : Type} : DbM eff S E α → DbM eff S E α
  | .pure a => .pure a
  | .abort e => .abort e
  | .moment k => .moment fun m => flattenDbM (k m)
  | .freshIdK hw k => .freshIdK hw fun id => flattenDbM (k id)
  | .read op k => .read op fun r => flattenDbM (k r)
  | .write hw op k => .write hw op fun r => flattenDbM (k r)
  | .bothK _ l r k =>
    (flattenDbM l).bind fun a => (flattenDbM r).bind fun b => flattenDbM (k (a, b))

/-- Result of running a `DbM` attempt on a SQLite session. -/
inductive DbMOutcome (E A : Type) where
  | done (attempt : TypedAttempt E (A × List Change × List Span))
  | needRefill

/-- What a `DbM` attempt waits for on a SQLite connection. -/
inductive DbMStage (eff : Effect) (S E A : Type) : Type 1 where
  | begun {β : Type} (sql : SqlOp) (decode : SqlResult → Except String β)
      (k : β → DbM eff S E A) (idIdx : Nat) (seen : Seen) (changes : List Change) (spans : List Span)
  | op {β : Type} (sql : SqlOp) (decode : SqlResult → Except String β)
      (k : β → DbM eff S E A) (idIdx : Nat) (seen : Seen) (changes : List Change) (spans : List Span)
  | commit (a : A) (changes : List Change) (spans : List Span)
  | rollback (ended : TypedAttempt E (A × List Change × List Span))
  | rollbackForIds

/-- Next action for a `DbM` attempt on a SQLite connection. -/
inductive DbMNext (eff : Effect) (S E A : Type) : Type 1 where
  | send (request : Request) (stage : DbMStage eff S E A)
  | needId (inTxn : Bool) (k : Int64 → DbM eff S E A) (idIdx : Nat)
      (seen : Seen) (changes : List Change) (spans : List Span)
  | needRefill
  | done (attempt : TypedAttempt E (A × List Change × List Span))

namespace DbMStage

variable {eff : Effect} {S E A : Type}

def stopped (inTxn : Bool) (ended : TypedAttempt E (A × List Change × List Span)) :
    DbMNext eff S E A :=
  if inTxn then .send .rollback (.rollback ended) else .done ended

/-- Advance a flattened `DbM` (no `.bothK`) until the next SQL request, lazy `freshId`, or end. -/
def advance (query trackLive : Bool) (moment : Moment) (inTxn : Bool) (idIdx : Nat)
    (seen : Seen) (changes : List Change) (spans : List Span) :
    DbM eff S E A → DbMNext eff S E A
  | .pure a =>
    if inTxn then .send .commit (.commit a changes spans)
    else .done (.committed (a, changes, spans))
  | .abort e => stopped inTxn (.abortedE e)
  | .moment k => advance query trackLive moment inTxn idIdx seen changes spans (k moment)
  | .freshIdK _ k => .needId inTxn k idIdx seen changes spans
  | .read ro k =>
    if ro.sql.valid then
      if inTxn then
        .send (.statement (Sql.sqlOpStatement ro.sql trackLive))
          (.op ro.sql ro.decode k idIdx seen changes spans)
      else
        .send (.begin query) (.begun ro.sql ro.decode k idIdx seen changes spans)
    else
      stopped inTxn (.aborted s!"a SQL operation on {ro.sql.table.name} that the schema does not admit")
  | .write _ wo k =>
    if wo.sql.valid then
      if inTxn then
        .send (.statement (Sql.sqlOpStatement wo.sql trackLive))
          (.op wo.sql wo.decode k idIdx seen changes spans)
      else
        .send (.begin query) (.begun wo.sql wo.decode k idIdx seen changes spans)
    else
      stopped inTxn (.aborted s!"a SQL operation on {wo.sql.table.name} that the schema does not admit")
  | .bothK .. => stopped inTxn (.error "unflattened DbM.bothK")

/-- Begin a `DbM` attempt (flattening `.bothK` up front). -/
def begin (query trackLive : Bool) (moment : Moment) (t : DbM eff S E A) : DbMNext eff S E A :=
  advance query trackLive moment false 0 [] [] [] (flattenDbM t)

/-- Cancel an open transaction before refilling `lanes_ids` (or return `needRefill` directly if no
transaction is open yet). -/
def abortForIds (inTxn : Bool) : DbMNext eff S E A :=
  if inTxn then .send .rollback .rollbackForIds else .needRefill

def next (query trackLive : Bool) (moment : Moment) :
    DbMStage eff S E A → Answer → DbMNext eff S E A
  | .begun sql decode k idIdx seen changes spans, answer =>
    match Sql.classify answer with
    | .rows _ =>
      .send (.statement (Sql.sqlOpStatement sql trackLive))
        (.op sql decode k idIdx seen changes spans)
    | verdict => .done (TypedAttempt.ofAttempt (Stage.refused verdict))
  | .op sql decode k idIdx seen changes spans, answer =>
    match Sql.replySqlOp sql trackLive answer with
    | .ok (res, retRows) =>
      match decode res with
      | .ok v =>
        let spans' := spans ++ Sql.sqlOpSpans sql
        let changes' := if trackLive then changes ++ Sql.sqlOpChanges seen sql res retRows else changes
        let seen' := if trackLive then Sql.seenAfterSqlOp seen sql res retRows else seen
        advance query trackLive moment true idIdx seen' changes' spans' (k v)
      | .error why => stopped true (.aborted why)
    | .error ended => stopped true (TypedAttempt.ofAttempt ended)
  | .commit a changes spans, answer =>
    match Sql.committed (a, changes, spans) answer with
    | .committed p => .done (.committed p)
    | ended => stopped true (TypedAttempt.ofAttempt ended)
  | .rollback ended, _ => .done ended
  | .rollbackForIds, _ => .needRefill

def Open : DbMStage eff S E A → Prop
  | .rollback (.committed _) => False
  | _ => True

def NextOpen : DbMNext eff S E A → Prop
  | .send _ stage => stage.Open
  | .needId .. | .needRefill | .done _ => True

theorem stopped_open (inTxn : Bool) {ended : TypedAttempt E (A × List Change × List Span)}
    (h : ∀ p, ended ≠ .committed p) : NextOpen (stopped (eff := eff) (S := S) inTxn ended) := by
  cases inTxn <;> cases ended <;> simp_all [stopped, NextOpen, Open]

theorem advance_open (query trackLive : Bool) (moment : Moment) (inTxn : Bool) (idIdx : Nat)
    (seen : Seen) (changes : List Change) (spans : List Span) (t : DbM eff S E A) :
    NextOpen (advance query trackLive moment inTxn idIdx seen changes spans t) := by
  induction t with
  | pure a => cases inTxn <;> simp [advance, NextOpen, Open]
  | abort e => exact stopped_open inTxn (ended := .abortedE e) (by simp)
  | moment k ih => exact ih moment
  | freshIdK _ _ => simp [advance, NextOpen]
  | read ro k _ =>
    simp only [advance]
    split
    · cases inTxn <;> simp [NextOpen, Open]
    · exact stopped_open inTxn (ended := .aborted _) (by simp)
  | write _ wo k _ =>
    simp only [advance]
    split
    · cases inTxn <;> simp [NextOpen, Open]
    · exact stopped_open inTxn (ended := .aborted _) (by simp)
  | bothK _ _ _ _ _ _ _ => exact stopped_open inTxn (ended := .error _) (by simp)

theorem replySqlOp_error {o : SqlOp} {trackLive : Bool} {r : Answer}
    {ended : Attempt (A × List Change × List Span)}
    (h : Sql.replySqlOp o trackLive r = .error ended) : ∀ p, ended ≠ .committed p := by
  intro p
  simp only [Sql.replySqlOp] at h
  split at h
  · split at h
    · cases h
    · cases h; simp
  all_goals (cases h; simp)

private theorem ofAttempt_ne_committed {ended : Attempt (A × List Change × List Span)}
    (h : ∀ p, ended ≠ .committed p) :
    ∀ p, TypedAttempt.ofAttempt (E := E) ended ≠ .committed p := by
  intro p
  cases ended with
  | committed q => exact absurd rfl (h q)
  | aborted _ | conflict | dropped | unknown | error _ => simp [TypedAttempt.ofAttempt]

theorem next_open (query trackLive : Bool) (moment : Moment) (stage : DbMStage eff S E A)
    (answer : Answer) : NextOpen (stage.next query trackLive moment answer) := by
  cases stage with
  | begun _ _ _ _ _ _ _ =>
    simp only [next]
    split <;> simp [NextOpen, Open]
  | op _ _ _ _ _ _ _ =>
    simp only [next]
    split
    · split
      · exact advance_open ..
      · exact stopped_open true (ended := .aborted _) (by simp)
    · next h => exact stopped_open true (ofAttempt_ne_committed (replySqlOp_error h))
  | commit _ _ _ =>
    simp only [next]
    split
    · simp [NextOpen]
    · next ended h =>
      exact stopped_open true (ofAttempt_ne_committed (fun p => by intro he; exact h p he))
  | rollback _ => simp [next, NextOpen]
  | rollbackForIds => simp [next, NextOpen]

theorem begin_open (query trackLive : Bool) (moment : Moment) (t : DbM eff S E A) :
    NextOpen (begin query trackLive moment t) :=
  advance_open ..

theorem advance_inTxn_ne_committed (query trackLive : Bool) (moment : Moment)
    (t : DbM eff S E A) (idIdx : Nat) (seen : Seen) (cs : List Change) (sp : List Span)
    (p : A × List Change × List Span) :
    advance query trackLive moment true idIdx seen cs sp t ≠ .done (.committed p) := by
  induction t generalizing idIdx seen cs sp with
  | pure a => simp [advance]
  | abort e => simp [advance, stopped]
  | moment k ih => exact ih moment idIdx seen cs sp p
  | freshIdK _ _ _ => simp [advance]
  | read ro _ _ =>
    simp only [advance]
    split
    · simp
    · simp [stopped]
  | write _ wo _ _ =>
    simp only [advance]
    split
    · simp
    · simp [stopped]
  | bothK _ _ _ _ _ _ _ => simp [advance, stopped]

theorem next_committed {query trackLive : Bool} {moment : Moment} {stage : DbMStage eff S E A}
    {answer : Answer} {p : A × List Change × List Span} (hopen : stage.Open)
    (h : stage.next query trackLive moment answer = .done (.committed p)) :
    stage = .commit p.1 p.2.1 p.2.2 ∧ ∃ rows, answer = .rows rows := by
  cases stage with
  | begun _ _ _ _ _ _ _ =>
    simp only [next] at h
    split at h
    · cases h
    · simp only [DbMNext.done.injEq, Stage.refused] at h
      split at h <;> simp [TypedAttempt.ofAttempt] at h
  | op _ _ _ _ _ _ _ =>
    simp only [next] at h
    split at h
    · split at h
      · exact False.elim (advance_inTxn_ne_committed _ _ _ _ _ _ _ _ _ h)
      · simp [stopped] at h
    · simp [stopped] at h
  | commit b cs sp =>
    simp only [next] at h
    split at h
    · next p' hc =>
      simp only [DbMNext.done.injEq, TypedAttempt.committed.injEq] at h
      subst h
      cases answer with
      | rows rows =>
        simp only [Sql.committed, Attempt.committed.injEq] at hc
        cases hc
        exact ⟨rfl, rows, rfl⟩
      | error message code =>
        simp only [Sql.committed] at hc
        split at hc <;> cases hc
    · simp [stopped] at h
  | rollback ended =>
    simp only [next, DbMNext.done.injEq] at h
    subst h
    exact absurd hopen (by simp [Open])
  | rollbackForIds => simp [next] at h

end DbMStage

end Lanes.Sqlite
