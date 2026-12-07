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

/-! ## Typed `DbM` attempt (`DbMStage`) -/

/-- Eliminate `.bothK` structurally into sequential `DbM.bind` steps for local SQLite execution. -/
def flattenDbM {eff : Effect} {S E α : Type} [Tables S] : DbM eff S E α → DbM eff S E α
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
inductive DbMStage (eff : Effect) (S E A : Type) [Tables S] : Type 1 where
  | begun {β : Type} (sql : SqlOp) (decode : SqlResult → Except String β)
      (k : β → DbM eff S E A) (idIdx : Nat) (seen : Seen) (changes : List Change) (spans : List Span)
  | op {β : Type} (sql : SqlOp) (decode : SqlResult → Except String β)
      (k : β → DbM eff S E A) (idIdx : Nat) (seen : Seen) (changes : List Change) (spans : List Span)
  | commit (a : A) (changes : List Change) (spans : List Span)
  | rollback (ended : TypedAttempt E (A × List Change × List Span))
  | rollbackForIds

/-- Next action for a `DbM` attempt on a SQLite connection. -/
inductive DbMNext (eff : Effect) (S E A : Type) [Tables S] : Type 1 where
  | send (request : Request) (stage : DbMStage eff S E A)
  | needId (inTxn : Bool) (k : Int64 → DbM eff S E A) (idIdx : Nat)
      (seen : Seen) (changes : List Change) (spans : List Span)
  | needRefill
  | done (attempt : TypedAttempt E (A × List Change × List Span))

namespace DbMStage

variable {eff : Effect} {S E A : Type} [Tables S]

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

def refused : Sql.Verdict → Attempt (A × List Change × List Span)
  | .rows _ => .error ""
  | .conflict => .conflict
  | .dropped => .dropped
  | .error code => .error code

def next (query trackLive : Bool) (moment : Moment) :
    DbMStage eff S E A → Answer → DbMNext eff S E A
  | .begun sql decode k idIdx seen changes spans, answer =>
    match Sql.classify answer with
    | .rows _ =>
      .send (.statement (Sql.sqlOpStatement sql trackLive))
        (.op sql decode k idIdx seen changes spans)
    | verdict => .done (TypedAttempt.ofAttempt (refused verdict))
  | .op sql decode k idIdx seen changes spans, answer =>
    match Sql.replySqlOp sql trackLive answer with
    | .ok (res, retRows) =>
      match decode res with
      | .ok v =>
        let spans' := spans ++ SqlOp.spans [] sql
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
    · simp only [DbMNext.done.injEq, refused] at h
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
