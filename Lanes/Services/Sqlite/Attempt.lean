/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Services.Sqlite.Sql
public import Lanes.Db.DbM
public import Lanes.Db.Backend
public import Std.Data.HashMap

/-!
One attempt of a transaction on a connection, as a value: what it waits for, and what it does
with the answer. An attempt sends `BEGIN IMMEDIATE`, or `BEGIN DEFERRED` for a query
(`Stage.begin`), then a statement an operation, then `COMMIT`. One that does not commit after
its `BEGIN` was answered sends `ROLLBACK`, whatever ended it: SQLite keeps a transaction open
after an error, and after a `COMMIT` answered busy. On a core's loop an attempt runs off the
core's thread (`Offload`), and what the core answers is `Offloaded.classify`'s.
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

/-- The outcome of a call run off a core's thread (`Db.Offloaded.classify`). -/
abbrev Offloaded.classify {E A : Type} := @Lanes.Db.Offloaded.classify E A

/-- A call run off the core is answered committed only when it ran to its end and committed. -/
theorem Offloaded.classify_committed {E A : Type} {ran : Option (Outcome E A)}
    {told : Lanes.Runtime.Offload.Outcome Unit} {a : A} (h : Offloaded.classify ran told = .ok a) :
    told = .done () ∧ ran = some (.ok a) :=
  Lanes.Db.Offloaded.classify_committed h

/-- A call run off the core is answered failed, which says it did not take effect, only when it
was refused, threw, or ran to its end failed: never while it may still run. -/
theorem Offloaded.classify_failed {E A : Type} {ran : Option (Outcome E A)}
    {told : Lanes.Runtime.Offload.Outcome Unit} {why : Failure} (h : Offloaded.classify ran told = .failed why) :
    told = .refused ∨ told = .failed ∨ (told = .done () ∧ ran = some (.failed why)) :=
  Lanes.Db.Offloaded.classify_failed h

/-- The statements a session keeps once `sql` is prepared: those it kept and `sql`, or `sql` alone
when `statements_max` are kept already. -/
def kept {β : Type} (statements_max : Nat) (m : Std.HashMap String β) (sql : String) (stmt : β) :
    Std.HashMap String β :=
  (if m.size < statements_max then m else {}).insert sql stmt

/-! ## Typed `DbM` attempt (`Stage`) -/

/-- Eliminate `.bothK` / `.bothPure` structurally into sequential `DbM.bind` steps for local SQLite execution. -/
def flattenDbM {eff : Effect} {S E α : Type} [DbState S] : DbM eff S E α → DbM eff S E α
  | .pure a => .pure a
  | .abort e => .abort e
  | .moment k => .moment fun m => flattenDbM (k m)
  | .freshIdK hw k => .freshIdK hw fun id => flattenDbM (k id)
  | .read op k => .read op fun r => flattenDbM (k r)
  | .readPure op f => .read op fun r => .pure (f r)
  | .write hw op k => .write hw op fun r => flattenDbM (k r)
  | .writePure hw op f => .write hw op fun r => .pure (f r)
  | .bothK l r k =>
    (flattenDbM l).bind fun a => (flattenDbM r).bind fun b => flattenDbM (k (a, b))
  | .bothPure l r f =>
    (flattenDbM l).bind fun a => (flattenDbM r).bind fun b => .pure (f (a, b))

/-- Result of running a `DbM` attempt on a SQLite session. -/
inductive AttemptOutcome (E A : Type) where
  | done (attempt : Attempt E (A × List Change × List Span))
  | needRefill

/-- What a `DbM` attempt waits for on a SQLite connection. -/
inductive Stage (eff : Effect) (S E A : Type) [DbState S] : Type 1 where
  | begun {β : Type} (sql : Sql.Op) (decode : Sql.Result → Except String β)
      (k : β → DbM eff S E A) (idIdx : Nat) (seen : Seen) (changes : List Change) (spans : List Span)
  | op {β : Type} (sql : Sql.Op) (decode : Sql.Result → Except String β)
      (k : β → DbM eff S E A) (idIdx : Nat) (seen : Seen) (changes : List Change) (spans : List Span)
  | commit (a : A) (changes : List Change) (spans : List Span)
  | rollback (ended : Attempt E (A × List Change × List Span))
  | rollbackForIds

/-- Next action for a `DbM` attempt on a SQLite connection. -/
inductive Next (eff : Effect) (S E A : Type) [DbState S] : Type 1 where
  | send (request : Request) (stage : Stage eff S E A)
  | needId (inTxn : Bool) (k : Int64 → DbM eff S E A) (idIdx : Nat)
      (seen : Seen) (changes : List Change) (spans : List Span)
  | needRefill
  | done (attempt : Attempt E (A × List Change × List Span))

namespace Stage

variable {eff : Effect} {S E A : Type} [DbState S]

def stopped (inTxn : Bool) (ended : Attempt E (A × List Change × List Span)) :
    Next eff S E A :=
  if inTxn then .send .rollback (.rollback ended) else .done ended

/-- Advance a flattened `DbM` (no `.bothK`) until the next SQL request, lazy `freshId`, or end. -/
def advance (query trackLive : Bool) (moment : Moment) (inTxn : Bool) (idIdx : Nat)
    (seen : Seen) (changes : List Change) (spans : List Span) :
    DbM eff S E A → Next eff S E A
  | .pure a =>
    if inTxn then .send .commit (.commit a changes spans)
    else .done (.committed (a, changes, spans))
  | .abort e => stopped inTxn (.aborted e)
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
      stopped inTxn (.refused s!"a SQL operation on {ro.sql.table.name} that the schema does not admit")
  | .readPure ro f =>
    if ro.sql.valid then
      if inTxn then
        .send (.statement (Sql.sqlOpStatement ro.sql trackLive))
          (.op ro.sql ro.decode (fun r => .pure (f r)) idIdx seen changes spans)
      else
        .send (.begin query) (.begun ro.sql ro.decode (fun r => .pure (f r)) idIdx seen changes spans)
    else
      stopped inTxn (.refused s!"a SQL operation on {ro.sql.table.name} that the schema does not admit")
  | .write _ wo k =>
    if wo.sql.valid then
      if inTxn then
        .send (.statement (Sql.sqlOpStatement wo.sql trackLive))
          (.op wo.sql wo.decode k idIdx seen changes spans)
      else
        .send (.begin query) (.begun wo.sql wo.decode k idIdx seen changes spans)
    else
      stopped inTxn (.refused s!"a SQL operation on {wo.sql.table.name} that the schema does not admit")
  | .writePure _ wo f =>
    if wo.sql.valid then
      if inTxn then
        .send (.statement (Sql.sqlOpStatement wo.sql trackLive))
          (.op wo.sql wo.decode (fun r => .pure (f r)) idIdx seen changes spans)
      else
        .send (.begin query) (.begun wo.sql wo.decode (fun r => .pure (f r)) idIdx seen changes spans)
    else
      stopped inTxn (.refused s!"a SQL operation on {wo.sql.table.name} that the schema does not admit")
  | .bothK .. | .bothPure .. => stopped inTxn (.error "unflattened DbM.bothK")

/-- Begin a `DbM` attempt (flattening `.bothK` up front). -/
def begin (query trackLive : Bool) (moment : Moment) (t : DbM eff S E A) : Next eff S E A :=
  advance query trackLive moment false 0 [] [] [] (flattenDbM t)

/-- Cancel an open transaction before refilling `lanes_ids` (or return `needRefill` directly if no
transaction is open yet). -/
def abortForIds (inTxn : Bool) : Next eff S E A :=
  if inTxn then .send .rollback .rollbackForIds else .needRefill

def refused : Sql.Verdict → Attempt E (A × List Change × List Span)
  | .rows _ => .error ""
  | .conflict => .conflict
  | .dropped => .dropped
  | .error code => .error code

def next (query trackLive : Bool) (moment : Moment) :
    Stage eff S E A → Answer → Next eff S E A
  | .begun sql decode k idIdx seen changes spans, answer =>
    match Sql.classify answer with
    | .rows _ =>
      .send (.statement (Sql.sqlOpStatement sql trackLive))
        (.op sql decode k idIdx seen changes spans)
    | verdict => .done (refused verdict)
  | .op sql decode k idIdx seen changes spans, answer =>
    match Sql.replySqlOp sql trackLive answer with
    | .ok (res, retRows) =>
      match decode res with
      | .ok v =>
        let spans' := spans ++ Sql.Op.spans sql
        let changes' := if trackLive then changes ++ sql.changes seen.change res retRows else changes
        let seen' := if trackLive then seen.after sql res retRows else seen
        advance query trackLive moment true idIdx seen' changes' spans' (k v)
      | .error why => stopped true (.refused why)
    | .error ended => stopped true ended
  | .commit a changes spans, answer =>
    match Sql.committed (a, changes, spans) answer with
    | .committed p => .done (.committed p)
    | ended => stopped true ended
  | .rollback ended, _ => .done ended
  | .rollbackForIds, _ => .needRefill

def Open : Stage eff S E A → Prop
  | .rollback (.committed _) => False
  | _ => True

def NextOpen : Next eff S E A → Prop
  | .send _ stage => stage.Open
  | .needId .. | .needRefill | .done _ => True

theorem stopped_open (inTxn : Bool) {ended : Attempt E (A × List Change × List Span)}
    (h : ∀ p, ended ≠ .committed p) : NextOpen (stopped (eff := eff) (S := S) inTxn ended) := by
  cases inTxn <;> cases ended <;> simp_all [stopped, NextOpen, Open]

theorem advance_open (query trackLive : Bool) (moment : Moment) (inTxn : Bool) (idIdx : Nat)
    (seen : Seen) (changes : List Change) (spans : List Span) (t : DbM eff S E A) :
    NextOpen (advance query trackLive moment inTxn idIdx seen changes spans t) := by
  induction t with
  | pure a => cases inTxn <;> simp [advance, NextOpen, Open]
  | abort e => exact stopped_open inTxn (ended := .aborted e) (by simp)
  | moment k ih => exact ih moment
  | freshIdK _ _ => simp [advance, NextOpen]
  | read ro k _ =>
    simp only [advance]
    split
    · cases inTxn <;> simp [NextOpen, Open]
    · exact stopped_open inTxn (ended := .refused _) (by simp)
  | readPure ro _ =>
    simp only [advance]
    split
    · cases inTxn <;> simp [NextOpen, Open]
    · exact stopped_open inTxn (ended := .refused _) (by simp)
  | write _ wo k _ =>
    simp only [advance]
    split
    · cases inTxn <;> simp [NextOpen, Open]
    · exact stopped_open inTxn (ended := .refused _) (by simp)
  | writePure _ wo _ =>
    simp only [advance]
    split
    · cases inTxn <;> simp [NextOpen, Open]
    · exact stopped_open inTxn (ended := .refused _) (by simp)
  | bothK _ _ _ _ _ _ | bothPure _ _ _ _ _ => exact stopped_open inTxn (ended := .error _) (by simp)

theorem replySqlOp_error {o : Sql.Op} {trackLive : Bool} {r : Answer}
    {ended : Attempt E (A × List Change × List Span)}
    (h : Sql.replySqlOp o trackLive r = .error ended) : ∀ p, ended ≠ .committed p := by
  intro p
  simp only [Sql.replySqlOp] at h
  split at h
  · split at h
    · cases h
    · cases h; simp
  all_goals (cases h; simp)

theorem next_open (query trackLive : Bool) (moment : Moment) (stage : Stage eff S E A)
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
      · exact stopped_open true (ended := .refused _) (by simp)
    · next h => exact stopped_open true (replySqlOp_error h)
  | commit _ _ _ =>
    simp only [next]
    split
    · simp [NextOpen]
    · next ended h =>
      exact stopped_open true (fun p => by intro he; exact h p he)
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
  | readPure ro _ =>
    simp only [advance]
    split
    · simp
    · simp [stopped]
  | write _ wo _ _ =>
    simp only [advance]
    split
    · simp
    · simp [stopped]
  | writePure _ wo _ =>
    simp only [advance]
    split
    · simp
    · simp [stopped]
  | bothK _ _ _ _ _ _ | bothPure _ _ _ _ _ => simp [advance, stopped]

theorem next_committed {query trackLive : Bool} {moment : Moment} {stage : Stage eff S E A}
    {answer : Answer} {p : A × List Change × List Span} (hopen : stage.Open)
    (h : stage.next query trackLive moment answer = .done (.committed p)) :
    stage = .commit p.1 p.2.1 p.2.2 ∧ ∃ rows, answer = .rows rows := by
  cases stage with
  | begun _ _ _ _ _ _ _ =>
    simp only [next] at h
    split at h
    · cases h
    · simp only [Next.done.injEq, refused] at h
      split at h <;> simp at h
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
  | rollbackForIds => simp [next] at h

end Stage

end Lanes.Sqlite
