/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Services.Sqlite.Sql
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

end Lanes.Sqlite
