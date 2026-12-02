/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Services.Postgres.Sql
public import Lanes.Db.Footprint

/-!
One attempt of a transaction on a connection, as a value: what it waits for, and what it does
when the reply arrives. The transaction's continuation between two round trips is kept in
`Stage.op`, so a driver holds an attempt without a task that waits. Both drivers run it: the one
on tasks (`Postgres.Typed.attempt`) and the one on a core's loop
(`Lanes/Services/Postgres/IO/Core.lean`).

An attempt sends `BEGIN` with the statement of the transaction's first operation
(`Stage.begin`), then a statement an operation, then `COMMIT`. One that does not commit on a
connection still open sends `ROLLBACK`. An attempt may also send `BEGIN` with a statement whose
one text the transaction is given (`Stage.beginWith`, a live query's snapshot), and before
`COMMIT` one statement chosen from what its operations changed (`say`, `Op.changes`).
-/

@[expose] public section

namespace Lanes.Postgres

open Lanes.Db

/-- What an attempt waits for. -/
inductive Stage (A : Type) where
  /-- The reply to the statement of `o`, which `k` takes. -/
  | op (o : Op) (k : o.Ret → Txn A) (say : List Change → Option Statement) (changed : List Change)
      (seen : Option Seen)
  /-- The reply to a statement that answers one text, which `k` takes. -/
  | text (k : String → Txn A) (say : List Change → Option Statement) (seen : Option Seen)
  /-- The reply to the statement sent before `COMMIT`, of a transaction that answered `a`. -/
  | announce (a : A)
  /-- The reply to `COMMIT`, of a transaction that answered `a`. -/
  | commit (a : A)
  /-- The reply to `ROLLBACK`, of an attempt that ended so. -/
  | rollback (ended : Attempt A)

namespace Stage

variable {A : Type}

/-- What an attempt does next: send a request and wait at a stage, or end. -/
inductive Next (A : Type) where
  | send (request : Request) (stage : Stage A)
  | done (attempt : Attempt A)

/-- An attempt that did not commit: one on a connection still open is rolled back. -/
def stopped (ended : Attempt A) : Next A :=
  match ended with
  | .dropped => .done .dropped
  | ended => .send .rollback (.rollback ended)

/-- What is left of the transaction is sent an operation at a time, then what `say` chooses
of what they changed, then `COMMIT`. -/
def advance (say : List Change → Option Statement) (changed : List Change) (seen : Option Seen) : Txn A → Next A
  | .pure a =>
    match say changed with
    | some st => .send (.statement st) (.announce a)
    | none => .send .commit (.commit a)
  | .abort why => stopped (.aborted why)
  | .op o k =>
    if o.valid then .send (.statement (Sql.statement o)) (.op o k say changed seen)
    else stopped (.aborted s!"an operation on {o.table.name} that the schema does not admit")

/-- The one text of a reply, or how the attempt ends. -/
def oneText (r : Reply) : Except (Attempt A) String :=
  match Sql.classify r with
  | .rows { rows := [[some v]], .. } => .ok v
  | .rows _ => .error (.error "not one text")
  | .conflict => .error .conflict
  | .dropped => .error .dropped
  | .error code => .error (.error code)

/-- Whether the statement before `COMMIT` went through, or how the attempt ends. -/
def through (r : Reply) : Except (Attempt A) Unit :=
  match Sql.classify r with
  | .rows _ => .ok ()
  | .conflict => .error .conflict
  | .dropped => .error .dropped
  | .error code => .error (.error code)

def beforeOf (seen : Option Seen) (t : Table) : Row → Option Change :=
  match seen with
  | some s => s.change t
  | none => fun _ => none

def next : Stage A → Reply → Next A
  | .op o k say changed seen, reply =>
    match Sql.reply o reply with
    -- Under SERIALIZABLE a row the attempt read is the row a later write of it replaces, or the
    -- write fails. Read-only and READ COMMITTED attempts leave `seen` as `none`.
    | .ok ret => advance say (changed ++ o.changes (beforeOf seen o.table) ret) (seen.map (·.after o ret)) (k ret)
    | .error ended => stopped ended
  | .text k say seen, reply =>
    match oneText (A := A) reply with
    | .ok v => advance say [] seen (k v)
    | .error ended => stopped ended
  | .announce a, reply =>
    match through (A := A) reply with
    | .ok () => .send .commit (.commit a)
    | .error ended => stopped ended
  | .commit a, reply => .done (Sql.committed a reply)
  | .rollback ended, _ => .done ended

/-- How an attempt of `t` begins: a transaction with no operation sends nothing, and changes
nothing to say. -/
def begin (isolation : Isolation) (t : Txn A) (say : List Change → Option Statement := fun _ => none) :
    Next A :=
  let seen : Option Seen := if isolation == .serializable then some [] else none
  match Sql.start t with
  | .done attempt => .done attempt
  | .first o k => .send (.beginThen isolation (Sql.statement o)) (.op o k say [] seen)

/-- How an attempt begins that sends `BEGIN` with `first`, whose one text `k` takes. -/
def beginWith (isolation : Isolation) (first : Statement) (k : String → Txn A)
    (say : List Change → Option Statement := fun _ => none) : Next A :=
  let seen : Option Seen := if isolation == .serializable then some [] else none
  .send (.beginThen isolation first) (.text k say seen)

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

theorem advance_open (say : List Change → Option Statement) (changed : List Change) (seen : Option Seen) (t : Txn A) :
    (advance say changed seen t).Open := by
  cases t with
  | pure a =>
    simp only [advance]
    split <;> simp [Next.Open, Open]
  | abort why => exact stopped_open (ended := .aborted why) (by simp)
  | op o k =>
    simp only [advance]
    split
    · simp [Next.Open, Open]
    · exact stopped_open (ended := .aborted _) (by simp)

theorem reply_error {o : Op} {r : Reply} {ended : Attempt A} (h : Sql.reply o r = .error ended) :
    ∀ a, ended ≠ .committed a := by
  intro a
  simp only [Sql.reply] at h
  split at h
  · split at h
    · cases h
    · cases h; simp
  all_goals (cases h; simp)

theorem oneText_error {r : Reply} {ended : Attempt A} (h : oneText r = .error ended) :
    ∀ a, ended ≠ .committed a := by
  intro a
  simp only [oneText] at h
  split at h <;> (try cases h) <;> simp

theorem through_error {r : Reply} {ended : Attempt A} (h : through r = .error ended) :
    ∀ a, ended ≠ .committed a := by
  intro a
  simp only [through] at h
  split at h <;> (try cases h) <;> simp

theorem next_open (stage : Stage A) (reply : Reply) : (stage.next reply).Open := by
  cases stage with
  | op o k say changed seen =>
    simp only [next]
    split
    · exact advance_open _ _ _ _
    · next h => exact stopped_open (reply_error h)
  | text k say seen =>
    simp only [next]
    split
    · exact advance_open _ _ _ _
    · next h => exact stopped_open (oneText_error h)
  | announce a =>
    simp only [next]
    split
    · simp [Next.Open, Open]
    · next h => exact stopped_open (through_error h)
  | commit a => simp [next, Next.Open]
  | rollback ended => simp [next, Next.Open]

theorem begin_open (isolation : Isolation) (t : Txn A) (say : List Change → Option Statement) :
    (begin isolation t say).Open := by
  simp only [begin]
  split <;> simp [Next.Open, Open]

theorem beginWith_open (isolation : Isolation) (first : Statement) (k : String → Txn A)
    (say : List Change → Option Statement) : (beginWith isolation first k say).Open := by
  simp [beginWith, Next.Open, Open]

theorem advance_committed {say : List Change → Option Statement} {changed : List Change} {seen : Option Seen} {t : Txn A}
    {a : A} : advance say changed seen t ≠ .done (.committed a) := by
  cases t with
  | pure b => simp only [advance]; split <;> simp
  | abort why => simp [advance, stopped]
  | op o' k' =>
    simp only [advance]
    split
    · simp
    · simp [stopped]

theorem stopped_committed {ended : Attempt A} (h : ∀ a, ended ≠ .committed a) {a : A} :
    stopped ended ≠ .done (.committed a) := by
  cases ended <;> simp_all [stopped]

/-- An attempt ends committed only by the reply `committed` to its `COMMIT`. -/
theorem next_committed {stage : Stage A} {reply : Reply} {a : A} (hopen : stage.Open)
    (h : stage.next reply = .done (.committed a)) : stage = .commit a ∧ reply = .committed := by
  cases stage with
  | op o k say changed seen =>
    simp only [next] at h
    split at h
    · exact absurd h advance_committed
    · next herr => exact absurd h (stopped_committed (reply_error herr))
  | text k say seen =>
    simp only [next] at h
    split at h
    · exact absurd h advance_committed
    · next herr => exact absurd h (stopped_committed (oneText_error herr))
  | announce b =>
    simp only [next] at h
    split at h
    · simp at h
    · next herr => exact absurd h (stopped_committed (through_error herr))
  | commit b =>
    simp only [next, Next.done.injEq] at h
    cases reply <;> simp_all [Sql.committed]
    all_goals (repeat' split at h) <;> simp_all
  | rollback ended =>
    simp only [next, Next.done.injEq] at h
    subst h
    exact absurd hopen (by simp [Open])

theorem stopped_commit {ended : Attempt A} {a : A} : stopped ended ≠ .send .commit (.commit a) := by
  cases ended <;> simp [stopped]

/-- What is left of a transaction is sent `COMMIT` only once it has answered, and `say` chose
nothing to announce of what it changed. -/
theorem advance_commit {say : List Change → Option Statement} {changed : List Change} {seen : Option Seen} {t : Txn A}
    {a : A} (h : advance say changed seen t = .send .commit (.commit a)) : t = .pure a ∧ say changed = none := by
  cases t with
  | pure b =>
    simp only [advance] at h
    split at h
    · simp at h
    · next hnone => simp_all
  | abort why => simp only [advance] at h; exact absurd h stopped_commit
  | op o' k' =>
    simp only [advance] at h
    split at h
    · simp at h
    · exact absurd h stopped_commit

/-- What answered with changes that `say` chose a statement for sends that statement before
anything else. -/
theorem advance_announce {say : List Change → Option Statement} {changed : List Change} {seen : Option Seen} {a : A}
    {st : Statement} (h : say changed = some st) :
    advance say changed seen (.pure a) = .send (.statement st) (.announce a) := by
  simp [advance, h]

/-- An attempt sends `COMMIT` only after its announcement went through, or when `say` chose
nothing of every change its operations made. -/
theorem next_commit {stage : Stage A} {reply : Reply} {a : A}
    (h : stage.next reply = .send .commit (.commit a)) :
    stage = .announce a ∨
      (∃ o k say changed seen ret, stage = .op o k say changed seen ∧ k ret = .pure a
        ∧ say (changed ++ o.changes (beforeOf seen o.table) ret) = none) ∨
      (∃ k say seen v, stage = .text k say seen ∧ k v = .pure a ∧ say [] = none) := by
  cases stage with
  | op o k say changed seen =>
    simp only [next] at h
    split at h
    · next ret _ =>
      have := advance_commit h
      exact .inr (.inl ⟨o, k, say, changed, seen, ret, rfl, this.1, this.2⟩)
    · exact absurd h stopped_commit
  | text k say seen =>
    simp only [next] at h
    split at h
    · next v _ =>
      have := advance_commit h
      exact .inr (.inr ⟨k, say, seen, v, rfl, this.1, this.2⟩)
    · exact absurd h stopped_commit
  | announce b =>
    simp only [next] at h
    split at h
    · simp at h; exact .inl (by rw [h])
    · exact absurd h stopped_commit
  | commit b => simp [next] at h
  | rollback ended => simp [next] at h

/-- An attempt that waits for the reply to `ROLLBACK` sends nothing after it. -/
theorem next_rollback (ended : Attempt A) (reply : Reply) :
    (Stage.rollback ended).next reply = .done ended := rfl

end Stage

end Lanes.Postgres
