/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Services.Postgres.Sql

/-!
One attempt of a transaction on a connection, as a value: what it waits for, and what it does
when the reply arrives. The transaction's continuation between two round trips is kept in
`Stage.op`, so a driver holds an attempt without a task that waits. Both drivers run it: the one
on tasks (`Postgres.Typed.attempt`) and the one on a core's loop
(`Lanes/Services/Postgres/IO/Core.lean`).

An attempt sends `BEGIN` with the statement of the transaction's first operation
(`Stage.begin`), then a statement an operation, then `COMMIT`. One that does not commit on a
connection still open sends `ROLLBACK`.
-/

@[expose] public section

namespace Lanes.Postgres

open Lanes.Db

/-- What an attempt waits for. -/
inductive Stage (A : Type) where
  /-- The reply to the statement of `o`, which `k` takes. -/
  | op (o : Op) (k : o.Ret → Txn A)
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

/-- What is left of the transaction is sent an operation at a time, then `COMMIT`. -/
def advance : Txn A → Next A
  | .pure a => .send .commit (.commit a)
  | .abort why => stopped (.aborted why)
  | .op o k =>
    if o.valid then .send (.statement (Sql.statement o)) (.op o k)
    else stopped (.aborted s!"an operation on {o.table.name} that the schema does not admit")

def next : Stage A → Reply → Next A
  | .op o k, reply =>
    match Sql.reply o reply with
    | .ok ret => advance (k ret)
    | .error ended => stopped ended
  | .commit a, reply => .done (Sql.committed a reply)
  | .rollback ended, _ => .done ended

/-- How an attempt of `t` begins: a transaction with no operation sends nothing. -/
def begin (isolation : Isolation) (t : Txn A) : Next A :=
  match Sql.start t with
  | .done attempt => .done attempt
  | .first o k => .send (.beginThen isolation (Sql.statement o)) (.op o k)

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

theorem reply_error {o : Op} {r : Reply} {ended : Attempt A} (h : Sql.reply o r = .error ended) :
    ∀ a, ended ≠ .committed a := by
  intro a
  simp only [Sql.reply] at h
  split at h
  · split at h
    · cases h
    · cases h; simp
  all_goals (cases h; simp)

theorem next_open (stage : Stage A) (reply : Reply) : (stage.next reply).Open := by
  cases stage with
  | op o k =>
    simp only [next]
    split
    · exact advance_open _
    · next h => exact stopped_open (reply_error h)
  | commit a => simp [next, Next.Open]
  | rollback ended => simp [next, Next.Open]

theorem begin_open (isolation : Isolation) (t : Txn A) : (begin isolation t).Open := by
  simp only [begin]
  split <;> simp [Next.Open, Open]

/-- An attempt ends committed only by the reply `committed` to its `COMMIT`. -/
theorem next_committed {stage : Stage A} {reply : Reply} {a : A} (hopen : stage.Open)
    (h : stage.next reply = .done (.committed a)) : stage = .commit a ∧ reply = .committed := by
  cases stage with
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
    · next ended herr =>
      have := reply_error herr a
      cases ended <;> simp_all [stopped]
  | commit b =>
    simp only [next, Next.done.injEq] at h
    cases reply <;> simp_all [Sql.committed]
    all_goals (repeat' split at h) <;> simp_all
  | rollback ended =>
    simp only [next, Next.done.injEq] at h
    subst h
    exact absurd hopen (by simp [Open])

/-- An attempt that waits for the reply to `ROLLBACK` sends nothing after it. -/
theorem next_rollback (ended : Attempt A) (reply : Reply) :
    (Stage.rollback ended).next reply = .done ended := rfl

end Stage

end Lanes.Postgres
