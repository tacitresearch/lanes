/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Services.Postgres.Sql
public import Lanes.Db.Footprint
public import Lanes.Db.DbM

/-!
One attempt of a v0.1 `DbM` transaction on a PostgreSQL connection (`DbStage`), with 1-RTT
extended-query pipelining for `DbM.both` and lazy retry-memoized `freshId`. The unified
`Loop`-backed driver (`Lanes/Services/Postgres/IO/Core.lean`) drives it.
-/

@[expose] public section

namespace Lanes.Postgres

open Lanes.Db

namespace Stage

variable {A : Type}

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

end Stage

/-! ## v0.1 `DbM` attempt machine with 1-RTT `DbM.both` pipelining -/

/-- Maximum independent SQL operations coalesced into one 1-RTT `Request.batch`. -/
def DbStage.batch_max : Nat := 16

/-- The next executable frontier of a `DbM` computation at a given `Moment`. -/
inductive DbFrontier (eff : Effect) (S E α : Type) [Tables S] where
  | done (res : Except E α)
  | needId (k : Int64 → DbM eff S E α)
  | batch (ops : List SqlOp) (resume : List SqlResult → Except String (DbM eff S E α))

/-- Collect the next independent SQL batch from a `DbM` tree, coalescing nested read-only `bothK`
branches up to `DbStage.batch_max` operations for 1-RTT extended-query pipelining while preserving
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
        if opsL.all (!·.writes) && opsR.all (!·.writes) && opsL.length + opsR.length ≤ DbStage.batch_max then
          .batch (opsL ++ opsR) fun rs => do
            let l' ← resL (rs.take opsL.length)
            let r' ← resR (rs.drop opsL.length)
            pure (.bothK hr l' r' k)
        else
          .batch opsL fun rs => (resL rs).map fun l' => .bothK hr l' r k
      | .done (.ok b) => .batch opsL fun rs => (resL rs).map fun l' => .bothK hr l' (.pure b) k
      | .done (.error _) | .needId _ =>
        .batch opsL fun rs => (resL rs).map fun l' => .bothK hr l' r k

/-- What a v0.1 `DbM` attempt waits for on a PostgreSQL connection. -/
inductive DbStage (eff : Effect) (S E α : Type) [Tables S] where
  | single (op : SqlOp) (resume : List SqlResult → Except String (DbM eff S E α)) (slot : Nat)
  | batch (ops : List SqlOp) (resume : List SqlResult → Except String (DbM eff S E α)) (slot : Nat)
  | commit (a : α)
  | rollback (ended : TypedAttempt E α)

namespace DbStage

/-- What a `DbM` attempt does next: send a wire request, obtain a lazy memoized `freshId`, or finish. -/
inductive Step (eff : Effect) (S E α : Type) [Tables S] where
  | send (request : Request) (stage : DbStage eff S E α)
  | needId (slot : Nat) (k : Int64 → DbM eff S E α) (inTx : Bool)
  | done (attempt : TypedAttempt E α)

def stopped {eff : Effect} {S E α : Type} [Tables S] (inTx : Bool) (ended : TypedAttempt E α) :
    Step eff S E α :=
  if !inTx then .done ended
  else match ended with
    | .dropped => .done .dropped
    | ended => .send .rollback (.rollback ended)

/-- Advance a `DbM` computation to its next wire request, lazy id request, or completion. -/
def advance {eff : Effect} {S E α : Type} [Tables S] (iso : Isolation) (m : Moment) (inTx : Bool) (slot : Nat)
    (t : DbM eff S E α) : Step eff S E α :=
  match DbFrontier.collect m t with
  | .done (.ok a) =>
    if inTx then .send .commit (.commit a) else .done (.committed a)
  | .done (.error e) => stopped inTx (.abortedE e)
  | .needId k => .needId slot k inTx
  | .batch ops resume =>
    match ops.find? (!·.valid) with
    | some bad =>
      stopped inTx (.aborted s!"a SQL operation on {bad.table.name} that the schema does not admit")
    | none =>
      match ops with
      | [] => stopped inTx (.error "")
      | [o] =>
        let req := if inTx then .statement (Sql.sqlOpStatement o)
          else .beginThen iso (Sql.sqlOpStatement o)
        .send req (.single o resume slot)
      | _ :: _ :: _ =>
        let req := .batch (if inTx then none else some iso) (ops.map Sql.sqlOpStatement)
        .send req (.batch ops resume slot)

def begin {eff : Effect} {S E α : Type} [Tables S] (iso : Isolation) (m : Moment) (t : DbM eff S E α) :
    Step eff S E α :=
  advance iso m false 0 t

def next {eff : Effect} {S E α : Type} [Tables S] (iso : Isolation) (m : Moment) :
    DbStage eff S E α → Reply → Step eff S E α
  | .single o resume slot, reply =>
    match Sql.replySqlOp (A := α) o reply with
    | .ok res =>
      match resume [res] with
      | .ok t' => advance iso m true slot t'
      | .error why => stopped true (.aborted why)
    | .error ended => stopped true (TypedAttempt.ofAttempt ended)
  | .batch ops resume slot, reply =>
    match Sql.replyBatch (A := α) ops reply with
    | .ok ress =>
      match resume ress with
      | .ok t' => advance iso m true slot t'
      | .error why => stopped true (.aborted why)
    | .error ended => stopped true (TypedAttempt.ofAttempt ended)
  | .commit a, reply => .done (TypedAttempt.ofAttempt (Sql.committed a reply))
  | .rollback ended, _ => .done ended

def Open {eff : Effect} {S E α : Type} [Tables S] : DbStage eff S E α → Prop
  | .rollback (.committed _) => False
  | _ => True

def Step.Open {eff : Effect} {S E α : Type} [Tables S] : Step eff S E α → Prop
  | .send _ stage => stage.Open
  | .needId .. | .done _ => True

theorem stopped_open {eff : Effect} {S E α : Type} [Tables S] {inTx : Bool} {ended : TypedAttempt E α}
    (h : ∀ a, ended ≠ .committed a) : (stopped (eff := eff) (S := S) inTx ended).Open := by
  unfold stopped
  split
  · trivial
  · cases ended <;> simp_all [Step.Open, Open]

theorem advance_open {eff : Effect} {S E α : Type} [Tables S] (iso : Isolation) (m : Moment) (inTx : Bool)
    (slot : Nat) (t : DbM eff S E α) : (advance iso m inTx slot t).Open := by
  unfold advance
  split
  · split <;> simp [Step.Open, Open]
  · exact stopped_open (by simp)
  · trivial
  · split
    · exact stopped_open (by simp)
    · split
      · exact stopped_open (by simp)
      · simp [Step.Open, Open]
      · simp [Step.Open, Open]

private theorem replySqlOp_error {α : Type} {o : SqlOp} {r : Reply} {ended : Attempt α}
    (h : Sql.replySqlOp o r = .error ended) : ∀ a, ended ≠ .committed a := by
  intro a
  simp only [Sql.replySqlOp] at h
  split at h
  · split at h
    · cases h
    · cases h; simp
  all_goals (cases h; simp)

private theorem replyBatch_error {α : Type} {ops : List SqlOp} {r : Reply} {ended : Attempt α}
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

private theorem ofAttempt_ne_committed {E α : Type} {ended : Attempt α}
    (h : ∀ a, ended ≠ .committed a) : ∀ a, TypedAttempt.ofAttempt (E := E) ended ≠ .committed a := by
  intro a
  cases ended with
  | committed b => exact absurd rfl (h b)
  | aborted _ | conflict | dropped | unknown | error _ => simp [TypedAttempt.ofAttempt]

theorem next_open {eff : Effect} {S E α : Type} [Tables S] (iso : Isolation) (m : Moment)
    (stage : DbStage eff S E α) (reply : Reply) : (stage.next iso m reply).Open := by
  cases stage with
  | single o resume slot =>
    simp only [next]
    split
    · split
      · exact advance_open ..
      · exact stopped_open (by simp)
    · next herr => exact stopped_open (ofAttempt_ne_committed (replySqlOp_error herr))
  | batch ops resume slot =>
    simp only [next]
    split
    · split
      · exact advance_open ..
      · exact stopped_open (by simp)
    · next herr => exact stopped_open (ofAttempt_ne_committed (replyBatch_error herr))
  | commit a => simp [next, Step.Open]
  | rollback ended => simp [next, Step.Open]

private theorem stopped_ne_committed {eff : Effect} {S E α : Type} [Tables S] {ended : TypedAttempt E α}
    (h : ∀ a, ended ≠ .committed a) {a : α} :
    stopped (eff := eff) (S := S) true ended ≠ .done (.committed a) := by
  cases ended <;> simp_all [stopped]

private theorem advance_true_ne_committed {eff : Effect} {S E α : Type} [Tables S] (iso : Isolation) (m : Moment)
    (slot : Nat) (t : DbM eff S E α) {a : α} :
    advance iso m true slot t ≠ .done (.committed a) := by
  unfold advance
  split
  · simp
  · exact stopped_ne_committed (by simp)
  · simp
  · split
    · exact stopped_ne_committed (by simp)
    · split
      · exact stopped_ne_committed (by simp)
      · simp
      · simp

/-- A `DbM` attempt ends committed only on reply `committed` to its `COMMIT`. -/
theorem next_committed {eff : Effect} {S E α : Type} [Tables S] {iso : Isolation} {m : Moment}
    {stage : DbStage eff S E α} {reply : Reply} {a : α} (hopen : stage.Open)
    (h : stage.next iso m reply = .done (.committed a)) :
    stage = .commit a ∧ reply = .committed := by
  cases stage with
  | single o resume slot =>
    simp only [next] at h
    split at h
    · split at h
      · exact absurd h (advance_true_ne_committed iso m slot _)
      · exact absurd h (stopped_ne_committed (by simp))
    · next herr => exact absurd h (stopped_ne_committed (ofAttempt_ne_committed (replySqlOp_error herr)))
  | batch ops resume slot =>
    simp only [next] at h
    split at h
    · split at h
      · exact absurd h (advance_true_ne_committed iso m slot _)
      · exact absurd h (stopped_ne_committed (by simp))
    · next herr => exact absurd h (stopped_ne_committed (ofAttempt_ne_committed (replyBatch_error herr)))
  | commit b =>
    simp only [next, Step.done.injEq] at h
    cases reply with
    | committed =>
      simp only [Sql.committed, TypedAttempt.ofAttempt, TypedAttempt.committed.injEq] at h
      exact ⟨by rw [h], rfl⟩
    | error fields =>
      simp only [Sql.committed] at h
      split at h
      · simp [TypedAttempt.ofAttempt] at h
      · split at h <;> simp [TypedAttempt.ofAttempt] at h
    | rows _ | batchRows _ | rolledBack | tooLarge | unknown | stale _ | refused _ =>
      simp [Sql.committed, TypedAttempt.ofAttempt] at h
  | rollback ended =>
    simp only [next, Step.done.injEq] at h
    subst h
    exact absurd hopen (by simp [Open])

end DbStage

end Lanes.Postgres
