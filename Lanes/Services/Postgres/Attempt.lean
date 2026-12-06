/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Services.Postgres.Sql
public import Lanes.Db.Footprint
public import Lanes.Db.DbM

/-!
One attempt of a transaction on a connection, as a value: `Stage` for legacy `Db.Txn` and `DbStage`
for v0.1 `DbM` (with 1-RTT extended-query pipelining for `DbM.both` and lazy retry-memoized
`freshId`). The unified `Loop`-backed driver (`Lanes/Services/Postgres/IO/Core.lean`) drives both.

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

/-! ## v0.1 `DbM` attempt machine with 1-RTT `DbM.both` pipelining -/

/-- Maximum independent SQL operations coalesced into one 1-RTT `Request.batch`. -/
def DbStage.batch_max : Nat := 16

/-- The next executable frontier of a `DbM` computation at a given `Moment`. -/
inductive DbFrontier (eff : Effect) (S E α : Type) where
  | done (res : Except E α)
  | needId (k : Int64 → DbM eff S E α)
  | batch (ops : List SqlOp) (resume : List SqlResult → Except String (DbM eff S E α))

/-- Collect the next independent SQL batch from a `DbM` tree, coalescing nested read-only `bothK`
branches up to `DbStage.batch_max` operations for 1-RTT extended-query pipelining while preserving
exact left-to-right `freshId` slot ordering and abort precedence. `bothK` is statically restricted
to `eff = .read`, and batching additionally checks that every op in both branches is read-only. -/
def DbFrontier.collect {eff : Effect} {S E α : Type} (m : Moment) :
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
inductive DbStage (eff : Effect) (S E α : Type) where
  | single (op : SqlOp) (resume : List SqlResult → Except String (DbM eff S E α)) (slot : Nat)
  | batch (ops : List SqlOp) (resume : List SqlResult → Except String (DbM eff S E α)) (slot : Nat)
  | commit (a : α)
  | rollback (ended : TypedAttempt E α)

namespace DbStage

/-- What a `DbM` attempt does next: send a wire request, obtain a lazy memoized `freshId`, or finish. -/
inductive Step (eff : Effect) (S E α : Type) where
  | send (request : Request) (stage : DbStage eff S E α)
  | needId (slot : Nat) (k : Int64 → DbM eff S E α) (inTx : Bool)
  | done (attempt : TypedAttempt E α)

def stopped {eff : Effect} {S E α : Type} (inTx : Bool) (ended : TypedAttempt E α) :
    Step eff S E α :=
  if !inTx then .done ended
  else match ended with
    | .dropped => .done .dropped
    | ended => .send .rollback (.rollback ended)

/-- Advance a `DbM` computation to its next wire request, lazy id request, or completion. -/
def advance {eff : Effect} {S E α : Type} (iso : Isolation) (m : Moment) (inTx : Bool) (slot : Nat)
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

def begin {eff : Effect} {S E α : Type} (iso : Isolation) (m : Moment) (t : DbM eff S E α) :
    Step eff S E α :=
  advance iso m false 0 t

def next {eff : Effect} {S E α : Type} (iso : Isolation) (m : Moment) :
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

def Open {eff : Effect} {S E α : Type} : DbStage eff S E α → Prop
  | .rollback (.committed _) => False
  | _ => True

def Step.Open {eff : Effect} {S E α : Type} : Step eff S E α → Prop
  | .send _ stage => stage.Open
  | .needId .. | .done _ => True

theorem stopped_open {eff : Effect} {S E α : Type} {inTx : Bool} {ended : TypedAttempt E α}
    (h : ∀ a, ended ≠ .committed a) : (stopped (eff := eff) (S := S) inTx ended).Open := by
  unfold stopped
  split
  · trivial
  · cases ended <;> simp_all [Step.Open, Open]

theorem advance_open {eff : Effect} {S E α : Type} (iso : Isolation) (m : Moment) (inTx : Bool)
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

theorem next_open {eff : Effect} {S E α : Type} (iso : Isolation) (m : Moment)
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

private theorem stopped_ne_committed {eff : Effect} {S E α : Type} {ended : TypedAttempt E α}
    (h : ∀ a, ended ≠ .committed a) {a : α} :
    stopped (eff := eff) (S := S) true ended ≠ .done (.committed a) := by
  cases ended <;> simp_all [stopped]

private theorem advance_true_ne_committed {eff : Effect} {S E α : Type} (iso : Isolation) (m : Moment)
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
theorem next_committed {eff : Effect} {S E α : Type} {iso : Isolation} {m : Moment}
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
