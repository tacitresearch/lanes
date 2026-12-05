/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Db.Txn

/-!
# A query: a transaction that can only read

A query (`Query`) is a program over the operations that read (`Read`: a row by key, a scan). It
is a free monad, as `Txn` is, and it has no constructor for a write, so a write in a query is a
type error and nothing is checked when it runs.

What a query means is `Query.run`: a function of the database to an answer. `Query.txn` is the
query as a transaction, which runs to the same answer and leaves the database as it was
(`Query.run_txn`, `Lanes/Db/ReadOnlySound.lean`). So a handler answers a request with a query by
its embedding, and the store's model, which speaks of transactions, covers it. The embedding
keeps `bind` (`Query.txn_bind`), so a query built in `do` notation embeds as the transaction
built the same way.

`t.query` is a typed table as a query reads it: `t.query.get key`, `t.query.scan s`,
`t.query.lookup i vals limit`, each the embedding's counterpart of `t.get`, `t.scan` and
`t.lookup`.

`Queries h` names the requests of the handler `h` that are queries, each with the query its
transaction embeds. A driver given it may run those requests in a read-only transaction
(`Program.queries`). An application names them once, beside its handler:

```lean
def queries : Queries handler
  | .read => some ⟨read, fun _ => rfl⟩
  | _ => none
```
-/

@[expose] public section

namespace Lanes.Db

/-- An operation that reads. -/
inductive Read where
  | get (table : Table) (key : Row)
  | scan (s : Scan)
  | count (s : Scan)
  | scanCols (s : Scan) (cols : List Nat)
  deriving DecidableEq, Repr, Hashable

def Read.op : Read → Op
  | .get t key => .get t key
  | .scan s => .scan s
  | .count s => .count s
  | .scanCols s cols => .scanCols s cols

inductive Query (α : Type) : Type where
  | pure (a : α)
  /-- End without an answer, with a reason. -/
  | abort (why : String)
  | read (r : Read) (k : r.op.Ret → Query α)

namespace Query

def bind {α β : Type} : Query α → (α → Query β) → Query β
  | .pure a, f => f a
  | .abort why, _ => .abort why
  | .read r k, f => .read r fun x => (k x).bind f

instance : Monad Query where
  pure := .pure
  bind := Query.bind

theorem bind_pure {α : Type} (q : Query α) : q.bind Query.pure = q := by
  induction q with
  | pure a => rfl
  | abort why => rfl
  | read r k ih => simp only [bind, ih]

theorem bind_assoc {α β γ : Type} (q : Query α) (f : α → Query β) (g : β → Query γ) :
    (q.bind f).bind g = q.bind fun a => (f a).bind g := by
  induction q with
  | pure a => rfl
  | abort why => rfl
  | read r k ih => simp only [bind, ih]

instance : LawfulMonad Query := LawfulMonad.mk'
  (id_map := fun q => bind_pure q)
  (pure_bind := fun _ _ => rfl)
  (bind_assoc := bind_assoc)

/-- The query's answer on `db`, or why it has none. -/
def run {α : Type} : Query α → Db → Except String α
  | .pure a, _ => .ok a
  | .abort why, _ => .error why
  | .read r k, db =>
    match r.op.apply db with
    | .ok (x, _) => (k x).run db
    | .error e => .error e

/-- The query as a transaction. -/
def txn {α : Type} : Query α → Txn α
  | .pure a => .pure a
  | .abort why => .abort why
  | .read r k => .op r.op fun x => (k x).txn

theorem txn_bind {α β : Type} (q : Query α) (f : α → Query β) :
    (q.bind f).txn = q.txn.bind fun a => (f a).txn := by
  induction q with
  | pure a => rfl
  | abort why => rfl
  | read r k ih => simp only [bind, txn, Txn.bind, ih]

theorem txn_map {α β : Type} (f : α → β) (q : Query α) : (f <$> q).txn = f <$> q.txn :=
  txn_bind q _

def get (t : Table) (key : Row) : Query (Option Row) := .read (.get t key) .pure

def scan (s : Scan) : Query (List Row) := .read (.scan s) .pure

def count (s : Scan) : Query Nat := .read (.count s) .pure

def scanCols (s : Scan) (cols : List Nat) : Query (List Row) := .read (.scanCols s cols) .pure

/-- The rows whose index `i` has the values `vals`, at most `limit`, by primary key. -/
def lookup (t : Table) (i : Index) (vals : Row) (limit : Nat) : Query (List Row) :=
  scan { table := t, index := some i, eq := vals, limit }

end Query

/-- A typed table as a query reads it. -/
structure QueryOf (α : Type) where
  of : TableOf α

def TableOf.query {α : Type} (t : TableOf α) : QueryOf α := ⟨t⟩

namespace QueryOf

variable {α : Type} (t : QueryOf α)

def decode (r : Row) : Query α :=
  match t.of.ofRow r with
  | some a => .pure a
  | none => .abort s!"a row of {t.of.table.name} does not decode"

def get (key : Row) : Query (Option α) := do
  match ← Query.get t.of.table key with
  | some r => some <$> t.decode r
  | none => Pure.pure none

def scan (s : Scan) : Query (List α) := do
  (← Query.scan { s with table := t.of.table }).mapM t.decode

def count (s : Scan) : Query Nat :=
  Query.count { s with table := t.of.table }

def scanCols (s : Scan) (cols : List Nat) : Query (List Row) :=
  Query.scanCols { s with table := t.of.table } cols

def lookup (i : Index) (vals : Row) (limit : Nat) : Query (List α) := do
  (← Query.lookup t.of.table i vals limit).mapM t.decode

end QueryOf

/-- The requests of a handler that are queries: for each, the query its transaction embeds, at
every context. -/
abbrev Queries {Q A : Type} (h : Handler Q A) : Type :=
  (q : Q) → Option { r : Query A // ∀ c, h.txnAt c q = r.txn }

/-- Combine the read-only query declarations of two handlers composed with `Handler.sum`. -/
def Queries.sum {Q₁ A₁ Q₂ A₂ : Type} {h₁ : Handler Q₁ A₁} {h₂ : Handler Q₂ A₂}
    (q₁ : Queries h₁) (q₂ : Queries h₂) : Queries (h₁.sum h₂)
  | .inl q => (q₁ q).map fun r =>
    ⟨.inl <$> r.val, fun c => by
      rw [Query.txn_map, ← r.property (c.take h₁.ids (Nat.le_max_left _ _))]; rfl⟩
  | .inr q => (q₂ q).map fun r =>
    ⟨.inr <$> r.val, fun c => by
      rw [Query.txn_map, ← r.property (c.take h₂.ids (Nat.le_max_right _ _))]; rfl⟩

end Lanes.Db
