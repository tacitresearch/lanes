/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Db.ReadOnly
public import Lanes.Db.Sound

/-!
What a query (`Lanes/Db/ReadOnly.lean`) promises:

- **The embedding is the query.** A query's transaction runs to the query's answer and leaves
  the database as it was (`Query.run_txn`), and it only reads (`Query.txn_reads`).
- **A query keeps every invariant** (`Query.keeps`). A handler keeps an invariant when its
  requests that are not queries keep it (`Preserves.of_queries`, `Lanes/Db/Wp.lean`).
- **The store's model covers a query.** A call takes effect in the model as one run of its
  request's transaction on the database of that moment (`World.mem_effects`,
  `Lanes/Db/Sound.lean`). For a request that is a query that run is the query's answer on that
  database, which it leaves (`Query.run_txn_ok`), so a call that changes a world's database is
  of a request that is not a query (`World.effects_queries`).

And the embedding of each way a query is built, as the same way of building a transaction
(`Query.txn_bind`, `QueryOf.txn_get`, …), which `txn_wp` (`Lanes/Db/Wp.lean`) rewrites with.
-/

@[expose] public section

namespace Lanes.Db

theorem Read.reads (r : Read) : r.op.writes = false := by
  cases r <;> rfl

namespace Query

variable {α β : Type}

@[simp] theorem pure_eq (a : α) : (Pure.pure a : Query α) = Query.pure a := rfl

@[simp] theorem bind_eq (q : Query α) (f : α → Query β) : q >>= f = q.bind f := rfl

theorem txn_reads (q : Query α) : q.txn.Reads := by
  induction q with
  | pure a => exact .pure a
  | abort why => exact .abort why
  | read r k ih => exact .op _ _ r.reads ih

/-- **The embedding is the query.** A query's transaction runs to the query's answer, and
leaves the database as it was. -/
theorem run_txn (q : Query α) (db : Db) : q.txn.run db = (q.run db).map (·, db) := by
  induction q with
  | pure a => rfl
  | abort why => rfl
  | read r k ih =>
    cases h : r.op.apply db with
    | error e => simp [txn, run, h, Txn.run_op_error _ h, Except.map]
    | ok p =>
      obtain ⟨x, db'⟩ := p
      have hdb := Op.apply_read _ r.reads h
      subst hdb
      simp [txn, run, h, Txn.run_op_ok _ h, ih]

theorem run_txn_ok (q : Query α) {db db' : Db} {a : α} :
    q.txn.run db = .ok (a, db') ↔ q.run db = .ok a ∧ db' = db := by
  rw [run_txn]
  cases q.run db <;> simp [Except.map, eq_comm]

/-- **A query keeps every invariant.** -/
theorem keeps (q : Query α) {I : Db → Prop} {db db' : Db} {a : α} (hI : I db)
    (hrun : q.txn.run db = .ok (a, db')) : I db' :=
  (q.run_txn_ok.mp hrun).2 ▸ hI

/-! ## The embedding of each way a query is built -/

theorem txn_pure (a : α) : (Query.pure a).txn = Txn.pure a := rfl

theorem txn_abort (why : String) : (Query.abort why : Query α).txn = Txn.abort why := rfl

theorem txn_seq (q : Query α) (u : Unit → Query β) :
    (SeqRight.seqRight q u).txn = SeqRight.seqRight q.txn fun () => (u ()).txn :=
  txn_bind q _

theorem txn_seqLeft (q : Query α) (u : Unit → Query β) :
    (SeqLeft.seqLeft q u).txn = SeqLeft.seqLeft q.txn fun () => (u ()).txn := by
  change (q.bind fun a => (u ()).bind fun _ => Query.pure a).txn = _
  simp only [txn_bind, txn_pure]
  rfl

theorem txn_ite (c : Prop) [Decidable c] (t e : Query α) :
    (if c then t else e).txn = if c then t.txn else e.txn := by
  split <;> rfl

theorem txn_dite (c : Prop) [Decidable c] (t : c → Query α) (e : ¬ c → Query α) :
    (if h : c then t h else e h).txn = if h : c then (t h).txn else (e h).txn := by
  split <;> rfl

theorem txn_get (t : Table) (key : Row) : (Query.get t key).txn = Txn.get t key := rfl

theorem txn_scan (s : Scan) : (Query.scan s).txn = Txn.scan s := rfl

theorem txn_count (s : Scan) : (Query.count s).txn = Txn.count s := rfl

theorem txn_scanCols (s : Scan) (cols : List Nat) : (Query.scanCols s cols).txn = Txn.scanCols s cols := rfl

theorem txn_lookup (t : Table) (i : Index) (vals : Row) (limit : Nat) :
    (Query.lookup t i vals limit).txn = Txn.lookup t i vals limit := rfl

theorem txn_mapM (f : α → Query β) (xs : List α) :
    (xs.mapM f).txn = xs.mapM fun x => (f x).txn := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.mapM_cons, bind_eq, pure_eq, txn_bind, txn_pure, ih, Txn.bind_eq, Txn.pure_eq]

end Query

namespace QueryOf

variable {α : Type} (t : TableOf α)

@[simp] theorem query_of : t.query.of = t := rfl

theorem txn_decode (r : Row) : (t.query.decode r).txn = t.decode r := by
  simp only [decode, TableOf.decode, query_of]
  cases t.ofRow r <;> rfl

theorem txn_get (key : Row) : (t.query.get key).txn = t.get key := by
  simp only [get, TableOf.get, Query.bind_eq, Query.txn_bind, Query.txn_get, Txn.bind_eq, query_of]
  congr 1
  funext r
  cases r with
  | none => rfl
  | some r => exact (Query.txn_map _ _).trans (congrArg _ (txn_decode t r))

theorem txn_scan (s : Scan) : (t.query.scan s).txn = t.scan s := by
  simp only [scan, TableOf.scan, Query.bind_eq, Query.txn_bind, Query.txn_scan, Query.txn_mapM,
    txn_decode, Txn.bind_eq, query_of]

theorem txn_count (s : Scan) : (t.query.count s).txn = t.count s := rfl

theorem txn_scanCols (s : Scan) (cols : List Nat) : (t.query.scanCols s cols).txn = t.scanCols s cols := rfl

theorem txn_lookup (i : Index) (vals : Row) (limit : Nat) :
    (t.query.lookup i vals limit).txn = t.lookup i vals limit := by
  simp only [lookup, TableOf.lookup, Query.bind_eq, Query.txn_bind, Query.txn_lookup,
    Query.txn_mapM, txn_decode, Txn.bind_eq, query_of]

end QueryOf

variable {Q A : Type} {h : Handler Q A}

/-- **A query in the model.** A call that takes effect leaves the world's database as it was,
or is of a request that is not a query. -/
theorem World.effects_queries [DecidableEq Q] (queries : Queries h)
    {ctxs : Call Q → List (Handler.Ctx h.ids)} {w w' : World Q A} (hw : w' ∈ w.effects h ctxs) :
    w'.db = w.db ∨ ∃ c q a, queries q = none ∧ (h.txnAt c q).run w.db = .ok (a, w'.db) := by
  have step : ∀ c q a, (h.txnAt c q).run w.db = .ok (a, w'.db) →
      w'.db = w.db ∨ ∃ c q a, queries q = none ∧ (h.txnAt c q).run w.db = .ok (a, w'.db) := by
    intro c q a hrun
    cases hq : queries q with
    | none => exact .inr ⟨c, q, a, hq, hrun⟩
    | some r => exact .inl (r.val.run_txn_ok.mp (r.property c ▸ hrun)).2
  rcases World.mem_effects hw with ⟨c, -, x, -, a, hrun, -⟩ | ⟨c, -, x, -, a, hrun, -⟩ <;>
    exact step x c.request a hrun

end Lanes.Db
