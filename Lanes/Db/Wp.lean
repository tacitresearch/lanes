/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Db.ReadOnlySound

/-!
# A weakest precondition for a transaction

`t.wp post db` says that every run of the transaction `t` from `db` that commits ends in an
answer and a database `post` admits. It is defined by recursion on `t`, and it is exactly that
statement about `Txn.run` (`Txn.wp_iff`). A transaction that aborts, or asks an operation the
schema does not admit, commits nothing, so `post` says nothing of it: `post` takes an answer,
and such a run has none.

A handler keeps an invariant when each request's transaction has the invariant as a
postcondition from every database that satisfies it (`Preserves.of_wp`).

`txn_wp [defs]` takes the `wp` of a `do` block apart: it unfolds the definitions named and
rewrites with the lemmas of this file, one for each way a transaction is built: `pure`, `abort`,
`bind`, `<$>`, `if`, each operation, and each operation of a typed table. What is left speaks of
rows and tables only. A query's transaction (`Query.txn`) is first rewritten to the transaction
built the same way (`Lanes/Db/ReadOnlySound.lean`), or taken whole: its postcondition is about
its answer, at the database left as it was (`Query.wp_txn`).

- A read leaves the database as it was, and its lemma gives the answer as a function of the
  table's rows.
- A write's lemma gives the answer and the database after it as `Op.apply` does, which is what
  the lemmas of `Lanes/Db/Sound.lean` about a write take (`Op.rows_apply`, `Op.unique_apply`,
  `Op.others_apply`).
- A `match` on what a read answered is split by hand, and `txn_wp` run again on each case.

An invariant on every row of a table (`TableOf.Every`) has one lemma for each operation of the
table, at the end of this file. Those of `get` and of the writes are tagged for `grind`, which
closes what `txn_wp` leaves of such an invariant.
-/

@[expose] public section

namespace Lanes.Db

namespace Txn

variable {α β : Type}

/-- Every run of the transaction from `db` that commits ends in an answer and a database `post`
admits. -/
def wp : Txn α → (α → Db → Prop) → Db → Prop
  | .pure a, post, db => post a db
  | .abort _, _, _ => True
  | .op o k, post, db => ∀ r db', o.apply db = .ok (r, db') → (k r).wp post db'

/-- **`wp` is sound and complete for `run`.** -/
theorem wp_iff (t : Txn α) (post : α → Db → Prop) (db : Db) :
    t.wp post db ↔ ∀ a db', t.run db = .ok (a, db') → post a db' := by
  induction t generalizing db with
  | pure a => simp [wp]
  | abort why => simp [wp]
  | op o k ih =>
    simp only [wp, ih]
    constructor
    · intro h a db' hrun
      obtain ⟨r, db₁, ha, hk⟩ := run_op_ok_inv hrun
      exact h r db₁ ha a db' hk
    · intro h r db₁ ha a db' hk
      exact h a db' (by rw [run_op_ok _ ha]; exact hk)

theorem wp_mono {t : Txn α} {post post' : α → Db → Prop} {db : Db} (h : t.wp post db)
    (hpost : ∀ a db', post a db' → post' a db') : t.wp post' db :=
  (wp_iff t post' db).mpr fun a db' hrun => hpost a db' ((wp_iff t post db).mp h a db' hrun)

theorem wp_pure (a : α) (post : α → Db → Prop) (db : Db) :
    (Txn.pure a).wp post db ↔ post a db := .rfl

theorem wp_abort (why : String) (post : α → Db → Prop) (db : Db) :
    (Txn.abort why).wp post db ↔ True := .rfl

theorem wp_op (o : Op) (k : o.Ret → Txn α) (post : α → Db → Prop) (db : Db) :
    (Txn.op o k).wp post db ↔ ∀ r db', o.apply db = .ok (r, db') → (k r).wp post db' := .rfl

theorem wp_bind (t : Txn α) (f : α → Txn β) (post : β → Db → Prop) (db : Db) :
    (t.bind f).wp post db ↔ t.wp (fun a db' => (f a).wp post db') db := by
  induction t generalizing db with
  | pure a => rfl
  | abort why => rfl
  | op o k ih => simp only [bind, wp, ih]

theorem wp_map (f : α → β) (t : Txn α) (post : β → Db → Prop) (db : Db) :
    (f <$> t).wp post db ↔ t.wp (fun a db' => post (f a) db') db :=
  wp_bind t _ post db

theorem wp_ite (c : Prop) [Decidable c] (t e : Txn α) (post : α → Db → Prop) (db : Db) :
    (if c then t else e).wp post db ↔ if c then t.wp post db else e.wp post db := by
  split <;> rfl

/-! ## One lemma for each operation -/

theorem wp_read {o : Op} (hread : o.writes = false) (post : o.Ret → Db → Prop) (db : Db) :
    (Txn.op o Txn.pure).wp post db
      ↔ (o.valid = true ∧ db.holds o.table.name = true →
        post (o.onRows (db.rows o.table.name)).1 db) := by
  simp only [wp, Op.apply, hread]
  constructor
  · intro h hv
    exact h _ _ (by simp [hv.1, hv.2])
  · intro h r db' ha
    split at ha
    · next hv =>
      simp at ha; rw [← ha.1, ← ha.2]
      exact h (Bool.and_eq_true_iff.mp hv)
    · cases ha

theorem wp_get (t : Table) (key : Row) (post : Option Row → Db → Prop) (db : Db) :
    (Txn.get t key).wp post db
      ↔ ((Op.get t key).valid = true ∧ db.holds t.name = true →
        post ((db.rows t.name).find? (t.hasKey key)) db) :=
  wp_read (o := .get t key) rfl post db

theorem wp_getForUpdate (t : Table) (key : Row) (post : Option Row → Db → Prop) (db : Db) :
    (Txn.getForUpdate t key).wp post db
      ↔ ((Op.getForUpdate t key).valid = true ∧ db.holds t.name = true →
        post ((db.rows t.name).find? (t.hasKey key)) db) :=
  wp_read (o := .getForUpdate t key) rfl post db

theorem wp_scan (s : Scan) (post : List Row → Db → Prop) (db : Db) :
    (Txn.scan s).wp post db
      ↔ ((Op.scan s).valid = true ∧ db.holds s.table.name = true →
        post (s.run (db.rows s.table.name)) db) :=
  wp_read (o := .scan s) rfl post db

theorem wp_count (s : Scan) (post : Nat → Db → Prop) (db : Db) :
    (Txn.count s).wp post db
      ↔ ((Op.count s).valid = true ∧ db.holds s.table.name = true →
        post ((db.rows s.table.name).filter s.matches).length db) :=
  wp_read (o := .count s) rfl post db

theorem wp_scanCols (s : Scan) (cols : List Nat) (post : List Row → Db → Prop) (db : Db) :
    (Txn.scanCols s cols).wp post db
      ↔ ((Op.scanCols s cols).valid = true ∧ db.holds s.table.name = true →
        post ((s.run (db.rows s.table.name)).map fun r => cols.map (r.getD · .null)) db) :=
  wp_read (o := .scanCols s cols) rfl post db

theorem wp_lookup (t : Table) (i : Index) (vals : Row) (limit : Nat)
    (post : List Row → Db → Prop) (db : Db) :
    (Txn.lookup t i vals limit).wp post db
      ↔ ((Op.scan { table := t, index := some i, eq := vals, limit }).valid = true
        ∧ db.holds t.name = true → post (Scan.run { table := t, index := some i, eq := vals, limit } (db.rows t.name))
          db) :=
  wp_scan _ post db

theorem wp_insert (t : Table) (row : Row) (post : Bool → Db → Prop) (db : Db) :
    (Txn.insert t row).wp post db
      ↔ ∀ (b : Bool) db', (Op.insert t row).apply db = .ok (b, db') → post b db' := .rfl

theorem wp_update (t : Table) (row : Row) (post : Bool → Db → Prop) (db : Db) :
    (Txn.update t row).wp post db
      ↔ ∀ (b : Bool) db', (Op.update t row).apply db = .ok (b, db') → post b db' := .rfl

theorem wp_upsert (t : Table) (row : Row) (post : Bool → Db → Prop) (db : Db) :
    (Txn.upsert t row).wp post db
      ↔ ∀ (b : Bool) db', (Op.upsert t row).apply db = .ok (b, db') → post b db' := .rfl

theorem wp_delete (t : Table) (key : Row) (post : Bool → Db → Prop) (db : Db) :
    (Txn.delete t key).wp post db
      ↔ ∀ (b : Bool) db', (Op.delete t key).apply db = .ok (b, db') → post b db' := .rfl

end Txn

/-! ## One lemma for each operation of a typed table -/

namespace TableOf

variable {α : Type} (t : TableOf α)

theorem wp_decode (r : Row) (post : α → Db → Prop) (db : Db) :
    (t.decode r).wp post db ↔ ∀ a, t.ofRow r = some a → post a db := by
  unfold decode
  cases t.ofRow r <;> simp [Txn.wp]

/-- Rows decode to the values that read back from them, one each, in order. -/
theorem wp_mapM_decode (rows : List Row) (post : List α → Db → Prop) (db : Db) :
    (rows.mapM t.decode).wp post db ↔ ∀ as, rows.map t.ofRow = as.map some → post as db := by
  induction rows generalizing post with
  | nil => simp [List.mapM_nil, Txn.wp]
  | cons r rows ih =>
    simp only [List.mapM_cons, Txn.bind_eq, Txn.pure_eq, Txn.wp_bind, Txn.wp_pure, wp_decode, ih]
    constructor
    · intro h as has
      cases as with
      | nil => simp at has
      | cons a as =>
        simp only [List.map_cons, List.cons.injEq] at has
        exact h a has.1 as has.2
    · intro h a ha as has
      exact h (a :: as) (by simp [ha, has])

theorem wp_get (key : Row) (post : Option α → Db → Prop) (db : Db) :
    (t.get key).wp post db ↔ ((Op.get t.table key).valid = true ∧
      db.holds t.table.name = true →
      ((db.rows t.table.name).find? (t.table.hasKey key) = none → post none db)
        ∧ ∀ r, (db.rows t.table.name).find? (t.table.hasKey key) = some r
          → ∀ a, t.ofRow r = some a → post (some a) db) := by
  simp only [get, Txn.bind_eq, Txn.wp_bind, Txn.wp_get]
  cases (db.rows t.table.name).find? (t.table.hasKey key) <;>
    simp [Txn.wp_map, Txn.wp_pure, wp_decode]

theorem wp_getForUpdate (key : Row) (post : Option α → Db → Prop) (db : Db) :
    (t.getForUpdate key).wp post db ↔ ((Op.getForUpdate t.table key).valid = true ∧
      db.holds t.table.name = true →
      ((db.rows t.table.name).find? (t.table.hasKey key) = none → post none db)
        ∧ ∀ r, (db.rows t.table.name).find? (t.table.hasKey key) = some r
          → ∀ a, t.ofRow r = some a → post (some a) db) := by
  simp only [getForUpdate, Txn.bind_eq, Txn.wp_bind, Txn.wp_getForUpdate]
  cases (db.rows t.table.name).find? (t.table.hasKey key) <;>
    simp [Txn.wp_map, Txn.wp_pure, wp_decode]

theorem wp_scan (s : Scan) (post : List α → Db → Prop) (db : Db) :
    (t.scan s).wp post db ↔ ((Op.scan { s with table := t.table }).valid = true ∧
      db.holds t.table.name = true → ∀ as, (Scan.run { s with table := t.table } (db.rows t.table.name)).map t.ofRow
        = as.map some → post as db) := by
  simp only [scan, Txn.bind_eq, Txn.wp_bind, Txn.wp_scan, wp_mapM_decode]

theorem wp_count (s : Scan) (post : Nat → Db → Prop) (db : Db) :
    (t.count s).wp post db ↔ ((Op.count { s with table := t.table }).valid = true ∧
      db.holds t.table.name = true →
      post ((db.rows t.table.name).filter ({ s with table := t.table }).matches).length db) :=
  Txn.wp_count { s with table := t.table } post db

theorem wp_scanCols (s : Scan) (cols : List Nat) (post : List Row → Db → Prop) (db : Db) :
    (t.scanCols s cols).wp post db ↔ ((Op.scanCols { s with table := t.table } cols).valid = true ∧
      db.holds t.table.name = true →
      post ((Scan.run { s with table := t.table } (db.rows t.table.name)).map fun r => cols.map (r.getD · .null)) db) :=
  Txn.wp_scanCols { s with table := t.table } cols post db

theorem wp_lookup (i : Index) (vals : Row) (limit : Nat) (post : List α → Db → Prop)
    (db : Db) :
    (t.lookup i vals limit).wp post db
      ↔ ((Op.scan { table := t.table, index := some i, eq := vals, limit }).valid = true ∧
        db.holds t.table.name = true → ∀ as, (Scan.run { table := t.table, index := some i, eq := vals, limit }
            (db.rows t.table.name)).map t.ofRow = as.map some → post as db) := by
  simp only [lookup, Txn.bind_eq, Txn.wp_bind, Txn.wp_lookup, wp_mapM_decode]

theorem wp_insert (a : α) (post : Bool → Db → Prop) (db : Db) :
    (t.insert a).wp post db
      ↔ ∀ (b : Bool) db', (Op.insert t.table (t.toRow a)).apply db = .ok (b, db')
        → post b db' := .rfl

theorem wp_update (a : α) (post : Bool → Db → Prop) (db : Db) :
    (t.update a).wp post db
      ↔ ∀ (b : Bool) db', (Op.update t.table (t.toRow a)).apply db = .ok (b, db')
        → post b db' := .rfl

theorem wp_upsert (a : α) (post : Bool → Db → Prop) (db : Db) :
    (t.upsert a).wp post db
      ↔ ∀ (b : Bool) db', (Op.upsert t.table (t.toRow a)).apply db = .ok (b, db')
        → post b db' := .rfl

theorem wp_delete (key : Row) (post : Bool → Db → Prop) (db : Db) :
    (t.delete key).wp post db
      ↔ ∀ (b : Bool) db', (Op.delete t.table key).apply db = .ok (b, db') → post b db' := .rfl

/-! ## Every row of a table, across each operation of the table -/

section Every

variable {P : α → Prop} {db db' : Db} {b : Bool}

@[grind →] theorem Every.get (h : t.Every P db) {p : Row → Bool} {r : Row}
    (hr : (db.rows t.table.name).find? p = some r) {a : α} (ha : t.ofRow r = some a) : P a :=
  h r (List.mem_of_find?_eq_some hr) a ha

theorem Every.scan (h : t.Every P db) {s : Scan} {as : List α}
    (has : (s.run (db.rows t.table.name)).map t.ofRow = as.map some) : ∀ a ∈ as, P a := by
  intro a ha
  have hmem : some a ∈ (s.run (db.rows t.table.name)).map t.ofRow :=
    has ▸ List.mem_map_of_mem ha
  obtain ⟨r, hr, hra⟩ := List.mem_map.mp hmem
  have hsorted := List.mem_of_mem_take hr
  rw [List.mem_mergeSort] at hsorted
  exact h r (List.mem_filter.mp hsorted).1 a hra

private theorem Every.wrote {a : α} (ha : P a) (r : Row) (hr : some (t.toRow a) = some r) (a' : α)
    (ha' : t.ofRow r = some a') : P a' := by
  cases hr
  rw [t.ofRow_toRow] at ha'
  cases ha'
  exact ha

@[grind →] theorem Every.insert (h : t.Every P db) {a : α} (ha : P a)
    (happ : (Op.insert t.table (t.toRow a)).apply db = .ok (b, db')) : t.Every P db' :=
  t.every_apply (.insert t.table (t.toRow a)) (fun _ => rfl) (Every.wrote t ha) happ h

@[grind →] theorem Every.update (h : t.Every P db) {a : α} (ha : P a)
    (happ : (Op.update t.table (t.toRow a)).apply db = .ok (b, db')) : t.Every P db' :=
  t.every_apply (.update t.table (t.toRow a)) (fun _ => rfl) (Every.wrote t ha) happ h

@[grind →] theorem Every.upsert (h : t.Every P db) {a : α} (ha : P a)
    (happ : (Op.upsert t.table (t.toRow a)).apply db = .ok (b, db')) : t.Every P db' :=
  t.every_apply (.upsert t.table (t.toRow a)) (fun _ => rfl) (Every.wrote t ha) happ h

@[grind →] theorem Every.delete (h : t.Every P db) {key : Row}
    (happ : (Op.delete t.table key).apply db = .ok (b, db')) : t.Every P db' :=
  t.every_apply _ (fun _ => rfl) (fun _ hr => by cases hr) happ h

/-- An operation on a table of another name leaves every row of this one. -/
theorem Every.other (h : t.Every P db) {o : Op} (hname : o.table.name ≠ t.table.name)
    {r : o.Ret} (happ : o.apply db = .ok (r, db')) : t.Every P db' := by
  intro x hx
  rw [Op.rows_apply o happ] at hx
  split at hx
  · next hc => exact absurd hc.2.symm hname
  · exact h x hx

end Every

end TableOf

/-- The postcondition of a query's transaction is about the query's answer, at the database
left as it was. -/
theorem Query.wp_txn {α : Type} (q : Query α) (post : α → Db → Prop) (db : Db) :
    q.txn.wp post db ↔ ∀ a, q.run db = .ok a → post a db := by
  rw [Txn.wp_iff]
  constructor
  · intro h a ha
    exact h a db (q.run_txn_ok.mpr ⟨ha, rfl⟩)
  · intro h a db' hrun
    obtain ⟨ha, rfl⟩ := q.run_txn_ok.mp hrun
    exact h a ha

/-- A handler keeps an invariant when each request's transaction, at each context and from a
database that satisfies it, has it as a postcondition. -/
theorem Preserves.of_wp {Q A : Type} {h : Handler Q A} {I : Db → Prop}
    (hwp : ∀ c q db, I db → (h.txnAt c q).wp (fun _ db' => I db') db) : Preserves h I :=
  fun c q db a db' hI hrun => (Txn.wp_iff _ _ db).mp (hwp c q db hI) a db' hrun

/-- A handler keeps an invariant when each request that is not a query has it as a
postcondition at each context: a query keeps every invariant. -/
theorem Preserves.of_queries {Q A : Type} {h : Handler Q A} (queries : Queries h) {I : Db → Prop}
    (hwp : ∀ c q, queries q = none → ∀ db, I db → (h.txnAt c q).wp (fun _ db' => I db') db) :
    Preserves h I :=
  Preserves.of_wp fun c q db hI =>
    match hq : queries q with
    | none => hwp c q hq db hI
    | some r => r.property c ▸ (r.val.wp_txn _ db).mpr fun _ _ => hI

/--
`txn_wp [defs]` rewrites a goal about `Txn.wp` until it speaks of rows and tables only. It
unfolds the listed definitions (normally the handler and the transactions it calls) and rewrites
with the `wp` lemma of each way a transaction is built.
-/
syntax (name := txnWp) "txn_wp" (" [" Lean.Parser.Tactic.simpLemma,* "]")? : tactic

macro_rules
  | `(tactic| txn_wp [$defs,*]) => `(tactic|
      simp only [$defs,*, Txn.bind_eq, Txn.pure_eq, Txn.wp_pure, Txn.wp_abort, Txn.wp_bind,
        Txn.wp_map, Txn.wp_ite, Txn.wp_get, Txn.wp_getForUpdate, Txn.wp_scan, Txn.wp_count,
        Txn.wp_scanCols, Txn.wp_lookup, Txn.wp_insert, Txn.wp_update, Txn.wp_upsert,
        Txn.wp_delete, TableOf.wp_decode, TableOf.wp_get, TableOf.wp_getForUpdate,
        TableOf.wp_scan, TableOf.wp_count, TableOf.wp_scanCols, TableOf.wp_lookup,
        TableOf.wp_insert, TableOf.wp_update, TableOf.wp_upsert, TableOf.wp_delete,
        Query.bind_eq, Query.pure_eq, Query.txn_pure, Query.txn_abort, Query.txn_bind,
        Query.txn_map, Query.txn_ite, Query.txn_get, Query.txn_scan, Query.txn_count,
        Query.txn_scanCols, Query.txn_lookup, QueryOf.txn_decode, QueryOf.txn_get,
        QueryOf.txn_scan, QueryOf.txn_count, QueryOf.txn_scanCols, QueryOf.txn_lookup,
        implies_true, and_true, true_and])
  | `(tactic| txn_wp) => `(tactic| txn_wp [Txn.bind_eq])

end Lanes.Db
