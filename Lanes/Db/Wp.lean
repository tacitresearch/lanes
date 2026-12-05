/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Db.Columns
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
`bind`, `<$>`, `if`, each operation, and each operation of a typed table, key, or index. What is
left speaks of rows and tables only. A query's transaction (`Query.txn`) is first rewritten to
the transaction built the same way (`Lanes/Db/ReadOnlySound.lean`), or taken whole: its
postcondition is about its answer, at the database left as it was (`Query.wp_txn`).

- A read leaves the database as it was, and its lemma gives the answer as a function of the
  table's rows.
- A write's lemma gives the answer and the database after it as `Op.apply` does, which is what
  the lemmas of `Lanes/Db/Sound.lean` about a write take (`Op.rows_apply`, `Op.unique_apply`,
  `Op.others_apply`).
- A `match` whose arms are transactions is split automatically by `txn_wp`, and `txn_wp [...]
  using [helpers]` frames calls to helper transactions through `Txn.wp_mono`.
- Loops (`List.mapM`, `for x in xs do`) use `Txn.wp_mapM_inv`, `Txn.wp_mapM_keeps`, and
  `Txn.wp_forIn_list`.
- `txn_all [defs] using [helpers]` proves `Txn.All P t` structurally across `pure`, `abort`,
  `bind`, `map`, `if`, `match`, `mapM`, `forIn`, helper calls, and primitive operations.

An invariant on every row of a table (`TableOf.Every`) has one lemma for each operation of the
table, at the end of this file. Those of `get`, of the writes, of writes to another table, and of
unchanged rows (`Every.of_rows_eq`) are tagged for `grind`, which closes what `txn_wp` leaves of
such an invariant.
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

theorem wp_and {t : Txn α} {P Q : α → Db → Prop} {db : Db} :
    t.wp (fun a db' => P a db' ∧ Q a db') db ↔ t.wp P db ∧ t.wp Q db := by
  simp only [wp_iff]
  constructor
  · intro h
    exact ⟨fun a db' hr => (h a db' hr).1, fun a db' hr => (h a db' hr).2⟩
  · intro ⟨hp, hq⟩ a db' hr
    exact ⟨hp a db' hr, hq a db' hr⟩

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

theorem wp_seq (t : Txn α) (u : Unit → Txn β) (post : β → Db → Prop) (db : Db) :
    (SeqRight.seqRight t u).wp post db ↔ t.wp (fun _ db' => (u ()).wp post db') db :=
  wp_bind t _ post db

theorem wp_seqLeft (t : Txn α) (u : Unit → Txn β) (post : α → Db → Prop) (db : Db) :
    (SeqLeft.seqLeft t u).wp post db ↔ t.wp (fun a db' => (u ()).wp (fun _ db'' => post a db'') db') db := by
  change (t.bind fun a => (u ()).bind fun _ => Txn.pure a).wp post db ↔ _
  simp only [wp_bind, wp_pure]

theorem wp_mapConst (b : β) (t : Txn α) (post : β → Db → Prop) (db : Db) :
    (Functor.mapConst b t).wp post db ↔ t.wp (fun _ db' => post b db') db :=
  wp_bind t _ post db

theorem wp_discard (t : Txn α) (post : Unit → Db → Prop) (db : Db) :
    (discard t).wp post db ↔ t.wp (fun _ db' => post () db') db :=
  wp_bind t _ post db

theorem wp_ite (c : Prop) [Decidable c] (t e : Txn α) (post : α → Db → Prop) (db : Db) :
    (if c then t else e).wp post db ↔ if c then t.wp post db else e.wp post db := by
  split <;> rfl

theorem wp_dite (c : Prop) [Decidable c] (t : c → Txn α) (e : ¬ c → Txn α)
    (post : α → Db → Prop) (db : Db) :
    (if h : c then t h else e h).wp post db
      ↔ if h : c then (t h).wp post db else (e h).wp post db := by
  split <;> rfl

/-- Loop invariant for `List.mapM`: an invariant `I` preserved by each element plus an
elementwise postcondition `Q`. -/
theorem wp_mapM_inv (xs : List α) (f : α → Txn β) (I : Db → Prop) (Q : α → β → Prop) (db : Db)
    (hI : I db)
    (hstep : ∀ x ∈ xs, ∀ db₁, I db₁ → (f x).wp (fun b db₂ => I db₂ ∧ Q x b) db₁) :
    (xs.mapM f).wp (fun bs db' => I db' ∧ bs.length = xs.length ∧ ∀ p ∈ xs.zip bs, Q p.1 p.2) db := by
  induction xs generalizing db with
  | nil =>
    simp only [List.mapM_nil, pure_eq, wp_pure]
    exact ⟨hI, rfl, by simp⟩
  | cons x xs ih =>
    simp only [List.mapM_cons, bind_eq, pure_eq, wp_bind, wp_pure]
    refine wp_mono (hstep x List.mem_cons_self db hI) ?_
    intro b db₁ ⟨hI₁, hq⟩
    refine wp_mono (ih db₁ hI₁ fun y hy => hstep y (List.mem_cons_of_mem x hy)) ?_
    intro bs db₂ ⟨hI₂, hlen, hqs⟩
    refine ⟨hI₂, by simp [hlen], fun p hp => ?_⟩
    simp only [List.zip_cons_cons, List.mem_cons] at hp
    rcases hp with rfl | hp
    · exact hq
    · exact hqs p hp

theorem wp_mapM_keeps (xs : List α) (f : α → Txn β) (I : Db → Prop) (db : Db)
    (hI : I db) (hstep : ∀ x ∈ xs, ∀ db₁, I db₁ → (f x).wp (fun _ db₂ => I db₂) db₁) :
    (xs.mapM f).wp (fun _ db' => I db') db :=
  wp_mono (wp_mapM_inv xs f I (fun _ _ => True) db hI fun x hx db₁ h₁ =>
    wp_mono (hstep x hx db₁ h₁) fun _ _ h => ⟨h, trivial⟩) fun _ _ h => h.1

/-- Loop invariant for `for x in xs do ...` (`forIn` on `List`), supporting early `.done` exits. -/
theorem wp_forIn_list (xs : List α) (init : β) (f : α → β → Txn (ForInStep β))
    (Inv : β → Db → Prop) (post : β → Db → Prop) (db : Db)
    (hinit : Inv init db)
    (hstep : ∀ x ∈ xs, ∀ b db₁, Inv b db₁ →
      (f x b).wp (fun step db₂ =>
        match step with
        | .yield b' => Inv b' db₂
        | .done b' => post b' db₂) db₁)
    (hend : ∀ b db₁, Inv b db₁ → post b db₁) :
    (forIn xs init f).wp post db := by
  induction xs generalizing init db with
  | nil => exact hend init db hinit
  | cons x xs ih =>
    simp only [List.forIn_cons, bind_eq, wp_bind]
    refine wp_mono (hstep x List.mem_cons_self init db hinit) ?_
    intro step db₁ h₁
    cases step with
    | done b' => exact h₁
    | yield b' => exact ih b' db₁ h₁ fun y hy => hstep y (List.mem_cons_of_mem x hy)

/-- Shorthand for `wp_forIn_list` when the invariant depends only on the database. -/
theorem wp_forIn_list_keeps (xs : List α) (init : β) (f : α → β → Txn (ForInStep β))
    (I : Db → Prop) (db : Db) (hI : I db)
    (hstep : ∀ x ∈ xs, ∀ b db₁, I db₁ → (f x b).wp (fun _ db₂ => I db₂) db₁) :
    (forIn xs init f).wp (fun _ db' => I db') db :=
  wp_forIn_list xs init f (fun _ db' => I db') (fun _ db' => I db') db hI
    (fun x hx b db₁ h₁ => wp_mono (hstep x hx b db₁ h₁) fun step _ h₂ => by cases step <;> exact h₂)
    (fun _ _ h => h)

/-- Bridge `Txn.All` into `Txn.wp`: an invariant kept by every operation a transaction may ask
is a postcondition of the transaction. -/
theorem wp_of_all {P : Op → Prop} {t : Txn α} (ht : t.All P) {I : Db → Prop}
    (hI : ∀ o, P o → ∀ db r db', I db → o.apply db = .ok (r, db') → I db')
    {db : Db} (hdb : I db) : t.wp (fun _ db' => I db') db :=
  (wp_iff t _ db).mpr fun a db' hrun => ht.keeps hI db a db' hdb hrun

/-- Whole-table framing in `wp`: a transaction that never writes `name` leaves its rows as they were. -/
theorem wp_of_others_table {t : Txn α} {name : String}
    (ht : t.All fun o => o.writes = true → o.table.name ≠ name) (db : Db) :
    t.wp (fun _ db' => db'.rows name = db.rows name) db :=
  (wp_iff t _ db).mpr fun _ _ hrun => ht.others_table hrun

/-- Per-key framing in `wp`: a transaction that writes `tbl` only under keys `K` admits leaves
every other key's rows untouched. -/
theorem wp_of_others {t : Txn α} {tbl : Table} {K : Row → Prop}
    (ht : t.All (Op.WritesWithin tbl K)) (db : Db) :
    t.wp (fun _ db' => ∀ x, ¬ K (tbl.keyOf x) → (x ∈ db'.rows tbl.name ↔ x ∈ db.rows tbl.name)) db :=
  (wp_iff t _ db).mpr fun _ _ hrun _ hx => ht.others hrun hx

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

@[grind →] theorem Every.scan_mem (h : t.Every P db) {s : Scan} {as : List α}
    (has : (s.run (db.rows t.table.name)).map t.ofRow = as.map some) {a : α} (ha : a ∈ as) : P a :=
  Every.scan t h has a ha

@[grind →] theorem Every.scan_cons (h : t.Every P db) {s : Scan} {a : α} {as : List α}
    (has : (s.run (db.rows t.table.name)).map t.ofRow = (a :: as).map some) : P a :=
  Every.scan t h has a List.mem_cons_self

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
@[grind →] theorem Every.other (h : t.Every P db) {o : Op} (hname : o.table.name ≠ t.table.name)
    {r : o.Ret} (happ : o.apply db = .ok (r, db')) : t.Every P db' := by
  intro x hx
  rw [Op.rows_apply o happ] at hx
  split at hx
  · next hc => exact absurd hc.2.symm hname
  · exact h x hx

@[grind →] theorem Every.insert_other (h : t.Every P db) {tbl : Table} {row : Row}
    (hname : tbl.name ≠ t.table.name) (happ : (Op.insert tbl row).apply db = .ok (b, db')) :
    t.Every P db' :=
  Every.other t h (o := .insert tbl row) hname happ

@[grind →] theorem Every.update_other (h : t.Every P db) {tbl : Table} {row : Row}
    (hname : tbl.name ≠ t.table.name) (happ : (Op.update tbl row).apply db = .ok (b, db')) :
    t.Every P db' :=
  Every.other t h (o := .update tbl row) hname happ

@[grind →] theorem Every.upsert_other (h : t.Every P db) {tbl : Table} {row : Row}
    (hname : tbl.name ≠ t.table.name) (happ : (Op.upsert tbl row).apply db = .ok (b, db')) :
    t.Every P db' :=
  Every.other t h (o := .upsert tbl row) hname happ

@[grind →] theorem Every.delete_other (h : t.Every P db) {tbl : Table} {key : Row}
    (hname : tbl.name ≠ t.table.name) (happ : (Op.delete tbl key).apply db = .ok (b, db')) :
    t.Every P db' :=
  Every.other t h (o := .delete tbl key) hname happ

@[grind →] theorem Every.of_rows_eq (h : t.Every P db)
    (heq : db'.rows t.table.name = db.rows t.table.name) : t.Every P db' := by
  intro x hx
  exact h x (heq ▸ hx)

end Every

theorem scanCol_all {β : Type} (col : ColOf t β) (s : Scan) {P : Op → Prop}
    (h : P (.scanCols { s with table := t.table } [col.index])) : (t.scanCol col s).All P :=
  Txn.All.bind (t.scanCols_all s [col.index] h) fun rows =>
    Txn.All.mapM _ (fun r => by
      cases r with
      | nil => exact .abort _
      | cons v rest =>
        cases rest with
        | nil =>
          dsimp only
          cases col.read v with
          | none => exact .abort _
          | some b => exact .pure b
        | cons _ _ => exact .abort _) rows

theorem wp_scanCol {β : Type} (col : ColOf t β) (s : Scan) (post : List β → Db → Prop)
    (db : Db) :
    (t.scanCol col s).wp post db ↔
      ((Op.scanCols { s with table := t.table } [col.index]).valid = true ∧
        db.holds t.table.name = true →
        ∀ bs : List β,
          ((Scan.run { s with table := t.table } (db.rows t.table.name)).map fun r =>
            col.read (r.getD col.index .null)) = bs.map some →
          post bs db) := by
  unfold scanCol
  simp only [Txn.bind_eq, Txn.wp_bind, wp_scanCols]
  let dec : Row → Txn β := fun
    | [v] => match col.read v with
      | some b => Txn.pure b
      | none => Txn.abort s!"column {col.index} of {t.table.name} does not decode"
    | _ => Txn.abort s!"column {col.index} of {t.table.name} returned wrong width"
  have hdec : ∀ (rows : List Row) (p : List β → Db → Prop),
      ((rows.map fun (r : Row) => [r.getD col.index .null]).mapM dec).wp p db ↔
        ∀ bs : List β, (rows.map fun r => col.read (r.getD col.index .null)) = bs.map some →
          p bs db := by
    intro rows p
    induction rows generalizing p with
    | nil =>
      simp only [List.map_nil, List.mapM_nil, Txn.pure_eq, Txn.wp_pure]
      constructor
      · intro h bs hbs
        cases bs with
        | nil => exact h
        | cons _ _ => simp at hbs
      · intro h; exact h [] rfl
    | cons r rows ih =>
      simp only [List.map_cons, List.mapM_cons, Txn.bind_eq, Txn.pure_eq, Txn.wp_bind, Txn.wp_pure]
      have hhead : dec [r.getD col.index .null] =
          match col.read (r.getD col.index .null) with
          | some b => Txn.pure b
          | none => Txn.abort s!"column {col.index} of {t.table.name} does not decode" := rfl
      rw [hhead]
      cases hval : col.read (r.getD col.index .null) with
      | none =>
        simp only [Txn.wp_abort]
        constructor
        · intro _ bs hbs
          cases bs with
          | nil => simp at hbs
          | cons b bs => simp at hbs
        · intro _; trivial
      | some b =>
        simp only [Txn.wp_pure, ih]
        constructor
        · intro h bs hbs
          cases bs with
          | nil => exact absurd hbs (List.cons_ne_nil _ _)
          | cons b' bs =>
            rw [List.map_cons, List.cons.injEq, Option.some.injEq] at hbs
            exact hbs.1 ▸ h bs hbs.2
        · intro h bs hbs
          exact h (b :: bs) (by rw [List.map_cons, hbs])
  exact imp_congr_right fun _ => hdec _ _

end TableOf

theorem QueryOf.txn_scanCol {α β : Type} (t : TableOf α) (col : ColOf t β) (s : Scan) :
    (t.query.scanCol col s).txn = t.scanCol col s := by
  simp only [QueryOf.scanCol, TableOf.scanCol, Query.bind_eq, Query.txn_bind, QueryOf.txn_scanCols,
    Query.txn_mapM, Txn.bind_eq, QueryOf.query_of]
  congr 1
  funext rows
  congr 1
  funext r
  cases r with
  | nil => rfl
  | cons v rest =>
    cases rest with
    | nil =>
      dsimp only
      cases col.read v <;> rfl
    | cons _ _ => rfl

/-! ## Typed primary keys and secondary indexes in `Txn.All` and `Txn.wp` -/

namespace KeyOf

variable {α κ : Type} {t : TableOf α} (k : KeyOf t κ)

theorem get_all {P : Op → Prop} (key : κ) (h : P (.get t.table (k.encode key))) :
    (k.get key).All P :=
  t.get_all (k.encode key) h

theorem getForUpdate_all {P : Op → Prop} (key : κ) (h : P (.getForUpdate t.table (k.encode key))) :
    (k.getForUpdate key).All P :=
  t.getForUpdate_all (k.encode key) h

theorem delete_all {P : Op → Prop} (key : κ) (h : P (.delete t.table (k.encode key))) :
    (k.delete key).All P :=
  t.delete_all (k.encode key) h

theorem getMany_all [Scalar κ] {P : Op → Prop} (keys : List κ)
    (limit : Nat := min keys.length Scan.limit_max) (order : Order := .asc)
    (h : ∀ vs, k.singleValues keys = some vs →
      P (.scan { table := t.table, mem := some (0, vs), order, limit })) :
    (k.getMany keys limit order).All P := by
  unfold getMany
  cases hv : k.singleValues keys with
  | none => exact .abort _
  | some vs => exact t.scan_all _ (h vs hv)

theorem wp_get (key : κ) (post : Option α → Db → Prop) (db : Db) :
    (k.get key).wp post db ↔ (t.get (k.encode key)).wp post db := .rfl

theorem wp_getForUpdate (key : κ) (post : Option α → Db → Prop) (db : Db) :
    (k.getForUpdate key).wp post db ↔ (t.getForUpdate (k.encode key)).wp post db := .rfl

theorem wp_delete (key : κ) (post : Bool → Db → Prop) (db : Db) :
    (k.delete key).wp post db ↔ (t.delete (k.encode key)).wp post db := .rfl

theorem wp_getMany [Scalar κ] (keys : List κ) (limit : Nat := min keys.length Scan.limit_max)
    (order : Order := .asc) (post : List α → Db → Prop) (db : Db) :
    (k.getMany keys limit order).wp post db ↔
      ∀ vs, k.singleValues keys = some vs →
        (t.scan { table := t.table, mem := some (0, vs), order, limit }).wp post db := by
  unfold getMany
  cases k.singleValues keys <;> simp [Txn.wp_abort]

theorem txn_queryGet (key : κ) : (k.queryGet key).txn = k.get key :=
  QueryOf.txn_get t (k.encode key)

theorem txn_queryGetMany [Scalar κ] (keys : List κ) (limit : Nat := min keys.length Scan.limit_max)
    (order : Order := .asc) :
    (k.queryGetMany keys limit order).txn = k.getMany keys limit order := by
  unfold queryGetMany getMany
  cases k.singleValues keys with
  | none => rfl
  | some vs => exact QueryOf.txn_scan t _

end KeyOf

namespace IndexOf

variable {α κ lead : Type} {t : TableOf α} (idx : IndexOf t κ lead)

theorem lookup_all {P : Op → Prop} (vals : κ) (limit : Nat)
    (h : P (.scan { table := t.table, index := some idx.index, eq := idx.encode vals, limit })) :
    (idx.lookup vals limit).All P :=
  t.lookup_all idx.index (idx.encode vals) limit h

theorem count_all {P : Op → Prop} (vals : κ)
    (h : P (.count { table := t.table, index := some idx.index, eq := idx.encode vals, limit := 0 })) :
    (idx.count vals).All P :=
  t.count_all _ h

theorem scanIn_all {P : Op → Prop} (vals : List lead) (limit : Nat)
    (order : Order := .asc) (orderIndex : Option Index := none)
    (h : ∀ col, idx.index.columns.head? = some col →
      P (.scan { table := t.table, index := orderIndex, mem := some (col, vals.map idx.encodeLead),
                 order, limit })) :
    (idx.scanIn vals limit order orderIndex).All P := by
  unfold scanIn
  cases hc : idx.index.columns.head? with
  | none => exact .abort _
  | some col => exact t.scan_all _ (h col hc)

theorem wp_lookup (vals : κ) (limit : Nat) (post : List α → Db → Prop) (db : Db) :
    (idx.lookup vals limit).wp post db ↔ (t.lookup idx.index (idx.encode vals) limit).wp post db := .rfl

theorem wp_count (vals : κ) (post : Nat → Db → Prop) (db : Db) :
    (idx.count vals).wp post db
      ↔ (t.count { table := t.table, index := some idx.index, eq := idx.encode vals, limit := 0 }).wp post db := .rfl

theorem wp_scanIn (vals : List lead) (limit : Nat) (order : Order := .asc)
    (orderIndex : Option Index := none) (post : List α → Db → Prop) (db : Db) :
    (idx.scanIn vals limit order orderIndex).wp post db ↔
      ∀ col, idx.index.columns.head? = some col →
        (t.scan { table := t.table, index := orderIndex, mem := some (col, vals.map idx.encodeLead),
                  order, limit }).wp post db := by
  unfold scanIn
  cases idx.index.columns.head? <;> simp [Txn.wp_abort]

theorem txn_queryLookup (vals : κ) (limit : Nat) :
    (idx.queryLookup vals limit).txn = idx.lookup vals limit :=
  QueryOf.txn_lookup t idx.index (idx.encode vals) limit

theorem txn_queryCount (vals : κ) : (idx.queryCount vals).txn = idx.count vals :=
  QueryOf.txn_count t _

theorem txn_queryScanIn (vals : List lead) (limit : Nat)
    (order : Order := .asc) (orderIndex : Option Index := none) :
    (idx.queryScanIn vals limit order orderIndex).txn = idx.scanIn vals limit order orderIndex := by
  unfold queryScanIn scanIn
  cases idx.index.columns.head? with
  | none => rfl
  | some col => exact QueryOf.txn_scan t _

end IndexOf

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

/-! ## `Txn.All` combinators and the `txn_all` and `txn_wp` tactics -/

namespace Txn.All

variable {α β : Type} {P : Op → Prop}

theorem seq {t : Txn α} {u : Unit → Txn β} (ht : t.All P) (hu : (u ()).All P) :
    (SeqRight.seqRight t u).All P :=
  bind ht fun _ => hu

theorem seqLeft {t : Txn α} {u : Unit → Txn β} (ht : t.All P) (hu : (u ()).All P) :
    (SeqLeft.seqLeft t u).All P :=
  bind ht fun a => bind hu fun _ => .pure a

theorem mapConst (b : β) {t : Txn α} (ht : t.All P) : (Functor.mapConst b t).All P :=
  map (fun _ => b) ht

theorem discard {t : Txn α} (ht : t.All P) : (Functor.discard t).All P :=
  map (fun _ => ()) ht

theorem get (t : Table) (key : Row) (h : P (.get t key)) : (Txn.get t key).All P := .single h
theorem getForUpdate (t : Table) (key : Row) (h : P (.getForUpdate t key)) :
    (Txn.getForUpdate t key).All P := .single h
theorem scan (s : Scan) (h : P (.scan s)) : (Txn.scan s).All P := .single h
theorem count (s : Scan) (h : P (.count s)) : (Txn.count s).All P := .single h
theorem scanCols (s : Scan) (cols : List Nat) (h : P (.scanCols s cols)) :
    (Txn.scanCols s cols).All P := .single h
theorem lookup (t : Table) (i : Index) (vals : Row) (limit : Nat)
    (h : P (.scan { table := t, index := some i, eq := vals, limit })) :
    (Txn.lookup t i vals limit).All P := .single h
theorem insert (t : Table) (row : Row) (h : P (.insert t row)) : (Txn.insert t row).All P := .single h
theorem update (t : Table) (row : Row) (h : P (.update t row)) : (Txn.update t row).All P := .single h
theorem upsert (t : Table) (row : Row) (h : P (.upsert t row)) : (Txn.upsert t row).All P := .single h
theorem delete (t : Table) (key : Row) (h : P (.delete t key)) : (Txn.delete t key).All P := .single h

end Txn.All

syntax (name := txnAllTry) "txn_all_try" " [" term,* "]" : tactic

macro_rules
  | `(tactic| txn_all_try []) => `(tactic| fail)
  | `(tactic| txn_all_try [$h]) => `(tactic| apply $h)
  | `(tactic| txn_all_try [$h, $hs,*]) => `(tactic| first | apply $h | txn_all_try [$hs,*])

syntax (name := txnAllStep) "txn_all_step" (" [" term,* "]")? : tactic

macro_rules
  | `(tactic| txn_all_step [$hs,*]) => `(tactic|
      try (
        with_reducible change Txn.All _ _
        first
        | assumption
        | (txn_all_try [$hs,*] <;> txn_all_step [$hs,*])
        | exact Txn.All.pure _
        | exact Txn.All.abort _
        | exact TableOf.decode_all _ _
        | apply KeyOf.get_all
        | apply KeyOf.getForUpdate_all
        | apply KeyOf.delete_all
        | apply KeyOf.getMany_all
        | apply IndexOf.lookup_all
        | apply IndexOf.count_all
        | apply IndexOf.scanIn_all
        | apply TableOf.get_all
        | apply TableOf.getForUpdate_all
        | apply TableOf.scan_all
        | apply TableOf.count_all
        | apply TableOf.scanCols_all
        | apply TableOf.scanCol_all
        | apply TableOf.lookup_all
        | apply TableOf.insert_all
        | apply TableOf.update_all
        | apply TableOf.upsert_all
        | apply TableOf.delete_all
        | apply Txn.All.get
        | apply Txn.All.getForUpdate
        | apply Txn.All.scan
        | apply Txn.All.count
        | apply Txn.All.scanCols
        | apply Txn.All.lookup
        | apply Txn.All.insert
        | apply Txn.All.update
        | apply Txn.All.upsert
        | apply Txn.All.delete
        | (refine Txn.All.bind ?_ fun _ => ?_ <;> txn_all_step [$hs,*])
        | (refine Txn.All.map _ ?_; txn_all_step [$hs,*])
        | (refine Txn.All.mapConst _ ?_; txn_all_step [$hs,*])
        | (refine Txn.All.discard ?_; txn_all_step [$hs,*])
        | (refine Txn.All.seq ?_ ?_ <;> txn_all_step [$hs,*])
        | (refine Txn.All.seqLeft ?_ ?_ <;> txn_all_step [$hs,*])
        | (refine Txn.All.mapM _ (fun _ => ?_) _; txn_all_step [$hs,*])
        | (refine Txn.All.forIn_list _ (fun _ _ => ?_) _ _; txn_all_step [$hs,*])
        | (split <;> txn_all_step [$hs,*])
        | (dsimp only; split <;> txn_all_step [$hs,*])))
  | `(tactic| txn_all_step) => `(tactic| txn_all_step [])

/--
`txn_all [defs] using [helpers]` proves `Txn.All P t` by unfolding `defs`, rewriting embedded
queries into transactions, and recursively decomposing `pure`, `abort`, `bind`, `map`, `discard`,
`if`, `match`, `mapM`, `forIn`, helper calls in `helpers`, and primitive table/key/index/raw
operations. Non-`Txn.All` leaf obligations (such as `P op`) are left for the caller.
-/
syntax (name := txnAll) "txn_all" (" [" Lean.Parser.Tactic.simpLemma,* "]")?
  (" using" " [" term,* "]")? : tactic

macro_rules
  | `(tactic| txn_all [$defs,*] using [$hs,*]) => `(tactic|
      (try simp only [$defs,*, Txn.bind_eq, Txn.pure_eq, Query.bind_eq, Query.pure_eq,
        Query.txn_pure, Query.txn_abort, Query.txn_bind, Query.txn_map, Query.txn_seq,
        Query.txn_seqLeft, Query.txn_ite, Query.txn_dite, Query.txn_get, Query.txn_scan,
        Query.txn_count, Query.txn_scanCols, Query.txn_lookup, QueryOf.txn_decode,
        QueryOf.txn_get, QueryOf.txn_scan, QueryOf.txn_count, QueryOf.txn_scanCols,
        QueryOf.txn_scanCol, QueryOf.txn_lookup, KeyOf.txn_queryGet, KeyOf.txn_queryGetMany,
        IndexOf.txn_queryLookup, IndexOf.txn_queryCount, IndexOf.txn_queryScanIn];
       txn_all_step [$hs,*]))
  | `(tactic| txn_all [$defs,*]) => `(tactic| txn_all [$defs,*] using [])
  | `(tactic| txn_all using [$hs,*]) => `(tactic| txn_all [Txn.bind_eq] using [$hs,*])
  | `(tactic| txn_all) => `(tactic| txn_all [Txn.bind_eq] using [])

syntax (name := txnWpNorm) "txn_wp_norm" (" [" Lean.Parser.Tactic.simpLemma,* "]")? : tactic

macro_rules
  | `(tactic| txn_wp_norm [$defs,*]) => `(tactic|
      try simp only [$defs,*, Txn.bind_eq, Txn.pure_eq, Txn.wp_pure, Txn.wp_abort, Txn.wp_bind,
        Txn.wp_map, Txn.wp_mapConst, Txn.wp_discard, Txn.wp_seq, Txn.wp_seqLeft, Txn.wp_ite,
        Txn.wp_dite, Txn.wp_get, Txn.wp_getForUpdate, Txn.wp_scan, Txn.wp_count, Txn.wp_scanCols,
        Txn.wp_lookup, Txn.wp_insert, Txn.wp_update, Txn.wp_upsert, Txn.wp_delete,
        TableOf.wp_decode, TableOf.wp_get, TableOf.wp_getForUpdate, TableOf.wp_scan,
        TableOf.wp_count, TableOf.wp_scanCols, TableOf.wp_scanCol, TableOf.wp_lookup,
        TableOf.wp_insert, TableOf.wp_update, TableOf.wp_upsert, TableOf.wp_delete, KeyOf.wp_get,
        KeyOf.wp_getForUpdate, KeyOf.wp_delete, KeyOf.wp_getMany, IndexOf.wp_lookup,
        IndexOf.wp_count, IndexOf.wp_scanIn, Query.bind_eq, Query.pure_eq, Query.txn_pure,
        Query.txn_abort, Query.txn_bind, Query.txn_map, Query.txn_seq, Query.txn_seqLeft,
        Query.txn_ite, Query.txn_dite, Query.txn_get, Query.txn_scan, Query.txn_count,
        Query.txn_scanCols, Query.txn_lookup, QueryOf.txn_decode, QueryOf.txn_get,
        QueryOf.txn_scan, QueryOf.txn_count, QueryOf.txn_scanCols, QueryOf.txn_scanCol,
        QueryOf.txn_lookup, KeyOf.txn_queryGet, KeyOf.txn_queryGetMany,
        IndexOf.txn_queryLookup, IndexOf.txn_queryCount, IndexOf.txn_queryScanIn, implies_true,
        and_true, true_and])
  | `(tactic| txn_wp_norm) => `(tactic| txn_wp_norm [Txn.bind_eq])

syntax (name := txnWpTry) "txn_wp_try" " [" term,* "]" : tactic

macro_rules
  | `(tactic| txn_wp_try []) => `(tactic| fail)
  | `(tactic| txn_wp_try [$h]) =>
      `(tactic| refine Txn.wp_mono
          (by apply $h; all_goals first | assumption | (repeat (cases ‹_ ∧ _›); subst_vars; assumption))
          (fun _ _ _ => ?_))
  | `(tactic| txn_wp_try [$h, $hs,*]) =>
      `(tactic| first
        | refine Txn.wp_mono
            (by apply $h; all_goals first | assumption | (repeat (cases ‹_ ∧ _›); subst_vars; assumption))
            (fun _ _ _ => ?_)
        | txn_wp_try [$hs,*])

syntax (name := txnWpCont) "txn_wp_cont" (" [" term,* "]")? : tactic

macro_rules
  | `(tactic| txn_wp_cont [$hs,*]) => `(tactic|
      focus
        first
        | (with_reducible change Txn.wp _ _ _
           first
           | (txn_wp_try [$hs,*]; txn_wp_norm; (try txn_wp_cont [$hs,*]))
           | (split <;> (txn_wp_norm; (try txn_wp_cont [$hs,*])))
           | (dsimp only; split <;> (txn_wp_norm; (try txn_wp_cont [$hs,*]))))
        | (intro _; txn_wp_cont [$hs,*])
        | (with_reducible change _ ∧ _; refine ⟨?_, ?_⟩;
           first
           | (rotate_left; (try txn_wp_cont [$hs,*]); rotate_right; txn_wp_cont [$hs,*])
           | (rotate_left; txn_wp_cont [$hs,*]; rotate_right))
        | (with_reducible change ite _ _ _; split;
           first
           | (rotate_left; (try txn_wp_cont [$hs,*]); rotate_right; txn_wp_cont [$hs,*])
           | (rotate_left; txn_wp_cont [$hs,*]; rotate_right))
        | (with_reducible change dite _ _ _; split;
           first
           | (rotate_left; (try txn_wp_cont [$hs,*]); rotate_right; txn_wp_cont [$hs,*])
           | (rotate_left; txn_wp_cont [$hs,*]; rotate_right)))
  | `(tactic| txn_wp_cont) => `(tactic| txn_wp_cont [])

/--
`txn_wp [defs] using [helpers]` rewrites a goal about `Txn.wp` until it speaks of rows and tables
only. It unfolds the listed definitions (normally the handler and the transactions it calls),
rewrites with the `wp` lemma of each way a transaction is built, splits `match`es whose arms are
transactions, and frames helper calls whose `wp` specs are listed in `using [helpers]`.
-/
syntax (name := txnWp) "txn_wp" (" [" Lean.Parser.Tactic.simpLemma,* "]")?
  (" using" " [" term,* "]")? : tactic

macro_rules
  | `(tactic| txn_wp [$defs,*] using [$hs,*]) => `(tactic|
      (txn_wp_norm [$defs,*]; try txn_wp_cont [$hs,*]))
  | `(tactic| txn_wp [$defs,*]) => `(tactic| txn_wp [$defs,*] using [])
  | `(tactic| txn_wp using [$hs,*]) => `(tactic| txn_wp [Txn.bind_eq] using [$hs,*])
  | `(tactic| txn_wp) => `(tactic| txn_wp [Txn.bind_eq] using [])

end Lanes.Db
