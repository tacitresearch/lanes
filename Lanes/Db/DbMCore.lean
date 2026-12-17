/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Data.Int64
public import Lanes.Data.Moment
public import Lanes.Db.Retry
public import Lanes.Db.Columns
public import Lanes.Db.Footprint
public import Lanes.Db.TableMap

/-!
# Queries and transactions: `DbM`, `QueryM`, `TxnM`

Every read and write of an application's database is a value: a read-only query is a
`QueryM Db E α`, a `SERIALIZABLE` transaction is a `TxnM Db E α`, and `E` is the application's
typed abort (`DbM.abort e` rolls the transaction back; `Empty` when nothing aborts). A store runs
them in memory, on SQLite or on PostgreSQL; the model check and the tests run the same values over
typed state (`DbM.run`); proofs step through them with `db_wp` (`Lanes/Db/DbMSound.lean`).

Use it for:

- a table's rows: the `TableRef` that `lanes_data schema` generates for each table
  (`<S>.<f>Ref`, `docs/SCHEMA.md`) and its steps in `Lanes.Db.DbM` (`get`, `scanWhere`,
  `insert`, `upsert`, `patch`, `modify`, `deleteWhere` and the rest), filtered and ordered by
  typed `Column` clauses (`Column.eq`, `Column.lt`, `WhereClause.and`, `Column.desc`);
- a query inside a transaction: `DbM.liftQuery`, which is also the `MonadLift` instance, so a
  `QueryM Db E α` is read with `←` in a `TxnM Db E`; a read that cannot abort, a
  `QueryM Db Empty α`, is read with `←` in a transaction or query of any error type
  (`DbM.liftTotal`); `DbM.mapError` changes an abort's type;
- several reads in one round trip: `DbM.both`, `DbM.both3`, `DbM.both4`;
- the time and a new id: `DbM.nowMs` and `DbM.freshId` (which keeps its value when the
  transaction is retried);
- the commands an application writes with: a `CmdHandler`, each command its `TxnM`.

Instead of: SQL text, a transaction or retry loop of your own, the `IO` clock, or a counter for
ids. Acting once per request is `Lanes.Db.Idempotency`; work done after the commit is
`Lanes.Db.Jobs`.

## The parts

Production single effect-indexed database monad `DbM (.read | .write) Db E α` (`QueryM`, `TxnM`)
over a state stored as tables (`Tables`), whose steps (`ReadOp`, `WriteOp`) carry the proof that
their SQL agrees with their Lean semantics (`ReadSpec.Sound`, `WriteSpec.Sound`); typed SQL clause
ASTs (`WhereClause`, `OrderBy`, `SetClause`, `KeysetOrder`, `KeysetCursor`) built from `Column`, `TableRef` lenses
carrying `TableCodec` and their place in `DbState.Stores`, `Moment`/`nowMs`, lazy retry-memoized
`freshId`, read-only applicative `both` pipelining, and the indexed write interface
(`CmdHandler`, `Runner`). `Lanes/Db/DbM.lean` builds the operations;
weakest preconditions, `db_wp` and `DbM.runViaSql_eq_run` live in `Lanes/Db/DbMSound.lean`.
-/

@[expose] public section

namespace Lanes.Db

/-! ## Value / Scalar comparison lemmas for typed SQL clause soundness -/

private theorem byteArray_compare_eq_iff (a b : ByteArray) :
    (Ord.compare a b == .eq) = (a == b) := by
  cases h : Ord.compare a b with
  | eq =>
    have heq : a = b := Std.LawfulEqOrd.eq_of_compare h
    simp [heq]
  | lt =>
    have hne : a ≠ b := fun he => by
      subst he
      have : Ord.compare a a = .eq := Std.ReflOrd.compare_self
      rw [this] at h; cases h
    simp [beq_eq_false_iff_ne.mpr hne]
  | gt =>
    have hne : a ≠ b := fun he => by
      subst he
      have : Ord.compare a a = .eq := Std.ReflOrd.compare_self
      rw [this] at h; cases h
    simp [beq_eq_false_iff_ne.mpr hne]

private theorem string_compare_eq_iff (a b : String) :
    (Ord.compare a b == .eq) = (a == b) := by
  cases h : Ord.compare a b with
  | eq =>
    have heq : a = b := Std.LawfulEqOrd.eq_of_compare h
    simp [heq]
  | lt =>
    have hne : a ≠ b := fun he => by
      subst he
      have : Ord.compare a a = .eq := Std.ReflOrd.compare_self
      rw [this] at h; cases h
    simp [beq_eq_false_iff_ne.mpr hne]
  | gt =>
    have hne : a ≠ b := fun he => by
      subst he
      have : Ord.compare a a = .eq := Std.ReflOrd.compare_self
      rw [this] at h; cases h
    simp [beq_eq_false_iff_ne.mpr hne]

private theorem int_compare_eq_iff (a b : Int) :
    (Ord.compare a b == .eq) = (a == b) := by
  cases h : Ord.compare a b with
  | eq =>
    have heq : a = b := Std.LawfulEqOrd.eq_of_compare h
    simp [heq]
  | lt =>
    have hne : a ≠ b := fun he => by
      subst he
      have : Ord.compare a a = .eq := Std.ReflOrd.compare_self
      rw [this] at h; cases h
    simp [beq_eq_false_iff_ne.mpr hne]
  | gt =>
    have hne : a ≠ b := fun he => by
      subst he
      have : Ord.compare a a = .eq := Std.ReflOrd.compare_self
      rw [this] at h; cases h
    simp [beq_eq_false_iff_ne.mpr hne]

private theorem val_compare_eq_iff (a b : Sql.Value) : (a.compare b == .eq) = (a == b) := by
  cases a with
  | null => cases b <;> rfl
  | int x =>
    cases b with
    | int y =>
      simp only [Sql.Value.compare, int_compare_eq_iff]
      by_cases hxy : x = y
      · subst hxy; simp
      · have hne : x.toInt ≠ y.toInt := fun h => hxy (Int64.toInt_inj.mp h)
        simp [beq_eq_false_iff_ne.mpr hne, hxy]
    | null | bytes _ | text _ | bool _ => rfl
  | bytes x =>
    cases b with
    | bytes y =>
      simp only [Sql.Value.compare, byteArray_compare_eq_iff]
      by_cases hxy : x = y
      · subst hxy; simp
      · have hne : Sql.Value.bytes x ≠ Sql.Value.bytes y := fun h => hxy (Sql.Value.bytes.inj h)
        simp [beq_eq_false_iff_ne.mpr hxy, beq_eq_false_iff_ne.mpr hne]
    | null | int _ | text _ | bool _ => rfl
  | text x =>
    cases b with
    | text y =>
      simp only [Sql.Value.compare, string_compare_eq_iff]
      by_cases hxy : x = y
      · subst hxy; simp
      · have hne : Sql.Value.text x ≠ Sql.Value.text y := fun h => hxy (Sql.Value.text.inj h)
        simp [beq_eq_false_iff_ne.mpr hxy, beq_eq_false_iff_ne.mpr hne]
    | null | int _ | bytes _ | bool _ => rfl
  | bool x =>
    cases b with
    | bool y => cases x <;> cases y <;> rfl
    | null | int _ | bytes _ | text _ => rfl

theorem Scalar.toValue_inj {α : Type} [Scalar α] {a b : α}
    (h : Scalar.toValue a = Scalar.toValue b) : a = b := by
  have h1 := Scalar.ofValue_toValue a
  rw [h, Scalar.ofValue_toValue] at h1
  exact Option.some.inj h1.symm

theorem Scalar.toValue_beq {α : Type} [Scalar α] [BEq α] [LawfulBEq α] (a b : α) :
    (Scalar.toValue a == Scalar.toValue b) = (a == b) := by
  by_cases h : a = b
  · subst h; simp
  · have hne : Scalar.toValue a ≠ Scalar.toValue b := fun he => h (Scalar.toValue_inj he)
    simp [beq_eq_false_iff_ne.mpr h, beq_eq_false_iff_ne.mpr hne]

/-! ## Typed SQL-lowerable `WhereClause`, `OrderBy`, `SetClause`, `KeysetCursor` -/

/-- A typed SQL `WHERE` predicate over rows of `t` carrying both its lowerable `Sql.Where` AST and
its pure Lean evaluator `eval`, with a proved soundness invariant `sound` tying them together. -/
structure WhereClause {V : Type} (t : TableCodec K V) where
  sql : Sql.Where
  eval : V → Bool
  sound : ∀ v, sql.holds (t.toRow v) = eval v

namespace WhereClause

def true_ {K V : Type} {t : TableCodec K V} : WhereClause t where
  sql := .true_
  eval _ := true
  sound _ := rfl

def and {K V : Type} {t : TableCodec K V} (a b : WhereClause t) : WhereClause t where
  sql := .and a.sql b.sql
  eval v := a.eval v && b.eval v
  sound v := by simp [Sql.Where.holds, a.sound, b.sound]

def or {K V : Type} {t : TableCodec K V} (a b : WhereClause t) : WhereClause t where
  sql := .or a.sql b.sql
  eval v := a.eval v || b.eval v
  sound v := by simp [Sql.Where.holds, a.sound, b.sound]

def not {K V : Type} {t : TableCodec K V} (a : WhereClause t) : WhereClause t where
  sql := .not a.sql
  eval v := !(a.eval v)
  sound v := by simp [Sql.Where.holds, a.sound]

section Eval
variable {K V : Type} {t : TableCodec K V} (a b : WhereClause t) (v : V)
@[simp] theorem true__eval : (true_ : WhereClause t).eval v = true := rfl
/-- `true_` as a predicate: every row passes. -/
theorem true__eval_fun : (true_ : WhereClause t).eval = fun _ => true := rfl
@[simp] theorem and_eval : (a.and b).eval v = (a.eval v && b.eval v) := rfl
@[simp] theorem or_eval : (a.or b).eval v = (a.eval v || b.eval v) := rfl
@[simp] theorem not_eval : a.not.eval v = !(a.eval v) := rfl
end Eval

end WhereClause

def flipOrder : Ordering → Ordering
  | .lt => .gt
  | .gt => .lt
  | .eq => .eq

/-- Row comparison along a list of `Sql.OrderSpec`s (before the primary-key tie-break). -/
def compareSpecs : List Sql.OrderSpec → Sql.Row → Sql.Row → Ordering
  | [], _, _ => .eq
  | sp :: rest, a, b =>
    let c := Sql.Value.compare (a.getD sp.column .null) (b.getD sp.column .null)
    let dir := match sp.order with | .asc => c | .desc => flipOrder c
    dir.then (compareSpecs rest a b)

theorem compareSpecs_append (s₁ s₂ : List Sql.OrderSpec) (a b : Sql.Row) :
    compareSpecs (s₁ ++ s₂) a b = (compareSpecs s₁ a b).then (compareSpecs s₂ a b) := by
  induction s₁ with
  | nil => rfl
  | cons sp rest ih =>
    simp only [List.cons_append, compareSpecs]
    rw [ih, Ordering.then_assoc]

private theorem flipOrder_then (a b : Ordering) :
    flipOrder (a.then b) = (flipOrder a).then (flipOrder b) := by
  cases a <;> rfl

theorem compareSpecs_uniform (cols : List Nat) (order : Sql.Order) (a b : Sql.Row) :
    compareSpecs (cols.map fun col => { column := col, order }) a b =
      match order with
      | .asc => Sql.compareRows (cols.map (a.getD · .null)) (cols.map (b.getD · .null))
      | .desc => flipOrder (Sql.compareRows (cols.map (a.getD · .null)) (cols.map (b.getD · .null))) := by
  induction cols with
  | nil => cases order <;> rfl
  | cons col rest ih =>
    simp only [List.map_cons, compareSpecs, Sql.compareRows]
    cases order
    · simp only [ih]
    · simp only [ih, flipOrder_then]

theorem Sql.Scan.compareBy_eq_compareSpecs (specs : List Sql.OrderSpec) (tbl : Sql.Table) (a b : Sql.Row) :
    Sql.Scan.compareBy specs tbl a b =
      (compareSpecs specs a b).then (Sql.compareRows (tbl.keyOf a) (tbl.keyOf b)) := by
  induction specs with
  | nil => rfl
  | cons sp rest ih =>
    simp only [Sql.Scan.compareBy, Sql.Scan.compareBy.go, compareSpecs] at ih ⊢
    rw [ih, Ordering.then_assoc]
    rfl

/-- A typed SQL `ORDER BY` specification over `t` carrying both `List Sql.OrderSpec` and its matching
Lean comparator, proved to agree with `compareSpecs` (and therefore `Sql.Scan.compareBy`) on
encoded rows. -/
structure OrderBy {V : Type} (t : TableCodec K V) where
  specs : List Sql.OrderSpec
  cmp : V → V → Ordering
  sound : ∀ a b, compareSpecs specs (t.toRow a) (t.toRow b) = cmp a b

namespace OrderBy

def pk {K V : Type} {t : TableCodec K V} : OrderBy t where
  specs := []
  cmp _ _ := .eq
  sound _ _ := rfl

def «then» {K V : Type} {t : TableCodec K V} (o₁ o₂ : OrderBy t) : OrderBy t where
  specs := o₁.specs ++ o₂.specs
  cmp a b := (o₁.cmp a b).then (o₂.cmp a b)
  sound a b := by rw [compareSpecs_append, o₁.sound, o₂.sound]

instance {K V : Type} {t : TableCodec K V} : Append (OrderBy t) := ⟨OrderBy.then⟩

/-- Total ordering comparator with primary-key tie-break, matching `Sql.Scan.before` exactly. -/
def before {K V : Type} {t : TableCodec K V} (o : OrderBy t) (a b : V) : Bool :=
  ((o.cmp a b).then (Sql.compareRows (t.table.keyOf (t.toRow a)) (t.table.keyOf (t.toRow b)))) != .gt

theorem before_eq_richScan {K V : Type} {t : TableCodec K V} (o : OrderBy t) (s : Sql.Scan)
    (ht : s.table = t.table) (ho : s.orderBy = o.specs) (a b : V) :
    s.before (t.toRow a) (t.toRow b) = o.before a b := by
  simp only [Sql.Scan.before, ht, ho, Sql.Scan.compareBy_eq_compareSpecs, o.sound, before]

end OrderBy

/-- A typed SQL `SET` clause over non-key columns of `t`, carrying both `List (Nat × Sql.Value)` and
its pure Lean row transformer `apply`, proved to commute with `t.toRow`. -/
structure SetClause {V : Type} (t : TableCodec K V) where
  sql : List (Nat × Sql.Value)
  apply : V → V
  sound : ∀ v, Sql.applySets (t.toRow v) sql = t.toRow (apply v)
  nonKey : ∀ p ∈ sql, t.table.key ≤ p.1

namespace SetClause

def andThen {K V : Type} {t : TableCodec K V} (s₁ s₂ : SetClause t) : SetClause t where
  sql := s₁.sql ++ s₂.sql
  apply v := s₂.apply (s₁.apply v)
  sound v := by
    unfold Sql.applySets
    rw [List.foldl_append]
    change Sql.applySets (Sql.applySets (t.toRow v) s₁.sql) s₂.sql = _
    rw [s₁.sound, s₂.sound]
  nonKey p hp := by
    rcases List.mem_append.mp hp with h | h
    · exact s₁.nonKey p h
    · exact s₂.nonKey p h

instance {K V : Type} {t : TableCodec K V} : Append (SetClause t) := ⟨SetClause.andThen⟩

private theorem take_set_ge {α : Type} (l : List α) (k n : Nat) (x : α) (hle : k ≤ n) :
    (l.set n x).take k = l.take k := by
  induction l generalizing k n with
  | nil => simp
  | cons a rest ih =>
    cases k with
    | zero => simp
    | succ k' =>
      cases n with
      | zero => omega
      | succ n' =>
        simp only [List.set_cons_succ, List.take_succ_cons]
        congr 1
        exact ih k' n' (by omega)

private theorem take_applySets_ge (r : Sql.Row) (k : Nat) (sets : List (Nat × Sql.Value))
    (hge : ∀ p ∈ sets, k ≤ p.1) : (Sql.applySets r sets).take k = r.take k := by
  induction sets generalizing r with
  | nil => rfl
  | cons p rest ih =>
    have h1 : k ≤ p.1 := hge p List.mem_cons_self
    have hrest : ∀ q ∈ rest, k ≤ q.1 := fun q hq => hge q (List.mem_cons_of_mem _ hq)
    change (Sql.applySets (r.set p.1 p.2) rest).take k = r.take k
    rw [ih (r.set p.1 p.2) hrest, take_set_ge r k p.1 p.2 h1]

theorem apply_preserves_key {K V : Type} {t : TableCodec K V} (s : SetClause t) (v : V) :
    t.table.keyOf (t.toRow (s.apply v)) = t.table.keyOf (t.toRow v) := by
  rw [← s.sound v]
  exact take_applySets_ge (t.toRow v) t.table.key s.sql s.nonKey

end SetClause

/-- A typed SQL tuple keyset cursor over `t` carrying both `Sql.KeysetBound` and its Lean evaluator
`eval`, proved to agree with `Sql.KeysetBound.holds` on encoded rows. -/
structure KeysetCursor {V : Type} (t : TableCodec K V) where
  bound : Sql.KeysetBound
  eval : V → Bool
  sound : ∀ v, bound.holds (t.toRow v) = eval v

namespace KeysetCursor

def cmpMatches (order : Sql.Order) (inclusive : Bool) (ord : Ordering) : Bool :=
  match order, inclusive with
  | .asc, false => ord == .gt
  | .asc, true => ord != .lt
  | .desc, false => ord == .lt
  | .desc, true => ord != .gt

end KeysetCursor

/-- Where a keyset-paginated scan starts: from the first page, strictly after a cursor, or at/after
a cursor. Makes `(none, inclusive := true)` unrepresentable by construction. -/
inductive KeysetPage (C : Type) where
  | first
  | after (cursor : C)
  | atOrAfter (cursor : C)
  deriving DecidableEq, Repr, Hashable

namespace KeysetPage

def ofAfter? {C : Type} : Option C → KeysetPage C
  | none => .first
  | some c => .after c

def ofAtOrAfter? {C : Type} : Option C → KeysetPage C
  | none => .first
  | some c => .atOrAfter c

def cursor? {C : Type} : KeysetPage C → Option C
  | .first => none
  | .after c | .atOrAfter c => some c

end KeysetPage

/-- A typed keyset pagination order over `t` with cursor type `C`. Owns both the uniform-direction
`OrderBy` (`toOrderBy`) and the cursor constructors (`after`, `atOrAfter`, `afterRow`,
`atOrAfterRow`, `cursorOfPage`), guaranteeing that a `scanKeyset` call's SQL `ORDER BY` and
keyset bound always share the same columns and direction. -/
structure KeysetOrder {K V : Type} (t : TableCodec K V) (C : Type) where
  columns : List Nat
  order : Sql.Order
  encodeCursor : C → Sql.Row
  cursorOf : V → C
  cursorOf_encode : ∀ v, columns.map ((t.toRow v).getD · .null) = encodeCursor (cursorOf v)

namespace KeysetOrder

def of1 {K V β : Type} {t : TableCodec K V} [Scalar β] (c₁ : Column t β)
    (order : Sql.Order := .asc) : KeysetOrder t β where
  columns := [c₁.index]
  order
  encodeCursor v₁ := [c₁.encode v₁]
  cursorOf v := c₁.get v
  cursorOf_encode v := by simp only [List.map_cons, List.map_nil, c₁.get_encode]

def of2 {K V β₁ β₂ C : Type} {t : TableCodec K V} [Scalar β₁] [Scalar β₂]
    (c₁ : Column t β₁) (c₂ : Column t β₂) (order : Sql.Order := .asc)
    (p₁ : C → β₁) (p₂ : C → β₂) (mk : β₁ → β₂ → C)
    (hp₁ : ∀ a b, p₁ (mk a b) = a := by intro _ _; rfl)
    (hp₂ : ∀ a b, p₂ (mk a b) = b := by intro _ _; rfl) : KeysetOrder t C where
  columns := [c₁.index, c₂.index]
  order
  encodeCursor c := [c₁.encode (p₁ c), c₂.encode (p₂ c)]
  cursorOf v := mk (c₁.get v) (c₂.get v)
  cursorOf_encode v := by
    simp only [List.map_cons, List.map_nil, hp₁, hp₂, c₁.get_encode, c₂.get_encode]

def of3 {K V β₁ β₂ β₃ C : Type} {t : TableCodec K V} [Scalar β₁] [Scalar β₂] [Scalar β₃]
    (c₁ : Column t β₁) (c₂ : Column t β₂) (c₃ : Column t β₃) (order : Sql.Order := .asc)
    (p₁ : C → β₁) (p₂ : C → β₂) (p₃ : C → β₃) (mk : β₁ → β₂ → β₃ → C)
    (hp₁ : ∀ a b c, p₁ (mk a b c) = a := by intro _ _ _; rfl)
    (hp₂ : ∀ a b c, p₂ (mk a b c) = b := by intro _ _ _; rfl)
    (hp₃ : ∀ a b c, p₃ (mk a b c) = c := by intro _ _ _; rfl) : KeysetOrder t C where
  columns := [c₁.index, c₂.index, c₃.index]
  order
  encodeCursor c := [c₁.encode (p₁ c), c₂.encode (p₂ c), c₃.encode (p₃ c)]
  cursorOf v := mk (c₁.get v) (c₂.get v) (c₃.get v)
  cursorOf_encode v := by
    simp only [List.map_cons, List.map_nil, hp₁, hp₂, hp₃, c₁.get_encode, c₂.get_encode, c₃.get_encode]

def toOrderBy {K V C : Type} {t : TableCodec K V} (ko : KeysetOrder t C) : OrderBy t where
  specs := ko.columns.map fun col => { column := col, order := ko.order }
  cmp a b :=
    let ord := Sql.compareRows (ko.encodeCursor (ko.cursorOf a)) (ko.encodeCursor (ko.cursorOf b))
    match ko.order with
    | .asc => ord
    | .desc => flipOrder ord
  sound a b := by
    rw [compareSpecs_uniform, ko.cursorOf_encode a, ko.cursorOf_encode b]

def after {K V C : Type} {t : TableCodec K V} (ko : KeysetOrder t C) (c : C) : KeysetCursor t where
  bound := { columns := ko.columns, values := ko.encodeCursor c, order := ko.order, inclusive := false }
  eval v := KeysetCursor.cmpMatches ko.order false
    (Sql.compareRows (ko.encodeCursor (ko.cursorOf v)) (ko.encodeCursor c))
  sound v := by
    simp only [Sql.KeysetBound.holds, KeysetCursor.cmpMatches, ko.cursorOf_encode v]
    cases ko.order <;> rfl

def atOrAfter {K V C : Type} {t : TableCodec K V} (ko : KeysetOrder t C) (c : C) : KeysetCursor t where
  bound := { columns := ko.columns, values := ko.encodeCursor c, order := ko.order, inclusive := true }
  eval v := KeysetCursor.cmpMatches ko.order true
    (Sql.compareRows (ko.encodeCursor (ko.cursorOf v)) (ko.encodeCursor c))
  sound v := by
    simp only [Sql.KeysetBound.holds, KeysetCursor.cmpMatches, ko.cursorOf_encode v]
    cases ko.order <;> rfl

def afterRow {K V C : Type} {t : TableCodec K V} (ko : KeysetOrder t C) (row : V) : KeysetCursor t :=
  ko.after (ko.cursorOf row)

def atOrAfterRow {K V C : Type} {t : TableCodec K V} (ko : KeysetOrder t C) (row : V) :
    KeysetCursor t :=
  ko.atOrAfter (ko.cursorOf row)

def cursorOfPage {K V C : Type} {t : TableCodec K V} (ko : KeysetOrder t C) :
    KeysetPage C → Option (KeysetCursor t)
  | .first => none
  | .after c => some (ko.after c)
  | .atOrAfter c => some (ko.atOrAfter c)

theorem toOrderBy_specs_eq_after_bound {K V C : Type} {t : TableCodec K V}
    (ko : KeysetOrder t C) (c : C) :
    ko.toOrderBy.specs =
      (ko.after c).bound.columns.map
        fun col => { column := col, order := (ko.after c).bound.order } := rfl

theorem after_bound_columns {K V C : Type} {t : TableCodec K V}
    (ko : KeysetOrder t C) (c : C) :
    (ko.after c).bound.columns = ko.toOrderBy.specs.map (·.column) := by
  simp [after, toOrderBy, Function.comp_def]

theorem after_bound_order {K V C : Type} {t : TableCodec K V}
    (ko : KeysetOrder t C) (c : C) :
    ∀ sp ∈ ko.toOrderBy.specs, sp.order = (ko.after c).bound.order := by
  intro sp hsp
  simp only [toOrderBy, List.mem_map] at hsp
  rcases hsp with ⟨_, _, rfl⟩
  rfl

theorem afterRow_eval_strict {K V C : Type} {t : TableCodec K V}
    (ko : KeysetOrder t C) (row v : V) :
    (ko.afterRow row).eval v = (ko.toOrderBy.cmp v row == .gt) := by
  simp only [afterRow, after, toOrderBy, KeysetCursor.cmpMatches]
  cases ko.order <;>
    cases Sql.compareRows (ko.encodeCursor (ko.cursorOf v)) (ko.encodeCursor (ko.cursorOf row)) <;>
    rfl

theorem afterRow_eval_inclusive {K V C : Type} {t : TableCodec K V}
    (ko : KeysetOrder t C) (row v : V) :
    (ko.atOrAfterRow row).eval v = (ko.toOrderBy.cmp v row != .lt) := by
  simp only [atOrAfterRow, atOrAfter, toOrderBy, KeysetCursor.cmpMatches]
  cases ko.order <;>
    cases Sql.compareRows (ko.encodeCursor (ko.cursorOf v)) (ko.encodeCursor (ko.cursorOf row)) <;>
    rfl

end KeysetOrder

/-! ## Typed `Column` combinators for `WhereClause`, `OrderBy`, and `SetClause` -/

namespace Column

private theorem scalar_toValue_bne_null {α : Type} [Scalar α] (a : α) :
    (Scalar.toValue a != .null) = true := by
  have hne := Scalar.toValue_ne_null a
  simp [bne, beq_eq_false_iff_ne.mpr hne]

private theorem scalar_toValue_beq_null {α : Type} [Scalar α] (a : α) :
    (Scalar.toValue a == .null) = false :=
  beq_eq_false_iff_ne.mpr (Scalar.toValue_ne_null a)

/-- `col IS NULL` on a column of a type stored as `Option α` is (`ColumnValue.ofOption to …`):
the rows whose value `to` makes `none`. -/
def isNullBy {K V α β : Type} {t : TableCodec K V} [Scalar α] (col : Column t β) (to : β → Option α)
    (henc : col.encode = fun b => ColumnValue.toValue (to b) := by rfl) : WhereClause t where
  sql := .atom col.index .isNull
  eval v := (to (col.get v)).isNone
  sound v := by
    simp only [Sql.Where.holds, col.get_encode, henc, Sql.Cond.holds]
    cases to (col.get v) with
    | none => rfl
    | some a => exact scalar_toValue_beq_null a

@[simp] theorem isNullBy_eval {K V α β : Type} {t : TableCodec K V} [Scalar α] (col : Column t β)
    (to : β → Option α) (henc : col.encode = fun b => ColumnValue.toValue (to b)) (v : V) :
    (col.isNullBy to henc).eval v = (to (col.get v)).isNone := rfl

/-- `col IS NULL` on an `Option α` column: `isNullBy` with nothing to convert. -/
def isNull {K V α : Type} {t : TableCodec K V} [Scalar α] (col : Column t (Option α))
    (henc : col.encode = ColumnValue.toValue := by rfl) : WhereClause t :=
  col.isNullBy id henc

/-- `col IS NOT NULL` on an `Option α` column. -/
def isNotNull {K V α : Type} {t : TableCodec K V} [Scalar α] (col : Column t (Option α))
    (henc : col.encode = ColumnValue.toValue := by rfl) : WhereClause t where
  sql := .atom col.index .isNotNull
  eval v := (col.get v).isSome
  sound v := by
    simp only [Sql.Where.holds, col.get_encode, henc, Sql.Cond.holds]
    cases col.get v with
    | none => rfl
    | some a => exact scalar_toValue_bne_null a

/-- `col = $1` on a nullable `Option α` column (false when `col IS NULL`, matching SQL). -/
def eqSome {K V α : Type} {t : TableCodec K V} [Scalar α] [BEq α] [LawfulBEq α]
    (col : Column t (Option α)) (x : α)
    (henc : col.encode = ColumnValue.toValue := by rfl) : WhereClause t where
  sql := .atom col.index (.eq (Scalar.toValue x))
  eval v := col.get v == some x
  sound v := by
    simp only [Sql.Where.holds, col.get_encode, henc, Sql.Cond.holds]
    cases col.get v with
    | none => rfl
    | some a =>
      simp only [ColumnValue.toValue_some, scalar_toValue_bne_null, Bool.true_and,
        val_compare_eq_iff, Scalar.toValue_beq]
      by_cases h : a = x
      · subst h; simp
      · simp [beq_eq_false_iff_ne.mpr h]

/-- `col <> $1` on a nullable `Option α` column (false when `col IS NULL`, matching SQL). -/
def neSome {K V α : Type} {t : TableCodec K V} [Scalar α] [BEq α] [LawfulBEq α]
    (col : Column t (Option α)) (x : α)
    (henc : col.encode = ColumnValue.toValue := by rfl) : WhereClause t where
  sql := .atom col.index (.ne (Scalar.toValue x))
  eval v := match col.get v with | none => false | some a => a != x
  sound v := by
    simp only [Sql.Where.holds, col.get_encode, henc, Sql.Cond.holds]
    cases col.get v with
    | none => rfl
    | some a =>
      simp only [ColumnValue.toValue_some, scalar_toValue_bne_null, Bool.true_and]
      simp only [bne, val_compare_eq_iff, Scalar.toValue_beq]

/-- `col = $1` on a non-null `Scalar β` column. -/
def eq {K V β : Type} {t : TableCodec K V} [Scalar β] [BEq β] [LawfulBEq β]
    (col : Column t β) (x : β)
    (henc : col.encode = ColumnValue.toValue := by rfl) : WhereClause t where
  sql := .atom col.index (.eq (Scalar.toValue x))
  eval v := col.get v == x
  sound v := by
    simp only [Sql.Where.holds, col.get_encode, henc, Sql.Cond.holds, ColumnValue.toValue_scalar,
      scalar_toValue_bne_null, Bool.true_and, val_compare_eq_iff, Scalar.toValue_beq]

/-- `col <> $1` on a non-null `Scalar β` column. -/
def ne {K V β : Type} {t : TableCodec K V} [Scalar β] [BEq β] [LawfulBEq β]
    (col : Column t β) (x : β)
    (henc : col.encode = ColumnValue.toValue := by rfl) : WhereClause t where
  sql := .atom col.index (.ne (Scalar.toValue x))
  eval v := col.get v != x
  sound v := by
    simp only [Sql.Where.holds, col.get_encode, henc, Sql.Cond.holds, ColumnValue.toValue_scalar,
      scalar_toValue_bne_null, Bool.true_and]
    simp only [bne, val_compare_eq_iff, Scalar.toValue_beq]

/-- `col = ANY($1)` on a non-null `Scalar β` column. Lists longer than `Sql.Scan.in_max` (512) are
refused by `Sql.Where.condValid` rather than silently truncated. -/
def anyOf {K V β : Type} {t : TableCodec K V} [Scalar β] [BEq β] [LawfulBEq β]
    (col : Column t β) (xs : List β)
    (henc : col.encode = ColumnValue.toValue := by rfl) : WhereClause t where
  sql := .atom col.index (.anyOf (xs.map Scalar.toValue))
  eval v := xs.contains (col.get v)
  sound v := by
    simp only [Sql.Where.holds, col.get_encode, henc, Sql.Cond.holds, ColumnValue.toValue_scalar,
      scalar_toValue_bne_null, Bool.true_and, List.any_map]
    induction xs with
    | nil => rfl
    | cons y ys ih =>
      simp only [List.any_cons, List.contains_cons, Function.comp_apply]
      rw [ih, val_compare_eq_iff, Scalar.toValue_beq]

private theorem val_int_bne_null (a : Int64) : (Sql.Value.int a != .null) = true := rfl

private theorem int64_lt_compare (a b : Int64) :
    (Sql.Value.compare (.int a) (.int b) == .lt) = decide (a < b) := by
  simp only [Sql.Value.compare, Ord.compare, compareOfLessAndEq, Int64.lt_iff_toInt_lt]
  by_cases h1 : a.toInt < b.toInt
  · simp [h1]
  · by_cases h2 : a.toInt = b.toInt <;> simp [h1, h2]

private theorem int64_le_compare (a b : Int64) :
    (Sql.Value.compare (.int a) (.int b) != .gt) = decide (a ≤ b) := by
  simp only [Sql.Value.compare, Ord.compare, compareOfLessAndEq, Int64.le_iff_toInt_le]
  by_cases h1 : a.toInt < b.toInt
  · have hle : a.toInt ≤ b.toInt := Int.le_of_lt h1
    simp [h1, hle]
  · by_cases h2 : a.toInt = b.toInt
    · simp [h2]
    · have hnle : ¬ a.toInt ≤ b.toInt := by omega
      simp [h1, h2, hnle]

private theorem int64_gt_compare (a b : Int64) :
    (Sql.Value.compare (.int a) (.int b) == .gt) = decide (b < a) := by
  simp only [Sql.Value.compare, Ord.compare, compareOfLessAndEq, Int64.lt_iff_toInt_lt]
  by_cases h1 : a.toInt < b.toInt
  · have hng : ¬ b.toInt < a.toInt := by omega
    simp [h1, hng]
  · by_cases h2 : a.toInt = b.toInt
    · simp [h2]
    · have hg : b.toInt < a.toInt := by omega
      simp [h1, h2, hg]

private theorem int64_ge_compare (a b : Int64) :
    (Sql.Value.compare (.int a) (.int b) != .lt) = decide (b ≤ a) := by
  simp only [Sql.Value.compare, Ord.compare, compareOfLessAndEq, Int64.le_iff_toInt_le]
  by_cases h1 : a.toInt < b.toInt
  · have hng : ¬ b.toInt ≤ a.toInt := by omega
    simp [h1, hng]
  · by_cases h2 : a.toInt = b.toInt
    · simp [h2]
    · have hg : b.toInt ≤ a.toInt := by omega
      simp [h1, h2, hg]

/-- `col < $1` on an `Int64`-backed column (including refined subtypes and `Int64Scalar` wrappers). -/
def lt {K V β : Type} {t : TableCodec K V} [Scalar β] [Int64Scalar β]
    (col : Column t β) (x : Int64)
    (henc : col.encode = ColumnValue.toValue := by rfl) : WhereClause t where
  sql := .atom col.index (.lt (.int x))
  eval v := decide (Int64Scalar.toInt64 (col.get v) < x)
  sound v := by
    simp only [Sql.Where.holds, col.get_encode, henc, Sql.Cond.holds, ColumnValue.toValue_scalar,
      Int64Scalar.toValue_eq, val_int_bne_null, Bool.true_and, int64_lt_compare]

/-- `col <= $1` on an `Int64`-backed column (including refined subtypes and `Int64Scalar` wrappers). -/
def le {K V β : Type} {t : TableCodec K V} [Scalar β] [Int64Scalar β]
    (col : Column t β) (x : Int64)
    (henc : col.encode = ColumnValue.toValue := by rfl) : WhereClause t where
  sql := .atom col.index (.le (.int x))
  eval v := decide (Int64Scalar.toInt64 (col.get v) ≤ x)
  sound v := by
    simp only [Sql.Where.holds, col.get_encode, henc, Sql.Cond.holds, ColumnValue.toValue_scalar,
      Int64Scalar.toValue_eq, val_int_bne_null, Bool.true_and, int64_le_compare]

/-- `col > $1` on an `Int64`-backed column (including refined subtypes and `Int64Scalar` wrappers). -/
def gt {K V β : Type} {t : TableCodec K V} [Scalar β] [Int64Scalar β]
    (col : Column t β) (x : Int64)
    (henc : col.encode = ColumnValue.toValue := by rfl) : WhereClause t where
  sql := .atom col.index (.gt (.int x))
  eval v := decide (x < Int64Scalar.toInt64 (col.get v))
  sound v := by
    simp only [Sql.Where.holds, col.get_encode, henc, Sql.Cond.holds, ColumnValue.toValue_scalar,
      Int64Scalar.toValue_eq, val_int_bne_null, Bool.true_and, int64_gt_compare]

/-- `col >= $1` on an `Int64`-backed column (including refined subtypes and `Int64Scalar` wrappers). -/
def ge {K V β : Type} {t : TableCodec K V} [Scalar β] [Int64Scalar β]
    (col : Column t β) (x : Int64)
    (henc : col.encode = ColumnValue.toValue := by rfl) : WhereClause t where
  sql := .atom col.index (.ge (.int x))
  eval v := decide (x ≤ Int64Scalar.toInt64 (col.get v))
  sound v := by
    simp only [Sql.Where.holds, col.get_encode, henc, Sql.Cond.holds, ColumnValue.toValue_scalar,
      Int64Scalar.toValue_eq, val_int_bne_null, Bool.true_and, int64_ge_compare]

@[simp] theorem lt_eval {K V β : Type} {t : TableCodec K V} [Scalar β] [Int64Scalar β]
    (col : Column t β) (x : Int64) (henc : col.encode = ColumnValue.toValue) (v : V) :
    (col.lt x henc).eval v = decide (Int64Scalar.toInt64 (col.get v) < x) := rfl

@[simp] theorem le_eval {K V β : Type} {t : TableCodec K V} [Scalar β] [Int64Scalar β]
    (col : Column t β) (x : Int64) (henc : col.encode = ColumnValue.toValue) (v : V) :
    (col.le x henc).eval v = decide (Int64Scalar.toInt64 (col.get v) ≤ x) := rfl

@[simp] theorem gt_eval {K V β : Type} {t : TableCodec K V} [Scalar β] [Int64Scalar β]
    (col : Column t β) (x : Int64) (henc : col.encode = ColumnValue.toValue) (v : V) :
    (col.gt x henc).eval v = decide (x < Int64Scalar.toInt64 (col.get v)) := rfl

@[simp] theorem ge_eval {K V β : Type} {t : TableCodec K V} [Scalar β] [Int64Scalar β]
    (col : Column t β) (x : Int64) (henc : col.encode = ColumnValue.toValue) (v : V) :
    (col.ge x henc).eval v = decide (x ≤ Int64Scalar.toInt64 (col.get v)) := rfl

/-- Generic `<` on any `Scalar β` column (ordered by wire `Sql.Value.compare`). -/
def cmpLt {K V β : Type} {t : TableCodec K V} [Scalar β] (col : Column t β) (x : β)
    (henc : col.encode = ColumnValue.toValue := by rfl) : WhereClause t where
  sql := .atom col.index (.lt (Scalar.toValue x))
  eval v := (Scalar.toValue (col.get v)).compare (Scalar.toValue x) == .lt
  sound v := by
    simp only [Sql.Where.holds, col.get_encode, henc, Sql.Cond.holds, ColumnValue.toValue_scalar,
      scalar_toValue_bne_null, Bool.true_and]

/-- Generic `<=` on any `Scalar β` column (ordered by wire `Sql.Value.compare`). -/
def cmpLe {K V β : Type} {t : TableCodec K V} [Scalar β] (col : Column t β) (x : β)
    (henc : col.encode = ColumnValue.toValue := by rfl) : WhereClause t where
  sql := .atom col.index (.le (Scalar.toValue x))
  eval v := (Scalar.toValue (col.get v)).compare (Scalar.toValue x) != .gt
  sound v := by
    simp only [Sql.Where.holds, col.get_encode, henc, Sql.Cond.holds, ColumnValue.toValue_scalar,
      scalar_toValue_bne_null, Bool.true_and]

/-- Generic `>` on any `Scalar β` column (ordered by wire `Sql.Value.compare`). -/
def cmpGt {K V β : Type} {t : TableCodec K V} [Scalar β] (col : Column t β) (x : β)
    (henc : col.encode = ColumnValue.toValue := by rfl) : WhereClause t where
  sql := .atom col.index (.gt (Scalar.toValue x))
  eval v := (Scalar.toValue (col.get v)).compare (Scalar.toValue x) == .gt
  sound v := by
    simp only [Sql.Where.holds, col.get_encode, henc, Sql.Cond.holds, ColumnValue.toValue_scalar,
      scalar_toValue_bne_null, Bool.true_and]

/-- Generic `>=` on any `Scalar β` column (ordered by wire `Sql.Value.compare`). -/
def cmpGe {K V β : Type} {t : TableCodec K V} [Scalar β] (col : Column t β) (x : β)
    (henc : col.encode = ColumnValue.toValue := by rfl) : WhereClause t where
  sql := .atom col.index (.ge (Scalar.toValue x))
  eval v := (Scalar.toValue (col.get v)).compare (Scalar.toValue x) != .lt
  sound v := by
    simp only [Sql.Where.holds, col.get_encode, henc, Sql.Cond.holds, ColumnValue.toValue_scalar,
      scalar_toValue_bne_null, Bool.true_and]

/-- `col LIKE $1` on a `String` column. -/
def like {K V : Type} {t : TableCodec K V} (col : Column t String) (pat : String)
    (henc : col.encode = ColumnValue.toValue := by rfl) : WhereClause t where
  sql := .atom col.index (.like pat)
  eval v := sqlLike (col.get v) pat
  sound v := by
    simp only [Sql.Where.holds, col.get_encode, henc, Sql.Cond.holds, ColumnValue.toValue_scalar,
      Scalar.toValue_string]

/-- `col ILIKE $1` on a `String` column. -/
def ilike {K V : Type} {t : TableCodec K V} (col : Column t String) (pat : String)
    (henc : col.encode = ColumnValue.toValue := by rfl) : WhereClause t where
  sql := .atom col.index (.ilike pat)
  eval v := sqlILike (col.get v) pat
  sound v := by
    simp only [Sql.Where.holds, col.get_encode, henc, Sql.Cond.holds, ColumnValue.toValue_scalar,
      Scalar.toValue_string]

/-- `ORDER BY col ASC`. -/
def asc {K V β : Type} {t : TableCodec K V} (col : Column t β) : OrderBy t where
  specs := [{ column := col.index, order := .asc }]
  cmp a b := Sql.Value.compare (col.encode (col.get a)) (col.encode (col.get b))
  sound a b := by
    simp only [compareSpecs, col.get_encode, Ordering.then_eq]

/-- `ORDER BY col DESC`. -/
def desc {K V β : Type} {t : TableCodec K V} (col : Column t β) : OrderBy t where
  specs := [{ column := col.index, order := .desc }]
  cmp a b := flipOrder (Sql.Value.compare (col.encode (col.get a)) (col.encode (col.get b)))
  sound a b := by
    simp only [compareSpecs, col.get_encode, Ordering.then_eq]

/-- `SET col = $1` on a non-key column. -/
def setCol {K V β : Type} {t : TableCodec K V} (col : Column t β) (val : β)
    (hnk : t.table.key ≤ col.index := by decide) : SetClause t where
  sql := [(col.index, col.encode val)]
  apply v := col.set v val
  sound v := by simp [Sql.applySets, col.set_encode]
  nonKey p hp := by
    simp only [List.mem_singleton] at hp
    subst hp
    exact hnk

end Column

/-- A `TableMap` whose `Int64`-backed keys all lie in `[lo, lo + n)` has at most `n` rows. -/
theorem TableMap.size_le_of_int64_window {K V : Type} [Scalar K] [Int64Scalar K]
    (m : TableMap K V) (lo : Int) (n : Nat)
    (hbound : ∀ kv ∈ m.entries,
      lo ≤ (Int64Scalar.toInt64 kv.1).toInt ∧ (Int64Scalar.toInt64 kv.1).toInt < lo + n) :
    m.size ≤ n :=
  m.size_le_of_key_window (fun k => (Int64Scalar.toInt64 k).toInt)
    (fun _ _ h => Int64Scalar.toInt64_inj (Int64.toInt_inj.mp h)) lo n hbound

/-! ## State stored as tables (`Tables`), steps (`ReadOp`, `WriteOp`), & `DbM (.read | .write) Db E` -/

/-- The raw database holds the table of `c`, and its rows are those of `m` in some order. -/
structure TableCodec.Represents {K V : Type} (c : TableCodec K V) (m : TableMap K V)
    (raw : Sql.State) : Prop where
  holds : raw.holds c.table.name = true
  keysMatch : ∀ kv ∈ m.entries, kv.1 = c.keyOf kv.2
  rowsPerm : (raw.rows c.table.name).Perm (m.entries.map fun kv => c.toRow kv.2)

theorem TableCodec.Represents.clearUnlogged {K V : Type} {c : TableCodec K V} {m : TableMap K V}
    {raw : Sql.State} (schema : Sql.Schema)
    (hmatch : schema.any (fun t => t.unlogged && t.name == c.table.name) = c.table.unlogged)
    (hr : c.Represents m raw) :
    c.Represents (if c.table.unlogged then TableMap.empty else m) (raw.clearUnlogged schema) where
  holds := by
    rw [Sql.State.holds_clearUnlogged]
    exact hr.holds
  keysMatch := by
    cases c.table.unlogged
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact hr.keysMatch
    · simp only [↓reduceIte, TableMap.empty]
      intro _ h
      cases h
  rowsPerm := by
    rw [Sql.State.rows_clearUnlogged, hmatch]
    cases c.table.unlogged
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact hr.rowsPerm
    · simp only [↓reduceIte, TableMap.empty, List.map_nil]
      exact List.Perm.refl []

/-- A typed database state `S`, its schema and crash reset `clearUnlogged`, and the relation tying
it to the raw SQL tables that store it (`Stores raw s`). -/
class DbState (S : Type) where
  Stores : Sql.State → S → Prop
  schema : Sql.Schema := []
  clearUnlogged : S → S := id
  stores_clearUnlogged : ∀ {raw : Sql.State} {s : S},
    Stores raw s → Stores (raw.clearUnlogged schema) (clearUnlogged s)

instance : DbState Unit where
  Stores _ _ := True
  stores_clearUnlogged _ := trivial

namespace DbState

/-- A typed database state that some raw SQL database stores (`∃ raw, DbState.Stores raw s`).
Every state a served application reaches through SQL is stored, and every stored state has every
table keyed by its primary key (`TableRef.keyed_of_stored`). -/
def Stored {S : Type} [DbState S] (s : S) : Prop :=
  ∃ raw : Sql.State, DbState.Stores raw s

theorem Stored.of_stores {S : Type} [DbState S] {raw : Sql.State} {s : S}
    (h : DbState.Stores raw s) : Stored s :=
  ⟨raw, h⟩

theorem Stored.clearUnlogged {S : Type} [DbState S] {s : S}
    (h : Stored s) : Stored (DbState.clearUnlogged s) :=
  let ⟨raw, hr⟩ := h
  ⟨raw.clearUnlogged (DbState.schema S), DbState.stores_clearUnlogged hr⟩

end DbState

structure ReadSpec (Db β : Type) where
  sql : Sql.Op
  decode : Sql.Result → Except String β
  eval : Db → β
  /-- The database refuses the SQL on this state though the schema admits it (a sum past `Int64`). -/
  fails : Db → Bool := fun _ => false

structure WriteSpec (Db β : Type) where
  sql : Sql.Op
  decode : Sql.Result → Except String β
  eval : Db → β × Db

/-- On every raw database storing `s`, SQL the schema admits fails where `op.fails s`, and
elsewhere leaves the database as it was and decodes to `op.eval s`. -/
def ReadSpec.Sound {S α : Type} [DbState S] (op : ReadSpec S α) : Prop :=
  ∀ raw s, DbState.Stores raw s → op.sql.valid = true →
    (op.fails s = true → ∃ e, op.sql.exec raw = .error e) ∧
    (op.fails s = false → ∃ res, op.sql.exec raw = .ok (res, raw) ∧ op.decode res = .ok (op.eval s))

/-- On every raw database storing `s`, SQL the schema admits decodes to the answer of
`op.eval s` and leaves a raw database storing its state. -/
def WriteSpec.Sound {S α : Type} [DbState S] (op : WriteSpec S α) : Prop :=
  ∀ raw s, DbState.Stores raw s → op.sql.valid = true →
    ∃ res raw', op.sql.exec raw = .ok (res, raw') ∧ op.decode res = .ok (op.eval s).1 ∧
      DbState.Stores raw' (op.eval s).2

structure ReadOp (Db β : Type) [DbState Db] extends ReadSpec Db β where
  sound : toReadSpec.Sound

structure WriteOp (Db β : Type) [DbState Db] extends WriteSpec Db β where
  sound : toWriteSpec.Sound

inductive Effect where
  | read
  | write
  deriving DecidableEq, Repr

/-- Single effect-indexed monad for both read-only `QueryM` (`Effect.read`) and
`SERIALIZABLE` `TxnM` (`Effect.write`), parameterized by typed abort error `E`.
`freshIdK`, `write`, and `writePure` carry `eff = .write` so they are statically excluded from
read-only queries. `readPure`, `writePure`, and `bothPure` mark terminal operations whose
continuations perform no further SQL steps, enabling both write pipelining in `DbM.both` and
1-RTT tail `COMMIT` coalescing on PostgreSQL while preserving exact left-to-right semantics. -/
inductive DbM (eff : Effect) (Db : Type) [DbState Db] (E : Type) : Type → Type 1 where
  | pure {α} : α → DbM eff Db E α
  | abort {α} : E → DbM eff Db E α
  | moment {α} : (Moment → DbM eff Db E α) → DbM eff Db E α
  | freshIdK {α} (hw : eff = .write) : (Int64 → DbM eff Db E α) → DbM eff Db E α
  | read {α β} (op : ReadOp Db β) (k : β → DbM eff Db E α) : DbM eff Db E α
  | readPure {α β} (op : ReadOp Db β) (f : β → α) : DbM eff Db E α
  | write {α β} (hw : eff = .write) (op : WriteOp Db β) (k : β → DbM eff Db E α) : DbM eff Db E α
  | writePure {α β} (hw : eff = .write) (op : WriteOp Db β) (f : β → α) : DbM eff Db E α
  | bothK {α β γ} (left : DbM eff Db E β) (right : DbM eff Db E γ)
      (k : β × γ → DbM eff Db E α) : DbM eff Db E α
  | bothPure {α β γ} (left : DbM eff Db E β) (right : DbM eff Db E γ)
      (f : β × γ → α) : DbM eff Db E α

abbrev QueryM (Db : Type) [DbState Db] (E α : Type) := DbM .read Db E α
abbrev TxnM (Db : Type) [DbState Db] (E α : Type) := DbM .write Db E α

/-- Error returned by pure SQL execution (`DbM.runViaSql`): either a typed domain abort `aborted e`
or a wire/schema/decode error `sql msg`. -/
inductive SqlError (E : Type) where
  | aborted (e : E)
  | sql (msg : String)
  deriving DecidableEq, Repr, Hashable

namespace DbM

def bind {eff : Effect} {Db E α β : Type} [DbState Db] :
    DbM eff Db E α → (α → DbM eff Db E β) → DbM eff Db E β
  | .pure a, f => f a
  | .abort e, _ => .abort e
  | .moment k, f => .moment fun m => bind (k m) f
  | .freshIdK hw k, f => .freshIdK hw fun id => bind (k id) f
  | .read op k, f => .read op fun r => bind (k r) f
  | .readPure op g, f => .read op fun r => f (g r)
  | .write hw op k, f => .write hw op fun r => bind (k r) f
  | .writePure hw op g, f => .write hw op fun r => f (g r)
  | .bothK l r k, f => .bothK l r fun ab => bind (k ab) f
  | .bothPure l r g, f => .bothK l r fun ab => f (g ab)

/-- Pure post-processing preserving terminal-step structure (`readPure`/`writePure`/`bothPure`) so
`discard`, `f <$> step`, and `f <$> DbM.both a b` remain eligible for write pipelining and tail
`COMMIT` coalescing. -/
def map {eff : Effect} {Db E α β : Type} [DbState Db] (f : α → β) :
    DbM eff Db E α → DbM eff Db E β
  | .pure a => .pure (f a)
  | .abort e => .abort e
  | .moment k => .moment fun m => map f (k m)
  | .freshIdK hw k => .freshIdK hw fun id => map f (k id)
  | .read op k => .read op fun r => map f (k r)
  | .readPure op g => .readPure op (fun r => f (g r))
  | .write hw op k => .write hw op fun r => map f (k r)
  | .writePure hw op g => .writePure hw op (fun r => f (g r))
  | .bothK l r k => .bothK l r fun ab => map f (k ab)
  | .bothPure l r g => .bothPure l r (fun ab => f (g ab))

instance {eff : Effect} {Db E : Type} [DbState Db] : Monad (DbM eff Db E) where
  pure := DbM.pure
  bind := DbM.bind
  map := DbM.map

theorem bind_assoc {eff : Effect} {Db E α β γ : Type} [DbState Db] (t : DbM eff Db E α)
    (f : α → DbM eff Db E β) (g : β → DbM eff Db E γ) :
    (t.bind f).bind g = t.bind fun a => (f a).bind g := by
  induction t with
  | pure _ => rfl
  | abort _ => rfl
  | moment k ih => simp only [bind]; congr; funext m; exact ih m f
  | freshIdK hw k ih => simp only [bind]; congr; funext id; exact ih id f
  | read op k ih => simp only [bind]; congr; funext r; exact ih r f
  | readPure op h => rfl
  | write hw op k ih => simp only [bind]; congr; funext r; exact ih r f
  | writePure hw op h => rfl
  | bothK l r k _ _ ihk => simp only [bind]; congr; funext ab; exact ihk ab f
  | bothPure l r h => rfl

theorem bind_eq {eff : Effect} {Db E α β : Type} [DbState Db] (t : DbM eff Db E α) (f : α → DbM eff Db E β) :
    (t >>= f) = t.bind f := rfl

theorem pure_eq {eff : Effect} {Db E α : Type} [DbState Db] (a : α) :
    (Pure.pure a : DbM eff Db E α) = DbM.pure a := rfl

/-- Transform the typed abort error `E` to `E'` without changing any database steps. -/
def mapError {eff : Effect} {Db E E' α : Type} [DbState Db] (f : E → E') :
    DbM eff Db E α → DbM eff Db E' α
  | .pure a => .pure a
  | .abort e => .abort (f e)
  | .moment k => .moment fun m => mapError f (k m)
  | .freshIdK hw k => .freshIdK hw fun id => mapError f (k id)
  | .read op k => .read op fun r => mapError f (k r)
  | .readPure op g => .readPure op g
  | .write hw op k => .write hw op fun r => mapError f (k r)
  | .writePure hw op g => .writePure hw op g
  | .bothK l r k => .bothK (mapError f l) (mapError f r) fun ab => mapError f (k ab)
  | .bothPure l r g => .bothPure (mapError f l) (mapError f r) g

/-- Lift a total database step (`E = Empty`, cannot abort) to any error type `E`. Use `q.ofTotal`
or `QueryM.ofTotal q` instead of `q.mapError nofun`. -/
def ofTotal {eff : Effect} {Db E α : Type} [DbState Db] (m : DbM eff Db Empty α) :
    DbM eff Db E α :=
  m.mapError nofun

/-- Embed a read-only `QueryM` into a read-write `TxnM`, preserving `bothK`/`bothPure` so pipelined
read batches coalesce into 1-RTT extended-query batches inside transactions. -/
def liftQuery {Db E α : Type} [DbState Db] : QueryM Db E α → TxnM Db E α
  | .pure a => .pure a
  | .abort e => .abort e
  | .moment k => .moment fun m => liftQuery (k m)
  | .freshIdK hw _ => nomatch hw
  | .read op k => .read op fun r => liftQuery (k r)
  | .readPure op g => .readPure op g
  | .write hw _ _ => nomatch hw
  | .writePure hw _ _ => nomatch hw
  | .bothK l r k => .bothK (liftQuery l) (liftQuery r) fun ab => liftQuery (k ab)
  | .bothPure l r g => .bothPure (liftQuery l) (liftQuery r) g

instance {Db E : Type} [DbState Db] : MonadLift (QueryM Db E) (TxnM Db E) :=
  ⟨DbM.liftQuery⟩

/-- A read that cannot abort (`QueryM Db Empty α`) as a step of a transaction of any error type:
`let c ← readCount` in a `TxnM Db E`, by the `MonadLift` instance below. Use it instead of
`liftQuery (q.mapError nofun)`. -/
def liftTotal {Db E α : Type} [DbState Db] (q : QueryM Db Empty α) : TxnM Db E α :=
  liftQuery (q.mapError nofun)

instance {Db E : Type} [DbState Db] : MonadLift (QueryM Db Empty) (TxnM Db E) :=
  ⟨DbM.liftTotal⟩

/-- A read that cannot abort as a read of any error type, such as a scheme's resolving query. -/
instance {Db E : Type} [DbState Db] : MonadLift (QueryM Db Empty) (QueryM Db E) :=
  ⟨DbM.mapError nofun⟩

/-- Read the current `Moment` (wall time and trace seed) in either `QueryM` or `TxnM`. -/
def getMoment {eff : Effect} {Db E : Type} [DbState Db] : DbM eff Db E Moment :=
  .moment .pure

/-- Wall time in Unix epoch milliseconds as `Int64`, available in both `QueryM` and `TxnM`. -/
def nowMs {eff : Effect} {Db E : Type} [DbState Db] : DbM eff Db E Int64 :=
  .moment fun m => .pure (Int64.ofNat m.now_ms)

/-- Wall time as a typed `Instant`, available in both `QueryM` and `TxnM`. -/
def now {eff : Effect} {Db E : Type} [DbState Db] : DbM eff Db E Instant :=
  .moment fun m => .pure m.instant

/-- Allocate a fresh `Int64` identifier inside a write transaction (lazy and retry-memoized at
runtime; universally quantified in `wp`, `wpTotal`, and `wpResult`). -/
def freshId {Db E : Type} [DbState Db] : TxnM Db E Int64 :=
  .freshIdK rfl .pure

/-- Applicative pipelining on `QueryM` or `TxnM`: runs `left` and `right` strictly left-to-right
in Lean semantics, and compiles to 1-RTT extended-query pipelining on PostgreSQL (coalescing reads
and terminal writes in wire order inside the same `SERIALIZABLE` transaction). -/
def both {eff : Effect} {Db E α β : Type} [DbState Db]
    (left : DbM eff Db E α) (right : DbM eff Db E β) :
    DbM eff Db E (α × β) :=
  .bothPure left right (fun x => x)

/-- Applicative pipelining of three `QueryM` or `TxnM` steps in one round trip. -/
def both3 {eff : Effect} {Db E α β γ : Type} [DbState Db]
    (a : DbM eff Db E α) (b : DbM eff Db E β) (c : DbM eff Db E γ) :
    DbM eff Db E (α × β × γ) :=
  .bothPure a (.bothPure b c (fun x => x)) (fun x => x)

/-- Applicative pipelining of four `QueryM` or `TxnM` steps in one round trip. -/
def both4 {eff : Effect} {Db E α β γ δ : Type} [DbState Db]
    (a : DbM eff Db E α) (b : DbM eff Db E β) (c : DbM eff Db E γ) (d : DbM eff Db E δ) :
    DbM eff Db E (α × β × γ × δ) :=
  .bothPure a (.bothPure b (.bothPure c d (fun x => x)) (fun x => x)) (fun x => x)

/-! ### Deterministic semantics (`run`) and pure SQL execution (`runViaSql`) -/

/-- Run a `DbM` deterministically over typed state `Db` given a `Moment`, an `Int64` id stream
`ids`, and an initial `db`. Returns `(result, nextDb, nextIdIndex)` on commit or `.error e` on
typed abort (leaving pre-state untouched by the caller). -/
def run {eff : Effect} {Db E α : Type} [DbState Db] :
    DbM eff Db E α → Moment → (Nat → Int64) → Nat → Db → Except E (α × Db × Nat)
  | .pure a, _, _, i, db => .ok (a, db, i)
  | .abort e, _, _, _, _ => .error e
  | .moment k, m, ids, i, db => (k m).run m ids i db
  | .freshIdK _ k, m, ids, i, db => (k (ids i)).run m ids (i + 1) db
  | .read op k, m, ids, i, db => (k (op.eval db)).run m ids i db
  | .readPure op f, _, _, i, db => .ok (f (op.eval db), db, i)
  | .write _ op k, m, ids, i, db =>
    let (r, db') := op.eval db
    (k r).run m ids i db'
  | .writePure _ op f, _, _, i, db =>
    let (r, db') := op.eval db
    .ok (f r, db', i)
  | .bothK l r k, m, ids, i, db =>
    match l.run m ids i db with
    | .error e => .error e
    | .ok (a, db₁, i₁) =>
      match r.run m ids i₁ db₁ with
      | .error e => .error e
      | .ok (b, db₂, i₂) => (k (a, b)).run m ids i₂ db₂
  | .bothPure l r f, m, ids, i, db =>
    match l.run m ids i db with
    | .error e => .error e
    | .ok (a, db₁, i₁) =>
      match r.run m ids i₁ db₁ with
      | .error e => .error e
      | .ok (b, db₂, i₂) => .ok (f (a, b), db₂, i₂)

/-- Whether the run of `t` reaches a `.write` operation (`run_of_not_wrote`). -/
def wrote {eff : Effect} {Db E α : Type} [DbState Db] :
    DbM eff Db E α → Moment → (Nat → Int64) → Nat → Db → Bool
  | .pure _, _, _, _, _ | .abort _, _, _, _, _ | .readPure .., _, _, _, _ => false
  | .moment k, m, ids, i, db => (k m).wrote m ids i db
  | .freshIdK _ k, m, ids, i, db => (k (ids i)).wrote m ids (i + 1) db
  | .read op k, m, ids, i, db => (k (op.eval db)).wrote m ids i db
  | .write .., _, _, _, _ | .writePure .., _, _, _, _ => true
  | .bothK l r k, m, ids, i, db =>
    l.wrote m ids i db ||
      match l.run m ids i db with
      | .error _ => false
      | .ok (a, db₁, i₁) =>
        r.wrote m ids i₁ db₁ ||
          match r.run m ids i₁ db₁ with
          | .error _ => false
          | .ok (b, db₂, i₂) => (k (a, b)).wrote m ids i₂ db₂
  | .bothPure l r _, m, ids, i, db =>
    l.wrote m ids i db ||
      match l.run m ids i db with
      | .error _ => false
      | .ok (_, db₁, i₁) => r.wrote m ids i₁ db₁

/-- Run a read-only `QueryM` (needs no id stream and returns only the answer or typed abort). -/
def runQuery {Db E α : Type} [DbState Db] (q : QueryM Db E α) (m : Moment) (db : Db) : Except E α :=
  (q.run m (fun _ => 0) 0 db).map (·.1)

/-- Execute a `DbM` purely through `op.sql` and `op.decode` on a raw `Raw` (ignoring `op.eval`
completely), proving end-to-end SQL executability for PostgreSQL and SQLite drivers. -/
def runViaSql {eff : Effect} {S E α : Type} [DbState S] :
    DbM eff S E α → Moment → (Nat → Int64) → Nat → Sql.State → Except (SqlError E) (α × Sql.State × Nat)
  | .pure a, _, _, i, db => .ok (a, db, i)
  | .abort e, _, _, _, _ => .error (.aborted e)
  | .moment k, m, ids, i, db => (k m).runViaSql m ids i db
  | .freshIdK _ k, m, ids, i, db => (k (ids i)).runViaSql m ids (i + 1) db
  | .read op k, m, ids, i, db =>
    match op.sql.exec db with
    | .error e => .error (.sql e)
    | .ok (res, _) =>
      match op.decode res with
      | .error e => .error (.sql e)
      | .ok v => (k v).runViaSql m ids i db
  | .readPure op f, _, _, i, db =>
    match op.sql.exec db with
    | .error e => .error (.sql e)
    | .ok (res, _) =>
      match op.decode res with
      | .error e => .error (.sql e)
      | .ok v => .ok (f v, db, i)
  | .write _ op k, m, ids, i, db =>
    match op.sql.exec db with
    | .error e => .error (.sql e)
    | .ok (res, db') =>
      match op.decode res with
      | .error e => .error (.sql e)
      | .ok v => (k v).runViaSql m ids i db'
  | .writePure _ op f, _, _, i, db =>
    match op.sql.exec db with
    | .error e => .error (.sql e)
    | .ok (res, db') =>
      match op.decode res with
      | .error e => .error (.sql e)
      | .ok v => .ok (f v, db', i)
  | .bothK l r k, m, ids, i, db =>
    match l.runViaSql m ids i db with
    | .error e => .error e
    | .ok (a, db₁, i₁) =>
      match r.runViaSql m ids i₁ db₁ with
      | .error e => .error e
      | .ok (b, db₂, i₂) => (k (a, b)).runViaSql m ids i₂ db₂
  | .bothPure l r f, m, ids, i, db =>
    match l.runViaSql m ids i db with
    | .error e => .error e
    | .ok (a, db₁, i₁) =>
      match r.runViaSql m ids i₁ db₁ with
      | .error e => .error e
      | .ok (b, db₂, i₂) => .ok (f (a, b), db₂, i₂)

/-- Run a read-only `QueryM` purely via `op.sql` + `op.decode` on a raw `Raw`. -/
def runQueryViaSql {S E α : Type} [DbState S] (q : QueryM S E α) (m : Moment) (db : Sql.State) :
    Except (SqlError E) α :=
  (q.runViaSql m (fun _ => 0) 0 db).map (·.1)

end DbM

/-- Lift a total read-only query (`QueryM Db Empty α`, cannot abort) to any error type `E`. -/
abbrev QueryM.ofTotal {Db E α : Type} [DbState Db] (q : QueryM Db Empty α) : QueryM Db E α :=
  DbM.ofTotal q

/-- An indexed write-command interpreter over concrete database `Db`, typed abort error `E`,
and GADT `Cmd : Type → Type`. -/
structure CmdHandler (Db E : Type) [DbState Db] (Cmd : Type → Type) where
  run : ∀ {R : Type}, Cmd R → TxnM Db E R

/-! ## Concrete `TableRef` (Lens + `TableCodec`) & SQL-executable `DbM` operations -/

/-- Lens from a concrete application `Db` structure to one typed `TableMap K V` field, paired
with its physical `TableCodec K V` so every `DbM` operation carries a real `Sql.Op` + decoder.
`lanes_data schema` generates one `TableRef` per table with definitional `rfl` laws. -/
structure TableRef (Db K V : Type) [DbState Db] where
  codec : TableCodec K V
  getMap : Db → TableMap K V
  setMap : Db → TableMap K V → Db
  get_set : ∀ db m, getMap (setMap db m) = m
  set_get : ∀ db, setMap db (getMap db) = db
  set_set : ∀ db m₁ m₂, setMap (setMap db m₁) m₂ = setMap db m₂
  stores_get : ∀ raw db, DbState.Stores raw db → codec.Represents (getMap db) raw
  /-- Storing a new map for this table, with raw rows changed in this table only, keeps the
  whole state stored. -/
  stores_set : ∀ raw raw' db m, DbState.Stores raw db → codec.Represents m raw' →
    (∀ n, raw'.holds n = raw.holds n) →
    (∀ n, n ≠ codec.table.name → raw'.rows n = raw.rows n) → DbState.Stores raw' (setMap db m)

attribute [simp] TableRef.get_set TableRef.set_get TableRef.set_set

namespace TableRef

variable {Db K V : Type} [DbState Db]

abbrev table (t : TableRef Db K V) : Sql.Table := t.codec.table
abbrev name (t : TableRef Db K V) : String := t.codec.table.name

/-- Two table lenses address disjoint fields of `Db`: writing through either leaves the other's
map unchanged. `lanes_data schema` generates an instance for every pair of distinct tables, so
generic library functions and frame lemmas taking `[TableRef.Disjoint t₁ t₂]` resolve
automatically. -/
class Disjoint {Db K₁ V₁ K₂ V₂ : Type} [DbState Db]
    (t₁ : TableRef Db K₁ V₁) (t₂ : TableRef Db K₂ V₂) : Prop where
  get_set_right : ∀ db m, t₁.getMap (t₂.setMap db m) = t₁.getMap db
  get_set_left : ∀ db m, t₂.getMap (t₁.setMap db m) = t₂.getMap db

theorem Disjoint.symm {Db K₁ V₁ K₂ V₂ : Type} [DbState Db]
    {t₁ : TableRef Db K₁ V₁} {t₂ : TableRef Db K₂ V₂}
    (hd : Disjoint t₁ t₂) : Disjoint t₂ t₁ :=
  ⟨hd.get_set_left, hd.get_set_right⟩

@[simp] theorem get_set_other {Db K₁ V₁ K₂ V₂ : Type} [DbState Db]
    {t₁ : TableRef Db K₁ V₁} {t₂ : TableRef Db K₂ V₂}
    [hd : Disjoint t₁ t₂] (db : Db) (m : TableMap K₂ V₂) :
    t₁.getMap (t₂.setMap db m) = t₁.getMap db :=
  hd.get_set_right db m

@[simp] theorem get_set_other_symm {Db K₁ V₁ K₂ V₂ : Type} [DbState Db]
    {t₁ : TableRef Db K₁ V₁} {t₂ : TableRef Db K₂ V₂}
    [hd : Disjoint t₂ t₁] (db : Db) (m : TableMap K₂ V₂) :
    t₁.getMap (t₂.setMap db m) = t₁.getMap db :=
  hd.get_set_left db m

/-- Every row of `t` in `db` is stored under its own primary key, `t.codec.keyOf` of the row.
Every state a database stores has it (`keyed_of_stores`), so no transaction need preserve it:
`App.Writes.always_of_stores` makes it an `App.Writes.Always` headline. -/
def Keyed (t : TableRef Db K V) (db : Db) : Prop :=
  (t.getMap db).EveryEntry fun k v => t.codec.keyOf v = k

theorem keyed_iff (t : TableRef Db K V) (db : Db) :
    t.Keyed db ↔ (t.getMap db).EveryEntry fun k v => t.codec.keyOf v = k := Iff.rfl

instance [DecidableEq K] (t : TableRef Db K V) : DecidablePred t.Keyed := fun db =>
  TableMap.decidableEveryEntry _ (t.getMap db)

/-- **Every stored state is keyed**: the raw rows of `t`'s table represent `t.getMap db`
(`TableRef.stores_get`), and a representation keeps each row under its own key
(`TableCodec.Represents.keysMatch`). -/
theorem keyed_of_stores (t : TableRef Db K V) {raw : Sql.State} {db : Db}
    (h : DbState.Stores raw db) : t.Keyed db :=
  fun kv hkv => ((t.stores_get raw db h).keysMatch kv hkv).symm

/-- A row a keyed table holds under `k` has the key `k`. -/
theorem Keyed.get [BEq K] [LawfulBEq K] {t : TableRef Db K V} {db : Db} (h : t.Keyed db)
    {k : K} {v : V} (hg : (t.getMap db).get k = some v) : t.codec.keyOf v = k :=
  (TableMap.everyEntry_iff_get _ _).mp h k v hg

/-- Extract the primary keys of every change in `cs` that targets table `t`, in order.
Changes targeting other tables are ignored. If any change targeting `t` is missing a primary-key
cell (for example table-level coarsening past `Live.changes_max` or a `deleteWhere`/`updateWhere`
without `RETURNING`) or fails `t.codec.decodeKey`, returns `none` (fail-closed) so callers can
resync rather than silently dropping a key. -/
def keysFromChanges (t : TableRef Db K V) (cs : List Change) : Option (List K) :=
  let matching := cs.filter fun c => c.table == t.table.name
  matching.mapM fun c => do
    let keyRow ← (List.range t.table.key).mapM fun idx => c.cell idx
    t.codec.decodeKey keyRow

/-- **Every stored state is keyed**: `keyed_of_stores` without naming the raw database. -/
theorem keyed_of_stored (t : TableRef Db K V) {db : Db} (h : DbState.Stored db) : t.Keyed db :=
  let ⟨_, hr⟩ := h; t.keyed_of_stores hr

/-- A row a stored state holds in `t` under `k` has the key `k`. -/
theorem keyOf_of_stored [BEq K] [LawfulBEq K] (t : TableRef Db K V) {db : Db}
    (h : DbState.Stored db) {k : K} {v : V} (hg : (t.getMap db).get k = some v) :
    t.codec.keyOf v = k :=
  (t.keyed_of_stored h).get hg

/-- Every key stored in `t` has its sequence identifier (`keyId k`) in `issued`.
Any id outside `issued` is guaranteed unused in `t` (`KeysIn.get_none`), so `TableRef.insertFresh`
never meets an existing key (`TableRef.insertFresh_never_collides`). Covers both monotonic
sequences (`KeysBelow`, `issued x := x < bound`) and out-of-order block-allocated sequences
(`Memory.idAt`, PostgreSQL/SQLite pool blocks). -/
def KeysIn (t : TableRef Db K V) (keyId : K → Int64) (issued : Int64 → Prop) (db : Db) : Prop :=
  (t.getMap db).EveryEntry fun k _ => issued (keyId k)

/-- Sequence-ahead-of-keys: every key stored in `t` has `keyId k < bound`. -/
abbrev KeysBelow (t : TableRef Db K V) (keyId : K → Int64) (bound : Int64) (db : Db) : Prop :=
  t.KeysIn keyId (· < bound) db

theorem keysIn_iff (t : TableRef Db K V) (keyId : K → Int64) (issued : Int64 → Prop) (db : Db) :
    t.KeysIn keyId issued db ↔ (t.getMap db).EveryEntry fun k _ => issued (keyId k) := Iff.rfl

theorem keysIn_empty (t : TableRef Db K V) (keyId : K → Int64) (issued : Int64 → Prop) {db : Db}
    (h : t.getMap db = ∅) : t.KeysIn keyId issued db := by
  intro kv hkv
  rw [h] at hkv
  cases hkv

theorem KeysIn.mono {t : TableRef Db K V} {keyId : K → Int64} {issued issued' : Int64 → Prop}
    {db : Db} (h : t.KeysIn keyId issued db) (hsub : ∀ x, issued x → issued' x) :
    t.KeysIn keyId issued' db :=
  fun kv hkv => hsub _ (h kv hkv)

theorem KeysBelow.mono {t : TableRef Db K V} {keyId : K → Int64} {b b' : Int64} {db : Db}
    (h : t.KeysBelow keyId b db) (hle : b ≤ b') : t.KeysBelow keyId b' db :=
  KeysIn.mono h fun _ hx => by
    rw [Int64.lt_iff_toInt_lt] at hx ⊢
    rw [Int64.le_iff_toInt_le] at hle
    omega

/-- Any id not in `issued` is unused in `t`: no row is stored under any key `k` with `keyId k = id`. -/
theorem KeysIn.get_none [BEq K] [LawfulBEq K] {t : TableRef Db K V} {keyId : K → Int64}
    {issued : Int64 → Prop} {db : Db} (h : t.KeysIn keyId issued db)
    {id : Int64} (hfresh : ¬ issued id) {k : K} (hk : keyId k = id) :
    (t.getMap db).get k = none := by
  cases hg : (t.getMap db).get k with
  | none => rfl
  | some v =>
    have hi : issued (keyId k) := (TableMap.everyEntry_iff_get _ _).mp h k v hg
    rw [hk] at hi
    exact absurd hi hfresh

/-- Any id `≥ bound` is unused in a table with `KeysBelow keyId bound`. -/
theorem KeysBelow.get_none [BEq K] [LawfulBEq K] {t : TableRef Db K V} {keyId : K → Int64}
    {bound : Int64} {db : Db} (h : t.KeysBelow keyId bound db)
    {id : Int64} (hge : bound ≤ id) {k : K} (hk : keyId k = id) :
    (t.getMap db).get k = none :=
  KeysIn.get_none h (fun hlt => by
    rw [Int64.lt_iff_toInt_lt] at hlt
    rw [Int64.le_iff_toInt_le] at hge
    omega) hk

/-- **Stored-state sequence-ahead-of-keys**: if every raw SQL row of `t` in `raw` decodes to a
key whose `keyId` lies in `issued`, then every typed state `db` stored by `raw` satisfies
`t.KeysIn keyId issued db`. -/
theorem keysIn_of_stores (t : TableRef Db K V) (keyId : K → Int64) (issued : Int64 → Prop)
    {raw : Sql.State} {db : Db} (hstores : DbState.Stores raw db)
    (hraw : ∀ r ∈ raw.rows t.name, ∀ k, t.codec.decodeKey (t.table.keyOf r) = some k → issued (keyId k)) :
    t.KeysIn keyId issued db := by
  have hrep := t.stores_get raw db hstores
  intro kv hkv
  have hmem_map : t.codec.toRow kv.2 ∈ (t.getMap db).entries.map (fun kv => t.codec.toRow kv.2) :=
    List.mem_map.mpr ⟨kv, hkv, rfl⟩
  have hmem_raw : t.codec.toRow kv.2 ∈ raw.rows t.name := hrep.rowsPerm.mem_iff.mpr hmem_map
  have hkm : kv.1 = t.codec.keyOf kv.2 := hrep.keysMatch kv hkv
  have hdec : t.codec.decodeKey (t.table.keyOf (t.codec.toRow kv.2)) = some kv.1 := by
    rw [← t.codec.encodeKey_keyOf, ← hkm, t.codec.decodeKey_encodeKey]
  exact hraw _ hmem_raw kv.1 hdec

theorem KeysIn.of_upsert [BEq K] [LawfulBEq K] {t : TableRef Db K V} {keyId : K → Int64}
    {issued issued' : Int64 → Prop} {db : Db} (h : t.KeysIn keyId issued db)
    (hsub : ∀ x, issued x → issued' x) {k : K} (hk : issued' (keyId k)) (v : V) :
    t.KeysIn keyId issued' (t.setMap db ((t.getMap db).upsert k v)) := by
  rw [keysIn_iff, get_set, TableMap.everyEntry_iff_get]
  intro k' v' hg
  rw [TableMap.get_upsert] at hg
  by_cases heq : k' = k
  · subst heq; exact hk
  · simp [heq] at hg
    exact hsub _ ((TableMap.everyEntry_iff_get _ _).mp h k' v' hg)

theorem KeysIn.of_insert [BEq K] [LawfulBEq K] {t : TableRef Db K V} {keyId : K → Int64}
    {issued issued' : Int64 → Prop} {db : Db} (h : t.KeysIn keyId issued db)
    (hsub : ∀ x, issued x → issued' x) {k : K} (hk : issued' (keyId k)) (v : V) :
    t.KeysIn keyId issued' (t.setMap db ((t.getMap db).insert k v).2) := by
  rw [keysIn_iff, get_set, TableMap.everyEntry_iff_get]
  intro k' v' hg
  rcases TableMap.get_insert_mem hg with ⟨rfl, _⟩ | hold
  · exact hk
  · exact hsub _ ((TableMap.everyEntry_iff_get _ _).mp h k' v' hold)

theorem KeysIn.of_delete [BEq K] [LawfulBEq K] {t : TableRef Db K V} {keyId : K → Int64}
    {issued : Int64 → Prop} {db : Db} (h : t.KeysIn keyId issued db) (k : K) :
    t.KeysIn keyId issued (t.setMap db ((t.getMap db).deleteReturning k).2) := by
  rw [keysIn_iff, get_set, TableMap.everyEntry_iff_get]
  intro k' v' hg
  exact (TableMap.everyEntry_iff_get _ _).mp h k' v' (TableMap.get_deleteReturning_mem hg)

theorem KeysIn.of_deleteWhere [BEq K] [LawfulBEq K] {t : TableRef Db K V} {keyId : K → Int64}
    {issued : Int64 → Prop} {db : Db} (h : t.KeysIn keyId issued db) (p : V → Bool) :
    t.KeysIn keyId issued (t.setMap db ((t.getMap db).deleteWhere p).2) := by
  rw [keysIn_iff, get_set, TableMap.everyEntry_iff_get]
  intro k' v' hg
  exact (TableMap.everyEntry_iff_get _ _).mp h k' v' (TableMap.get_deleteWhere_mem hg).1

theorem KeysIn.of_update [BEq K] [LawfulBEq K] {t : TableRef Db K V} {keyId : K → Int64}
    {issued : Int64 → Prop} {db : Db} (h : t.KeysIn keyId issued db) (k : K) (f : V → V) :
    t.KeysIn keyId issued (t.setMap db ((t.getMap db).update k f).2) := by
  rw [keysIn_iff, get_set, TableMap.everyEntry_iff_get]
  intro k' v' hg
  rw [TableMap.get_update_snd] at hg
  by_cases heq : k' = k
  · subst heq
    simp only [beq_self_eq_true, ↓reduceIte] at hg
    cases hget : (t.getMap db).get k' with
    | none => simp [hget] at hg
    | some v0 => exact (TableMap.everyEntry_iff_get _ _).mp h k' v0 hget
  · simp [heq] at hg
    exact (TableMap.everyEntry_iff_get _ _).mp h k' v' hg

theorem KeysIn.of_disjoint {K₂ V₂ : Type} {t : TableRef Db K V} {t₂ : TableRef Db K₂ V₂}
    [TableRef.Disjoint t t₂] {keyId : K → Int64} {issued : Int64 → Prop} {db : Db}
    (h : t.KeysIn keyId issued db) (m : TableMap K₂ V₂) :
    t.KeysIn keyId issued (t₂.setMap db m) := by
  simpa [KeysIn, TableRef.get_set_other] using h

/-! ### Unique secondary-index conflict helpers (collapse to `false` when no unique index exists) -/

/-- Whether writing `v` into `m` would collide with another row's primary key on any declared
`UNIQUE` secondary index of `t` (matching `Table.clashes` on encoded rows). -/
def clashes (t : TableRef Db K V) (m : TableMap K V) (v : V) : Bool :=
  t.table.clashes (m.entries.map fun kv => t.codec.toRow kv.2) (t.codec.toRow v)

@[simp] theorem clashes_eq_false_of_no_unique {t : TableRef Db K V}
    (h : t.table.indexes.filter (·.unique) = []) (m : TableMap K V) (v : V) :
    t.clashes m v = false :=
  Sql.Table.clashes_eq_false_of_no_unique t.table h _ _

/-- Single-row partial update enforcing `t.clashes` (identical to `TableMap.updateReturning` when
`t` has no unique secondary indexes). -/
def patchMap [BEq K] [LawfulBEq K] (t : TableRef Db K V) (m : TableMap K V) (k : K)
    (sets : SetClause t.codec) : Option V × TableMap K V :=
  match m.get k with
  | none => (none, m)
  | some v =>
    let v' := sets.apply v
    if t.clashes m v' then (none, m)
    else (some v', m.upsert k v')

@[simp] theorem patchMap_of_no_unique [BEq K] [LawfulBEq K] {t : TableRef Db K V}
    (h : t.table.indexes.filter (·.unique) = []) (m : TableMap K V) (k : K)
    (sets : SetClause t.codec) :
    t.patchMap m k sets = m.updateReturning k sets.apply := by
  unfold patchMap TableMap.updateReturning
  cases m.get k with
  | none => rfl
  | some v => simp [clashes_eq_false_of_no_unique h]

/-- Whether a bulk `UPDATE … WHERE w SET sets` would create a unique secondary-index conflict
in the resulting table state (either with an unchanged row or between two updated rows). -/
def updateWhereClashes (t : TableRef Db K V) (m : TableMap K V)
    (w : WhereClause t.codec) (sets : SetClause t.codec) : Bool :=
  let (updated, m') := m.updateWhere w.eval sets.apply
  let nextRows := m'.entries.map fun kv => t.codec.toRow kv.2
  updated.any fun v => t.table.clashes nextRows (t.codec.toRow v)

@[simp] theorem updateWhereClashes_eq_false_of_no_unique {t : TableRef Db K V}
    (h : t.table.indexes.filter (·.unique) = []) (m : TableMap K V)
    (w : WhereClause t.codec) (sets : SetClause t.codec) :
    t.updateWhereClashes m w sets = false := by
  unfold updateWhereClashes
  simp only [Sql.Table.clashes_eq_false_of_no_unique t.table h]
  induction (m.updateWhere w.eval sets.apply).1 with
  | nil => rfl
  | cons _ _ ih => simp [ih]

/-! ### Wire row decoders & key-predicate helpers -/

def decodeRow {K V : Type} (of : TableCodec K V) (r : Sql.Row) : Except String V :=
  match of.ofRow r with
  | some v => .ok v
  | none => .error s!"row of {of.table.name} did not decode"

def decodeRows {K V : Type} (of : TableCodec K V) : List Sql.Row → Except String (List V)
  | [] => .ok []
  | r :: rs => do
    let v ← decodeRow of r
    let vs ← decodeRows of rs
    pure (v :: vs)

def decodeOptRow {K V : Type} (of : TableCodec K V) : Sql.Result → Except String (Option V)
  | .row none => .ok none
  | .row (some r) => (decodeRow of r).map some
  | _ => .error s!"expected optional row from {of.table.name}"

def decodeRowList {K V : Type} (of : TableCodec K V) : Sql.Result → Except String (List V)
  | .rows rs => decodeRows of rs
  | _ => .error s!"expected row list from {of.table.name}"

def decodeBool (tbl : String) : Sql.Result → Except String Bool
  | .bool b => .ok b
  | _ => .error s!"expected bool from {tbl}"

def decodeCount (tbl : String) : Sql.Result → Except String Nat
  | .count n => .ok n
  | _ => .error s!"expected count from {tbl}"

/-- Encode a list of primary keys into a `Sql.Where` (`pk = ANY($1)` for single-column PKs, or an
OR-disjunction of exact key conjunctions for composite PKs). -/
def keyInWhere {K V : Type} (c : TableCodec K V) (ks : List K) : Sql.Where :=
  if c.table.key == 1 then
    let vs := ks.filterMap fun k => match c.encodeKey k with | [v] => some v | _ => none
    .atom 0 (.anyOf vs)
  else
    let keyMatch (k : K) : Sql.Where :=
      Sql.Where.ofConds ((c.encodeKey k).zipIdx.map fun (v, i) => (i, Sql.Cond.eq v))
    match ks with
    | [] => .not .true_
    | k :: rest => rest.foldl (fun acc k' => .or acc (keyMatch k')) (keyMatch k)

end TableRef

/-- A typed outer-row filter over `t` supporting both `WhereClause` predicates and uncorrelated
semi-join subqueries (`QueryFilter.inSubquery`). Carries its lowerable `Sql.Filter` AST, its pure
Lean evaluator `eval : Db → V → Bool`, and the proved soundness invariant tying `sql.holds` on any
raw state storing `db` to `eval db`. -/
structure QueryFilter {Db K V : Type} [DbState Db] (t : TableRef Db K V) where
  sql : Sql.Filter
  eval : Db → V → Bool
  sound : ∀ raw (db : Db), DbState.Stores raw db → ∀ v, sql.holds raw (t.codec.toRow v) = eval db v
  holdsSub : ∀ raw (db : Db), DbState.Stores raw db → sql.subTables.all (fun sub => raw.holds sub.name) = true

namespace QueryFilter

def ofWhere {Db K V : Type} [DbState Db] {t : TableRef Db K V} (w : WhereClause t.codec) :
    QueryFilter t where
  sql := .base w.sql
  eval _ v := w.eval v
  sound _ _ _ v := w.sound v
  holdsSub _ _ _ := rfl

def and {Db K V : Type} [DbState Db] {t : TableRef Db K V} (a b : QueryFilter t) :
    QueryFilter t where
  sql := .and a.sql b.sql
  eval db v := a.eval db v && b.eval db v
  sound raw db hr v := by simp [Sql.Filter.holds, a.sound raw db hr v, b.sound raw db hr v]
  holdsSub raw db hr := by
    simp [Sql.Filter.subTables, a.holdsSub raw db hr, b.holdsSub raw db hr]

def or {Db K V : Type} [DbState Db] {t : TableRef Db K V} (a b : QueryFilter t) :
    QueryFilter t where
  sql := .or a.sql b.sql
  eval db v := a.eval db v || b.eval db v
  sound raw db hr v := by simp [Sql.Filter.holds, a.sound raw db hr v, b.sound raw db hr v]
  holdsSub raw db hr := by
    simp [Sql.Filter.subTables, a.holdsSub raw db hr, b.holdsSub raw db hr]

def not {Db K V : Type} [DbState Db] {t : TableRef Db K V} (f : QueryFilter t) :
    QueryFilter t where
  sql := .not f.sql
  eval db v := !(f.eval db v)
  sound raw db hr v := by simp [Sql.Filter.holds, f.sound raw db hr v]
  holdsSub raw db hr := f.holdsSub raw db hr

/-- Typed semi-join: `outerCol IN (SELECT innerCol FROM inner WHERE innerWhere)`.
Both columns share the same non-null `Scalar β` type and encoding (`ColumnValue.toValue`). -/
def inSubquery {Db K₁ V₁ K₂ V₂ β : Type} [DbState Db] [Scalar β] [BEq β] [LawfulBEq β]
    {outer : TableRef Db K₁ V₁} (outerCol : Column outer.codec β)
    (inner : TableRef Db K₂ V₂) (innerCol : Column inner.codec β)
    (innerWhere : WhereClause inner.codec := .true_)
    (hOuter : outerCol.encode = ColumnValue.toValue := by rfl)
    (hInner : innerCol.encode = ColumnValue.toValue := by rfl) : QueryFilter outer where
  sql := .inSubquery outerCol.index
    { table := inner.table, col := innerCol.index, where_ := innerWhere.sql }
  eval db v := (inner.getMap db).existsWhere fun iv =>
    innerWhere.eval iv && (outerCol.get v == innerCol.get iv)
  sound raw db hr v := by
    have hrep := inner.stores_get raw db hr
    have hnn : (Scalar.toValue (outerCol.get v) != Sql.Value.null) = true :=
      bne_iff_ne.mpr (Scalar.toValue_ne_null _)
    simp only [Sql.Filter.holds, outerCol.get_encode, hOuter, ColumnValue.toValue_scalar,
      hnn, Bool.true_and, TableMap.existsWhere]
    rw [hrep.rowsPerm.any_eq, List.any_map]
    congr 1
    funext kv
    simp only [Function.comp_apply, innerWhere.sound, innerCol.get_encode, hInner,
      ColumnValue.toValue_scalar, val_compare_eq_iff, Scalar.toValue_beq]
  holdsSub raw db hr := by
    simp [Sql.Filter.subTables, (inner.stores_get raw db hr).holds]

section Eval
variable {Db K V : Type} [DbState Db] {t : TableRef Db K V} (w : WhereClause t.codec)
  (a b : QueryFilter t) (db : Db) (v : V)
@[simp] theorem ofWhere_eval : (ofWhere (t := t) w).eval db v = w.eval v := rfl
@[simp] theorem and_eval : (a.and b).eval db v = (a.eval db v && b.eval db v) := rfl
@[simp] theorem or_eval : (a.or b).eval db v = (a.eval db v || b.eval db v) := rfl
@[simp] theorem not_eval : a.not.eval db v = !(a.eval db v) := rfl
@[simp] theorem inSubquery_eval {K₂ V₂ β : Type} [Scalar β] [BEq β] [LawfulBEq β]
    (outerCol : Column t.codec β) (inner : TableRef Db K₂ V₂) (innerCol : Column inner.codec β)
    (innerWhere : WhereClause inner.codec)
    (hOuter : outerCol.encode = ColumnValue.toValue)
    (hInner : innerCol.encode = ColumnValue.toValue) :
    (inSubquery (outer := t) outerCol inner innerCol innerWhere hOuter hInner).eval db v =
      (inner.getMap db).existsWhere fun iv =>
        innerWhere.eval iv && (outerCol.get v == innerCol.get iv) := rfl
end Eval

end QueryFilter

namespace TableRef

variable {Db K V : Type} [DbState Db]

/-! ### Read operations (`ReadOp`) -/

def getOp [BEq K] (t : TableRef Db K V) (k : K) : ReadSpec Db (Option V) where
  sql := .get t.table (t.codec.encodeKey k)
  decode := decodeOptRow t.codec
  eval db := (t.getMap db).get k

def containsOp [BEq K] (t : TableRef Db K V) (k : K) : ReadSpec Db Bool where
  sql := .get t.table (t.codec.encodeKey k)
  decode
    | .row r? => .ok r?.isSome
    | _ => .error s!"expected optional row from {t.name}"
  eval db := (t.getMap db).contains k

/-- `Sql.Scan.limit_max` when every key fits its columns and the keys fit one scan; otherwise one
past it, which no valid scan has, so the store refuses the read. -/
def getManyLimit {K V : Type} (c : TableCodec K V) (ks : List K) : Nat :=
  if ks.length ≤ Sql.Scan.limit_max && ks.all (fun k => c.table.admitsKey (c.encodeKey k)) then
    Sql.Scan.limit_max
  else Sql.Scan.limit_max + 1

def getManyOp [BEq K] (t : TableRef Db K V) (ks : List K) : ReadSpec Db (List V) where
  sql := .scan { table := t.table, where_ := keyInWhere t.codec ks, limit := getManyLimit t.codec ks }
  decode res := do
    let vs ← decodeRowList t.codec res
    pure (ks.filterMap fun k => vs.find? fun v => t.codec.keyOf v == k)
  eval db := (t.getMap db).getMany ks

def countWhereOp (t : TableRef Db K V) (w : WhereClause t.codec) : ReadSpec Db Nat where
  sql := .count { table := t.table, where_ := w.sql, limit := 0 }
  decode := decodeCount t.name
  eval db := (t.getMap db).countWhere w.eval

def existsWhereOp (t : TableRef Db K V) (w : WhereClause t.codec) : ReadSpec Db Bool where
  sql := .exists_ { table := t.table, where_ := w.sql, limit := 1 }
  decode := decodeBool t.name
  eval db := (t.getMap db).existsWhere w.eval

def scanWhereOp (t : TableRef Db K V) (w : WhereClause t.codec)
    (order : OrderBy t.codec := .pk) (limit : Nat := Sql.Scan.limit_max) : ReadSpec Db (List V) where
  sql := .scan { table := t.table, where_ := w.sql, orderBy := order.specs, limit }
  decode := decodeRowList t.codec
  eval db := (t.getMap db).scanInOrder w.eval order.before limit

def scanKeysetOp {C : Type} (t : TableRef Db K V) (w : WhereClause t.codec)
    (order : KeysetOrder t.codec C) (page : KeysetPage C := .first)
    (limit : Nat := Sql.Scan.limit_max) : ReadSpec Db (List V) where
  sql := .scan
    { table := t.table, where_ := w.sql,
      keyset := (order.cursorOfPage page).map (·.bound),
      orderBy := order.toOrderBy.specs, limit }
  decode := decodeRowList t.codec
  eval db := (t.getMap db).scanKeyset w.eval order.toOrderBy.before
    (order.cursorOfPage page) (fun c v => c.eval v) limit

def countFilterOp (t : TableRef Db K V) (f : QueryFilter t) : ReadSpec Db Nat where
  sql := .countFilter { table := t.table, limit := 0 } f.sql
  decode := decodeCount t.name
  eval db := (t.getMap db).countWhere (f.eval db)

def existsFilterOp (t : TableRef Db K V) (f : QueryFilter t) : ReadSpec Db Bool where
  sql := .existsFilter { table := t.table, limit := 1 } f.sql
  decode := decodeBool t.name
  eval db := (t.getMap db).existsWhere (f.eval db)

def scanFilterOp (t : TableRef Db K V) (f : QueryFilter t)
    (order : OrderBy t.codec := .pk) (limit : Nat := Sql.Scan.limit_max) : ReadSpec Db (List V) where
  sql := .scanFilter { table := t.table, orderBy := order.specs, limit } f.sql
  decode := decodeRowList t.codec
  eval db := (t.getMap db).scanInOrder (f.eval db) order.before limit

def scanKeysetFilterOp {C : Type} (t : TableRef Db K V) (f : QueryFilter t)
    (order : KeysetOrder t.codec C) (page : KeysetPage C := .first)
    (limit : Nat := Sql.Scan.limit_max) : ReadSpec Db (List V) where
  sql := .scanFilter
    { table := t.table,
      keyset := (order.cursorOfPage page).map (·.bound),
      orderBy := order.toOrderBy.specs, limit } f.sql
  decode := decodeRowList t.codec
  eval db := (t.getMap db).scanKeyset (f.eval db) order.toOrderBy.before
    (order.cursorOfPage page) (fun c v => c.eval v) limit

def sumWhereOp (t : TableRef Db K V) (w : WhereClause t.codec)
    (col : Column t.codec Int64) : ReadSpec Db Int64 where
  sql := .aggregate { table := t.table, where_ := w.sql, limit := 0 } .sum col.index
  decode
    | .agg (.sum v) => .ok v
    | _ => .error s!"expected SUM aggregate from {t.name}"
  eval db := (t.getMap db).sumWhere w.eval col.get
  fails db := !fitsInt64 ((t.getMap db).sumExact w.eval col.get)

def minWhereOp (t : TableRef Db K V) (w : WhereClause t.codec)
    (col : Column t.codec Int64) : ReadSpec Db (Option Int64) where
  sql := .aggregate { table := t.table, where_ := w.sql, limit := 0 } .min col.index
  decode
    | .agg (.opt v) => .ok v
    | _ => .error s!"expected MIN aggregate from {t.name}"
  eval db := (t.getMap db).minWhere w.eval col.get

def maxWhereOp (t : TableRef Db K V) (w : WhereClause t.codec)
    (col : Column t.codec Int64) : ReadSpec Db (Option Int64) where
  sql := .aggregate { table := t.table, where_ := w.sql, limit := 0 } .max col.index
  decode
    | .agg (.opt v) => .ok v
    | _ => .error s!"expected MAX aggregate from {t.name}"
  eval db := (t.getMap db).maxWhere w.eval col.get

def avgWhereOp (t : TableRef Db K V) (w : WhereClause t.codec)
    (col : Column t.codec Int64) : ReadSpec Db (Option (Int64 × Nat)) where
  sql := .aggregate { table := t.table, where_ := w.sql, limit := 0 } .avg col.index
  decode
    | .agg (.avg v) => .ok v
    | _ => .error s!"expected AVG aggregate from {t.name}"
  eval db := (t.getMap db).avgWhere w.eval col.get
  fails db := !fitsInt64 ((t.getMap db).sumExact w.eval col.get)

def countByOp {β : Type} [ColumnValue β] [BEq β]
    (t : TableRef Db K V) (col : Column t.codec β)
    (w : WhereClause t.codec := .true_)
    (order : Sql.GroupOrder := .keyAsc)
    (limit : Nat := Sql.Scan.limit_max) : ReadSpec Db (List (β × Nat)) where
  sql := .countBy { table := t.table, where_ := w.sql, limit } col.index order
  decode
    | .groupCounts gs => gs.mapM fun (v, n) =>
      match ColumnValue.ofValue v with
      | some b => .ok (b, n)
      | none => .error s!"failed to decode group key from {t.name}"
    | _ => .error s!"expected groupCounts from {t.name}"
  eval db := (t.getMap db).countBy w.eval col.get
    (fun a b => Sql.Value.compare (col.encode a) (col.encode b))
    (order.beforeOn col.encode) limit

/-! ### Write operations (`WriteOp`) enforcing primary-key & unique secondary-index constraints -/

def insertOp [BEq K] [LawfulBEq K] (t : TableRef Db K V) (v : V) : WriteSpec Db Bool where
  sql := .insert t.table (t.codec.toRow v)
  decode := decodeBool t.name
  eval db :=
    let m := t.getMap db
    if t.clashes m v then (false, db)
    else
      let (ok, m') := m.insert (t.codec.keyOf v) v
      (ok, t.setMap db m')

def upsertOp [BEq K] [LawfulBEq K] (t : TableRef Db K V) (v : V) : WriteSpec Db Bool where
  sql := .upsert t.table (t.codec.toRow v)
  decode := decodeBool t.name
  eval db :=
    let m := t.getMap db
    if t.clashes m v then (false, db)
    else (true, t.setMap db (m.upsert (t.codec.keyOf v) v))

def replaceOp [BEq K] [LawfulBEq K] (t : TableRef Db K V) (v : V) : WriteSpec Db Bool where
  sql := .update t.table (t.codec.toRow v) false
  decode := decodeBool t.name
  eval db :=
    let m := t.getMap db
    if t.clashes m v then (false, db)
    else
      let (ok, m') := m.update (t.codec.keyOf v) (fun _ => v)
      (ok, t.setMap db m')

def replaceReturningOp [BEq K] [LawfulBEq K] (t : TableRef Db K V) (v : V) :
    WriteSpec Db (Option V) where
  sql := .update t.table (t.codec.toRow v) true
  decode := decodeOptRow t.codec
  eval db :=
    let m := t.getMap db
    if t.clashes m v then (none, db)
    else
      let (r, m') := m.updateReturning (t.codec.keyOf v) (fun _ => v)
      (r, t.setMap db m')

def patchOp [BEq K] [LawfulBEq K] (t : TableRef Db K V) (k : K)
    (sets : SetClause t.codec) : WriteSpec Db Bool where
  sql := .patch t.table (t.codec.encodeKey k) sets.sql false
  decode := decodeBool t.name
  eval db :=
    let (r, m') := t.patchMap (t.getMap db) k sets
    (r.isSome, t.setMap db m')

def patchReturningOp [BEq K] [LawfulBEq K] (t : TableRef Db K V) (k : K)
    (sets : SetClause t.codec) : WriteSpec Db (Option V) where
  sql := .patch t.table (t.codec.encodeKey k) sets.sql true
  decode := decodeOptRow t.codec
  eval db :=
    let (r, m') := t.patchMap (t.getMap db) k sets
    (r, t.setMap db m')

def updateWhereOp (t : TableRef Db K V) (w : WhereClause t.codec)
    (sets : SetClause t.codec) : WriteSpec Db (List V) where
  sql := .updateWhere t.table sets.sql true w.sql
  decode res := (decodeRowList t.codec res).map fun vs =>
    vs.mergeSort (OrderBy.pk (t := t.codec)).before
  eval db :=
    let m := t.getMap db
    if t.updateWhereClashes m w sets then ([], db)
    else
      let (rs, m') := m.updateWhere w.eval sets.apply
      (rs.mergeSort (OrderBy.pk (t := t.codec)).before, t.setMap db m')

def updateWhereCountOp (t : TableRef Db K V) (w : WhereClause t.codec)
    (sets : SetClause t.codec) : WriteSpec Db Nat where
  sql := .updateWhere t.table sets.sql false w.sql
  decode := decodeCount t.name
  eval db :=
    let m := t.getMap db
    if t.updateWhereClashes m w sets then (0, db)
    else
      let (rs, m') := m.updateWhere w.eval sets.apply
      (rs.length, t.setMap db m')

def deleteOp [BEq K] (t : TableRef Db K V) (k : K) : WriteSpec Db Bool where
  sql := .delete t.table (t.codec.encodeKey k) false
  decode := decodeBool t.name
  eval db :=
    let (old, m') := (t.getMap db).deleteReturning k
    (old.isSome, t.setMap db m')

def deleteReturningOp [BEq K] (t : TableRef Db K V) (k : K) : WriteSpec Db (Option V) where
  sql := .delete t.table (t.codec.encodeKey k) true
  decode := decodeOptRow t.codec
  eval db :=
    let (old, m') := (t.getMap db).deleteReturning k
    (old, t.setMap db m')

def deleteWhereOp (t : TableRef Db K V) (w : WhereClause t.codec) : WriteSpec Db (List V) where
  sql := .deleteWhere t.table true w.sql
  decode res := (decodeRowList t.codec res).map fun vs =>
    vs.mergeSort (OrderBy.pk (t := t.codec)).before
  eval db :=
    let (rs, m') := (t.getMap db).deleteWhere w.eval
    (rs.mergeSort (OrderBy.pk (t := t.codec)).before, t.setMap db m')

def deleteWhereCountOp (t : TableRef Db K V) (w : WhereClause t.codec) : WriteSpec Db Nat where
  sql := .deleteWhere t.table false w.sql
  decode := decodeCount t.name
  eval db :=
    let (rs, m') := (t.getMap db).deleteWhere w.eval
    (rs.length, t.setMap db m')

end TableRef

end Lanes.Db
