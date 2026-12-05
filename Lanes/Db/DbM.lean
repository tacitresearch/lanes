/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Std.Async
public import Lanes.Data.Moment
public import Lanes.Db.Call
public import Lanes.Db.Columns
public import Lanes.Db.TableMap

/-!
Production single effect-indexed database monad `DbM (.read | .write) Db α` (`QueryM`, `TxnM`)
with genuinely SQL-executable steps (`ReadOp`, `WriteOp`, `SqlOp`, `SqlResult`, `DbM.runViaSql`),
typed SQL clause ASTs (`WhereClause`, `OrderBy`, `SetClause`, `KeysetCursor`) built from `ColOf`,
concrete `TableRef` lenses carrying `TableCodec`, SQL-lowering soundness theorems, `Moment`/`now`,
lazy retry-memoized `freshId`, applicative `both` pipelining, indexed write interface
(`CmdHandler`, `TypedStore`, `TypedRunner`), partial and total weakest preconditions (`DbM.wp`,
`DbM.wpTotal`, `DbM.commits`), `QueryM.preserves_all`, `CmdPreserves`, and the `db_wp` tactic.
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

private theorem val_compare_eq_iff (a b : Value) : (a.compare b == .eq) = (a == b) := by
  cases a with
  | null => cases b <;> rfl
  | int x =>
    cases b with
    | int y =>
      simp only [Value.compare, int_compare_eq_iff]
      by_cases hxy : x = y
      · subst hxy; simp
      · have hne : x.toInt ≠ y.toInt := fun h => hxy (Int64.toInt_inj.mp h)
        simp [beq_eq_false_iff_ne.mpr hne, hxy]
    | null | bytes _ | text _ | bool _ => rfl
  | bytes x =>
    cases b with
    | bytes y =>
      simp only [Value.compare, byteArray_compare_eq_iff]
      by_cases hxy : x = y
      · subst hxy; simp
      · have hne : Value.bytes x ≠ Value.bytes y := fun h => hxy (Value.bytes.inj h)
        simp [beq_eq_false_iff_ne.mpr hxy, beq_eq_false_iff_ne.mpr hne]
    | null | int _ | text _ | bool _ => rfl
  | text x =>
    cases b with
    | text y =>
      simp only [Value.compare, string_compare_eq_iff]
      by_cases hxy : x = y
      · subst hxy; simp
      · have hne : Value.text x ≠ Value.text y := fun h => hxy (Value.text.inj h)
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

/-- A typed SQL `WHERE` predicate over rows of `t` carrying both its lowerable `SqlWhere` AST and
its pure Lean evaluator `eval`, with a proved soundness invariant `sound` tying them together. -/
structure WhereClause {V : Type} (t : TableOf V) where
  sql : SqlWhere
  eval : V → Bool
  sound : ∀ v, sql.holds (t.toRow v) = eval v

namespace WhereClause

def true_ {V : Type} {t : TableOf V} : WhereClause t where
  sql := .true_
  eval _ := true
  sound _ := rfl

def and {V : Type} {t : TableOf V} (a b : WhereClause t) : WhereClause t where
  sql := .and a.sql b.sql
  eval v := a.eval v && b.eval v
  sound v := by simp [SqlWhere.holds, a.sound, b.sound]

def or {V : Type} {t : TableOf V} (a b : WhereClause t) : WhereClause t where
  sql := .or a.sql b.sql
  eval v := a.eval v || b.eval v
  sound v := by simp [SqlWhere.holds, a.sound, b.sound]

def not {V : Type} {t : TableOf V} (a : WhereClause t) : WhereClause t where
  sql := .not a.sql
  eval v := !(a.eval v)
  sound v := by simp [SqlWhere.holds, a.sound]

end WhereClause

def flipOrder : Ordering → Ordering
  | .lt => .gt
  | .gt => .lt
  | .eq => .eq

/-- Row comparison along a list of `OrderSpec`s (before the primary-key tie-break). -/
def compareSpecs : List OrderSpec → Row → Row → Ordering
  | [], _, _ => .eq
  | sp :: rest, a, b =>
    let c := Value.compare (a.getD sp.column .null) (b.getD sp.column .null)
    let dir := match sp.order with | .asc => c | .desc => flipOrder c
    dir.then (compareSpecs rest a b)

theorem compareSpecs_append (s₁ s₂ : List OrderSpec) (a b : Row) :
    compareSpecs (s₁ ++ s₂) a b = (compareSpecs s₁ a b).then (compareSpecs s₂ a b) := by
  induction s₁ with
  | nil => rfl
  | cons sp rest ih =>
    simp only [List.cons_append, compareSpecs]
    rw [ih, Ordering.then_assoc]

theorem RichScan.compareBy_eq_compareSpecs (specs : List OrderSpec) (tbl : Table) (a b : Row) :
    RichScan.compareBy specs tbl a b =
      (compareSpecs specs a b).then (compareRows (tbl.keyOf a) (tbl.keyOf b)) := by
  induction specs with
  | nil => rfl
  | cons sp rest ih =>
    simp only [RichScan.compareBy, RichScan.compareBy.go, compareSpecs] at ih ⊢
    rw [ih, Ordering.then_assoc]
    rfl

/-- A typed SQL `ORDER BY` specification over `t` carrying both `List OrderSpec` and its matching
Lean comparator, proved to agree with `compareSpecs` (and therefore `RichScan.compareBy`) on
encoded rows. -/
structure OrderBy {V : Type} (t : TableOf V) where
  specs : List OrderSpec
  cmp : V → V → Ordering
  sound : ∀ a b, compareSpecs specs (t.toRow a) (t.toRow b) = cmp a b

namespace OrderBy

def pk {V : Type} {t : TableOf V} : OrderBy t where
  specs := []
  cmp _ _ := .eq
  sound _ _ := rfl

def «then» {V : Type} {t : TableOf V} (o₁ o₂ : OrderBy t) : OrderBy t where
  specs := o₁.specs ++ o₂.specs
  cmp a b := (o₁.cmp a b).then (o₂.cmp a b)
  sound a b := by rw [compareSpecs_append, o₁.sound, o₂.sound]

instance {V : Type} {t : TableOf V} : Append (OrderBy t) := ⟨OrderBy.then⟩

/-- Total ordering comparator with primary-key tie-break, matching `RichScan.before` exactly. -/
def before {V : Type} {t : TableOf V} (o : OrderBy t) (a b : V) : Bool :=
  ((o.cmp a b).then (compareRows (t.table.keyOf (t.toRow a)) (t.table.keyOf (t.toRow b)))) != .gt

theorem before_eq_richScan {V : Type} {t : TableOf V} (o : OrderBy t) (s : RichScan)
    (ht : s.table = t.table) (ho : s.orderBy = o.specs) (a b : V) :
    s.before (t.toRow a) (t.toRow b) = o.before a b := by
  simp only [RichScan.before, ht, ho, RichScan.compareBy_eq_compareSpecs, o.sound, before]

end OrderBy

/-- A typed SQL `SET` clause over non-key columns of `t`, carrying both `List (Nat × Value)` and
its pure Lean row transformer `apply`, proved to commute with `t.toRow`. -/
structure SetClause {V : Type} (t : TableOf V) where
  sql : List (Nat × Value)
  apply : V → V
  sound : ∀ v, applySets (t.toRow v) sql = t.toRow (apply v)
  nonKey : ∀ p ∈ sql, t.table.key ≤ p.1

namespace SetClause

def andThen {V : Type} {t : TableOf V} (s₁ s₂ : SetClause t) : SetClause t where
  sql := s₁.sql ++ s₂.sql
  apply v := s₂.apply (s₁.apply v)
  sound v := by
    unfold applySets
    rw [List.foldl_append]
    change applySets (applySets (t.toRow v) s₁.sql) s₂.sql = _
    rw [s₁.sound, s₂.sound]
  nonKey p hp := by
    rcases List.mem_append.mp hp with h | h
    · exact s₁.nonKey p h
    · exact s₂.nonKey p h

instance {V : Type} {t : TableOf V} : Append (SetClause t) := ⟨SetClause.andThen⟩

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

private theorem take_applySets_ge (r : Row) (k : Nat) (sets : List (Nat × Value))
    (hge : ∀ p ∈ sets, k ≤ p.1) : (applySets r sets).take k = r.take k := by
  induction sets generalizing r with
  | nil => rfl
  | cons p rest ih =>
    have h1 : k ≤ p.1 := hge p List.mem_cons_self
    have hrest : ∀ q ∈ rest, k ≤ q.1 := fun q hq => hge q (List.mem_cons_of_mem _ hq)
    change (applySets (r.set p.1 p.2) rest).take k = r.take k
    rw [ih (r.set p.1 p.2) hrest, take_set_ge r k p.1 p.2 h1]

theorem apply_preserves_key {V : Type} {t : TableOf V} (s : SetClause t) (v : V) :
    t.table.keyOf (t.toRow (s.apply v)) = t.table.keyOf (t.toRow v) := by
  rw [← s.sound v]
  exact take_applySets_ge (t.toRow v) t.table.key s.sql s.nonKey

end SetClause

/-- A typed SQL tuple keyset cursor over `t` carrying both `KeysetBound` and its Lean evaluator
`eval`, proved to agree with `KeysetBound.holds` on encoded rows. -/
structure KeysetCursor {V : Type} (t : TableOf V) where
  bound : KeysetBound
  eval : V → Bool
  sound : ∀ v, bound.holds (t.toRow v) = eval v

namespace KeysetCursor

def cmpMatches (order : Order) (inclusive : Bool) (ord : Ordering) : Bool :=
  match order, inclusive with
  | .asc, false => ord == .gt
  | .asc, true => ord != .lt
  | .desc, false => ord == .lt
  | .desc, true => ord != .gt

def of1 {V β : Type} {t : TableOf V} [Scalar β] (c₁ : ColOf t β) (v₁ : β)
    (order : Order := .asc) (inclusive : Bool := false) : KeysetCursor t where
  bound := { columns := [c₁.index], values := [c₁.encode v₁], order, inclusive }
  eval v := cmpMatches order inclusive (compareRows [c₁.encode (c₁.get v)] [c₁.encode v₁])
  sound v := by
    simp only [KeysetBound.holds, cmpMatches, List.map_cons, List.map_nil, c₁.get_encode]; rfl

def of2 {V β₁ β₂ : Type} {t : TableOf V} [Scalar β₁] [Scalar β₂]
    (c₁ : ColOf t β₁) (v₁ : β₁) (c₂ : ColOf t β₂) (v₂ : β₂)
    (order : Order := .asc) (inclusive : Bool := false) : KeysetCursor t where
  bound := { columns := [c₁.index, c₂.index], values := [c₁.encode v₁, c₂.encode v₂], order, inclusive }
  eval v := cmpMatches order inclusive
    (compareRows [c₁.encode (c₁.get v), c₂.encode (c₂.get v)] [c₁.encode v₁, c₂.encode v₂])
  sound v := by
    simp only [KeysetBound.holds, cmpMatches, List.map_cons, List.map_nil, c₁.get_encode, c₂.get_encode]; rfl

def of3 {V β₁ β₂ β₃ : Type} {t : TableOf V} [Scalar β₁] [Scalar β₂] [Scalar β₃]
    (c₁ : ColOf t β₁) (v₁ : β₁) (c₂ : ColOf t β₂) (v₂ : β₂) (c₃ : ColOf t β₃) (v₃ : β₃)
    (order : Order := .asc) (inclusive : Bool := false) : KeysetCursor t where
  bound :=
    { columns := [c₁.index, c₂.index, c₃.index],
      values := [c₁.encode v₁, c₂.encode v₂, c₃.encode v₃],
      order, inclusive }
  eval v := cmpMatches order inclusive
    (compareRows [c₁.encode (c₁.get v), c₂.encode (c₂.get v), c₃.encode (c₃.get v)]
      [c₁.encode v₁, c₂.encode v₂, c₃.encode v₃])
  sound v := by
    simp only [KeysetBound.holds, cmpMatches, List.map_cons, List.map_nil,
      c₁.get_encode, c₂.get_encode, c₃.get_encode]; rfl

end KeysetCursor

/-! ## Typed `ColOf` combinators for `WhereClause`, `OrderBy`, and `SetClause` -/

namespace ColOf

private theorem scalar_toValue_bne_null {α : Type} [Scalar α] (a : α) :
    (Scalar.toValue a != .null) = true := by
  have hne := Scalar.toValue_ne_null a
  simp [bne, beq_eq_false_iff_ne.mpr hne]

private theorem scalar_toValue_beq_null {α : Type} [Scalar α] (a : α) :
    (Scalar.toValue a == .null) = false :=
  beq_eq_false_iff_ne.mpr (Scalar.toValue_ne_null a)

/-- `col IS NULL` on an `Option α` column. -/
def isNull {V α : Type} {t : TableOf V} [Scalar α] (col : ColOf t (Option α))
    (henc : col.encode = ColumnOf.toValue := by rfl) : WhereClause t where
  sql := .atom col.index .isNull
  eval v := (col.get v).isNone
  sound v := by
    simp only [SqlWhere.holds, col.get_encode, henc, SqlCond.holds]
    cases col.get v with
    | none => rfl
    | some a => exact scalar_toValue_beq_null a

/-- `col IS NOT NULL` on an `Option α` column. -/
def isNotNull {V α : Type} {t : TableOf V} [Scalar α] (col : ColOf t (Option α))
    (henc : col.encode = ColumnOf.toValue := by rfl) : WhereClause t where
  sql := .atom col.index .isNotNull
  eval v := (col.get v).isSome
  sound v := by
    simp only [SqlWhere.holds, col.get_encode, henc, SqlCond.holds]
    cases col.get v with
    | none => rfl
    | some a => exact scalar_toValue_bne_null a

/-- `col = $1` on a nullable `Option α` column (false when `col IS NULL`, matching SQL). -/
def eqSome {V α : Type} {t : TableOf V} [Scalar α] [BEq α] [LawfulBEq α]
    (col : ColOf t (Option α)) (x : α)
    (henc : col.encode = ColumnOf.toValue := by rfl) : WhereClause t where
  sql := .atom col.index (.eq (Scalar.toValue x))
  eval v := col.get v == some x
  sound v := by
    simp only [SqlWhere.holds, col.get_encode, henc, SqlCond.holds]
    cases col.get v with
    | none => rfl
    | some a =>
      simp only [ColumnOf.toValue_some, scalar_toValue_bne_null, Bool.true_and,
        val_compare_eq_iff, Scalar.toValue_beq]
      by_cases h : a = x
      · subst h; simp
      · simp [beq_eq_false_iff_ne.mpr h]

/-- `col <> $1` on a nullable `Option α` column (false when `col IS NULL`, matching SQL). -/
def neSome {V α : Type} {t : TableOf V} [Scalar α] [BEq α] [LawfulBEq α]
    (col : ColOf t (Option α)) (x : α)
    (henc : col.encode = ColumnOf.toValue := by rfl) : WhereClause t where
  sql := .atom col.index (.ne (Scalar.toValue x))
  eval v := match col.get v with | none => false | some a => a != x
  sound v := by
    simp only [SqlWhere.holds, col.get_encode, henc, SqlCond.holds]
    cases col.get v with
    | none => rfl
    | some a =>
      simp only [ColumnOf.toValue_some, scalar_toValue_bne_null, Bool.true_and]
      simp only [bne, val_compare_eq_iff, Scalar.toValue_beq]

/-- `col = $1` on a non-null `Scalar β` column. -/
def eq {V β : Type} {t : TableOf V} [Scalar β] [BEq β] [LawfulBEq β]
    (col : ColOf t β) (x : β)
    (henc : col.encode = ColumnOf.toValue := by rfl) : WhereClause t where
  sql := .atom col.index (.eq (Scalar.toValue x))
  eval v := col.get v == x
  sound v := by
    simp only [SqlWhere.holds, col.get_encode, henc, SqlCond.holds, ColumnOf.toValue_scalar,
      scalar_toValue_bne_null, Bool.true_and, val_compare_eq_iff, Scalar.toValue_beq]

/-- `col <> $1` on a non-null `Scalar β` column. -/
def ne {V β : Type} {t : TableOf V} [Scalar β] [BEq β] [LawfulBEq β]
    (col : ColOf t β) (x : β)
    (henc : col.encode = ColumnOf.toValue := by rfl) : WhereClause t where
  sql := .atom col.index (.ne (Scalar.toValue x))
  eval v := col.get v != x
  sound v := by
    simp only [SqlWhere.holds, col.get_encode, henc, SqlCond.holds, ColumnOf.toValue_scalar,
      scalar_toValue_bne_null, Bool.true_and]
    simp only [bne, val_compare_eq_iff, Scalar.toValue_beq]

/-- `col = ANY($1)` on a non-null `Scalar β` column. -/
def anyOf {V β : Type} {t : TableOf V} [Scalar β] [BEq β] [LawfulBEq β]
    (col : ColOf t β) (xs : List β)
    (henc : col.encode = ColumnOf.toValue := by rfl) : WhereClause t where
  sql := .atom col.index (.anyOf (xs.map Scalar.toValue))
  eval v := xs.contains (col.get v)
  sound v := by
    simp only [SqlWhere.holds, col.get_encode, henc, SqlCond.holds, ColumnOf.toValue_scalar,
      scalar_toValue_bne_null, Bool.true_and, List.any_map]
    induction xs with
    | nil => rfl
    | cons y ys ih =>
      simp only [List.any_cons, List.contains_cons, Function.comp_apply]
      rw [ih, val_compare_eq_iff, Scalar.toValue_beq]

private theorem val_int_bne_null (a : Int64) : (Value.int a != .null) = true := rfl

private theorem int64_lt_compare (a b : Int64) :
    (Value.compare (.int a) (.int b) == .lt) = decide (a < b) := by
  simp only [Value.compare, Ord.compare, compareOfLessAndEq, Int64.lt_iff_toInt_lt]
  by_cases h1 : a.toInt < b.toInt
  · simp [h1]
  · by_cases h2 : a.toInt = b.toInt <;> simp [h1, h2]

private theorem int64_le_compare (a b : Int64) :
    (Value.compare (.int a) (.int b) != .gt) = decide (a ≤ b) := by
  simp only [Value.compare, Ord.compare, compareOfLessAndEq, Int64.le_iff_toInt_le]
  by_cases h1 : a.toInt < b.toInt
  · have hle : a.toInt ≤ b.toInt := Int.le_of_lt h1
    simp [h1, hle]
  · by_cases h2 : a.toInt = b.toInt
    · simp [h2]
    · have hnle : ¬ a.toInt ≤ b.toInt := by omega
      simp [h1, h2, hnle]

private theorem int64_gt_compare (a b : Int64) :
    (Value.compare (.int a) (.int b) == .gt) = decide (b < a) := by
  simp only [Value.compare, Ord.compare, compareOfLessAndEq, Int64.lt_iff_toInt_lt]
  by_cases h1 : a.toInt < b.toInt
  · have hng : ¬ b.toInt < a.toInt := by omega
    simp [h1, hng]
  · by_cases h2 : a.toInt = b.toInt
    · simp [h2]
    · have hg : b.toInt < a.toInt := by omega
      simp [h1, h2, hg]

private theorem int64_ge_compare (a b : Int64) :
    (Value.compare (.int a) (.int b) != .lt) = decide (b ≤ a) := by
  simp only [Value.compare, Ord.compare, compareOfLessAndEq, Int64.le_iff_toInt_le]
  by_cases h1 : a.toInt < b.toInt
  · have hng : ¬ b.toInt ≤ a.toInt := by omega
    simp [h1, hng]
  · by_cases h2 : a.toInt = b.toInt
    · simp [h2]
    · have hg : b.toInt ≤ a.toInt := by omega
      simp [h1, h2, hg]

/-- `col < $1` on an `Int64` column. -/
def lt {V : Type} {t : TableOf V} (col : ColOf t Int64) (x : Int64)
    (henc : col.encode = ColumnOf.toValue := by rfl) : WhereClause t where
  sql := .atom col.index (.lt (.int x))
  eval v := decide (col.get v < x)
  sound v := by
    simp only [SqlWhere.holds, col.get_encode, henc, SqlCond.holds, ColumnOf.toValue_scalar,
      Scalar.toValue_int64, val_int_bne_null, Bool.true_and, int64_lt_compare]

/-- `col <= $1` on an `Int64` column. -/
def le {V : Type} {t : TableOf V} (col : ColOf t Int64) (x : Int64)
    (henc : col.encode = ColumnOf.toValue := by rfl) : WhereClause t where
  sql := .atom col.index (.le (.int x))
  eval v := decide (col.get v ≤ x)
  sound v := by
    simp only [SqlWhere.holds, col.get_encode, henc, SqlCond.holds, ColumnOf.toValue_scalar,
      Scalar.toValue_int64, val_int_bne_null, Bool.true_and, int64_le_compare]

/-- `col > $1` on an `Int64` column. -/
def gt {V : Type} {t : TableOf V} (col : ColOf t Int64) (x : Int64)
    (henc : col.encode = ColumnOf.toValue := by rfl) : WhereClause t where
  sql := .atom col.index (.gt (.int x))
  eval v := decide (x < col.get v)
  sound v := by
    simp only [SqlWhere.holds, col.get_encode, henc, SqlCond.holds, ColumnOf.toValue_scalar,
      Scalar.toValue_int64, val_int_bne_null, Bool.true_and, int64_gt_compare]

/-- `col >= $1` on an `Int64` column. -/
def ge {V : Type} {t : TableOf V} (col : ColOf t Int64) (x : Int64)
    (henc : col.encode = ColumnOf.toValue := by rfl) : WhereClause t where
  sql := .atom col.index (.ge (.int x))
  eval v := decide (x ≤ col.get v)
  sound v := by
    simp only [SqlWhere.holds, col.get_encode, henc, SqlCond.holds, ColumnOf.toValue_scalar,
      Scalar.toValue_int64, val_int_bne_null, Bool.true_and, int64_ge_compare]

/-- Generic `<` on any `Scalar β` column (ordered by wire `Value.compare`). -/
def cmpLt {V β : Type} {t : TableOf V} [Scalar β] (col : ColOf t β) (x : β)
    (henc : col.encode = ColumnOf.toValue := by rfl) : WhereClause t where
  sql := .atom col.index (.lt (Scalar.toValue x))
  eval v := (Scalar.toValue (col.get v)).compare (Scalar.toValue x) == .lt
  sound v := by
    simp only [SqlWhere.holds, col.get_encode, henc, SqlCond.holds, ColumnOf.toValue_scalar,
      scalar_toValue_bne_null, Bool.true_and]

/-- Generic `<=` on any `Scalar β` column (ordered by wire `Value.compare`). -/
def cmpLe {V β : Type} {t : TableOf V} [Scalar β] (col : ColOf t β) (x : β)
    (henc : col.encode = ColumnOf.toValue := by rfl) : WhereClause t where
  sql := .atom col.index (.le (Scalar.toValue x))
  eval v := (Scalar.toValue (col.get v)).compare (Scalar.toValue x) != .gt
  sound v := by
    simp only [SqlWhere.holds, col.get_encode, henc, SqlCond.holds, ColumnOf.toValue_scalar,
      scalar_toValue_bne_null, Bool.true_and]

/-- Generic `>` on any `Scalar β` column (ordered by wire `Value.compare`). -/
def cmpGt {V β : Type} {t : TableOf V} [Scalar β] (col : ColOf t β) (x : β)
    (henc : col.encode = ColumnOf.toValue := by rfl) : WhereClause t where
  sql := .atom col.index (.gt (Scalar.toValue x))
  eval v := (Scalar.toValue (col.get v)).compare (Scalar.toValue x) == .gt
  sound v := by
    simp only [SqlWhere.holds, col.get_encode, henc, SqlCond.holds, ColumnOf.toValue_scalar,
      scalar_toValue_bne_null, Bool.true_and]

/-- Generic `>=` on any `Scalar β` column (ordered by wire `Value.compare`). -/
def cmpGe {V β : Type} {t : TableOf V} [Scalar β] (col : ColOf t β) (x : β)
    (henc : col.encode = ColumnOf.toValue := by rfl) : WhereClause t where
  sql := .atom col.index (.ge (Scalar.toValue x))
  eval v := (Scalar.toValue (col.get v)).compare (Scalar.toValue x) != .lt
  sound v := by
    simp only [SqlWhere.holds, col.get_encode, henc, SqlCond.holds, ColumnOf.toValue_scalar,
      scalar_toValue_bne_null, Bool.true_and]

/-- `col LIKE $1` on a `String` column. -/
def like {V : Type} {t : TableOf V} (col : ColOf t String) (pat : String)
    (henc : col.encode = ColumnOf.toValue := by rfl) : WhereClause t where
  sql := .atom col.index (.like pat)
  eval v := sqlLike (col.get v) pat
  sound v := by
    simp only [SqlWhere.holds, col.get_encode, henc, SqlCond.holds, ColumnOf.toValue_scalar,
      Scalar.toValue_string]

/-- `col ILIKE $1` on a `String` column. -/
def ilike {V : Type} {t : TableOf V} (col : ColOf t String) (pat : String)
    (henc : col.encode = ColumnOf.toValue := by rfl) : WhereClause t where
  sql := .atom col.index (.ilike pat)
  eval v := sqlILike (col.get v) pat
  sound v := by
    simp only [SqlWhere.holds, col.get_encode, henc, SqlCond.holds, ColumnOf.toValue_scalar,
      Scalar.toValue_string]

/-- `ORDER BY col ASC`. -/
def asc {V β : Type} {t : TableOf V} (col : ColOf t β) : OrderBy t where
  specs := [{ column := col.index, order := .asc }]
  cmp a b := Value.compare (col.encode (col.get a)) (col.encode (col.get b))
  sound a b := by
    simp only [compareSpecs, col.get_encode, Ordering.then_eq]

/-- `ORDER BY col DESC`. -/
def desc {V β : Type} {t : TableOf V} (col : ColOf t β) : OrderBy t where
  specs := [{ column := col.index, order := .desc }]
  cmp a b := flipOrder (Value.compare (col.encode (col.get a)) (col.encode (col.get b)))
  sound a b := by
    simp only [compareSpecs, col.get_encode, Ordering.then_eq]

/-- `SET col = $1` on a non-key column. -/
def setCol {V β : Type} {t : TableOf V} (col : ColOf t β) (val : β)
    (hnk : t.table.key ≤ col.index := by decide) : SetClause t where
  sql := [(col.index, col.encode val)]
  apply v := col.set v val
  sound v := by simp [applySets, col.set_encode]
  nonKey p hp := by
    simp only [List.mem_singleton] at hp
    subst hp
    exact hnk

end ColOf

/-! ## SQL-executable step descriptors (`ReadOp`, `WriteOp`) & `DbM (.read | .write)` -/

/-- A genuinely SQL-executable read step: carries the wire `SqlOp`, its response decoder
`decode : SqlResult → Except String β` (for PostgreSQL, SQLite, and `DbM.runViaSql`), and its
pure semantic evaluator `eval : Db → β` (for `DbM.run`, `DbM.wp`, and `db_wp`). -/
structure ReadOp (Db β : Type) where
  sql : SqlOp
  decode : SqlResult → Except String β
  eval : Db → β

/-- A genuinely SQL-executable write step: carries the wire `SqlOp`, its response decoder
`decode : SqlResult → Except String β`, and its pure state transformer `eval : Db → β × Db`. -/
structure WriteOp (Db β : Type) where
  sql : SqlOp
  decode : SqlResult → Except String β
  eval : Db → β × Db

inductive Effect where
  | read
  | write
  deriving DecidableEq, Repr

/-- Single effect-indexed monad for both read-only `QueryM` (`Effect.read`) and
`SERIALIZABLE` `TxnM` (`Effect.write`). `freshIdK` and `write` carry `eff = .write` so they are
statically excluded from `QueryM`, while `eff` and `Db` stay parameters for effortless structural
induction. Every `read` and `write` step carries a real `SqlOp` + `decode` so PostgreSQL and SQLite
drivers execute `DbM` directly over SQL without ever touching `eval`. -/
inductive DbM (eff : Effect) (Db : Type) : Type → Type 1 where
  | pure {α} : α → DbM eff Db α
  | abort {α} : String → DbM eff Db α
  | moment {α} : (Moment → DbM eff Db α) → DbM eff Db α
  | freshIdK {α} (hw : eff = .write) : (Int64 → DbM eff Db α) → DbM eff Db α
  | read {α β} (op : ReadOp Db β) (k : β → DbM eff Db α) : DbM eff Db α
  | write {α β} (hw : eff = .write) (op : WriteOp Db β) (k : β → DbM eff Db α) : DbM eff Db α
  | bothK {α β γ} (left : DbM eff Db β) (right : DbM eff Db γ)
      (k : β × γ → DbM eff Db α) : DbM eff Db α

abbrev QueryM (Db α : Type) := DbM .read Db α
abbrev TxnM (Db α : Type) := DbM .write Db α

namespace DbM

def bind {eff : Effect} {Db α β : Type} : DbM eff Db α → (α → DbM eff Db β) → DbM eff Db β
  | .pure a, f => f a
  | .abort why, _ => .abort why
  | .moment k, f => .moment fun m => bind (k m) f
  | .freshIdK hw k, f => .freshIdK hw fun id => bind (k id) f
  | .read op k, f => .read op fun r => bind (k r) f
  | .write hw op k, f => .write hw op fun r => bind (k r) f
  | .bothK l r k, f => .bothK l r fun ab => bind (k ab) f

instance {eff : Effect} {Db : Type} : Monad (DbM eff Db) where
  pure := DbM.pure
  bind := DbM.bind

theorem bind_pure {eff : Effect} {Db α : Type} (t : DbM eff Db α) : t.bind DbM.pure = t := by
  induction t with
  | pure _ => rfl
  | abort _ => rfl
  | moment k ih => simp only [bind]; congr; funext m; exact ih m
  | freshIdK hw k ih => simp only [bind]; congr; funext id; exact ih id
  | read op k ih => simp only [bind]; congr; funext r; exact ih r
  | write hw op k ih => simp only [bind]; congr; funext r; exact ih r
  | bothK l r k _ _ ihk => simp only [bind]; congr; funext ab; exact ihk ab

theorem bind_assoc {eff : Effect} {Db α β γ : Type} (t : DbM eff Db α)
    (f : α → DbM eff Db β) (g : β → DbM eff Db γ) :
    (t.bind f).bind g = t.bind fun a => (f a).bind g := by
  induction t with
  | pure _ => rfl
  | abort _ => rfl
  | moment k ih => simp only [bind]; congr; funext m; exact ih m f
  | freshIdK hw k ih => simp only [bind]; congr; funext id; exact ih id f
  | read op k ih => simp only [bind]; congr; funext r; exact ih r f
  | write hw op k ih => simp only [bind]; congr; funext r; exact ih r f
  | bothK l r k _ _ ihk => simp only [bind]; congr; funext ab; exact ihk ab f

instance {eff : Effect} {Db : Type} : LawfulMonad (DbM eff Db) := LawfulMonad.mk'
  (id_map := fun t => bind_pure t)
  (pure_bind := fun _ _ => rfl)
  (bind_assoc := bind_assoc)

theorem bind_eq {eff : Effect} {Db α β : Type} (t : DbM eff Db α) (f : α → DbM eff Db β) :
    (t >>= f) = t.bind f := rfl

theorem pure_eq {eff : Effect} {Db α : Type} (a : α) :
    (Pure.pure a : DbM eff Db α) = DbM.pure a := rfl

/-- Embed a read-only `QueryM` into a read-write `TxnM`. -/
def liftQuery {Db α : Type} : QueryM Db α → TxnM Db α
  | .pure a => .pure a
  | .abort why => .abort why
  | .moment k => .moment fun m => liftQuery (k m)
  | .freshIdK hw _ => nomatch hw
  | .read op k => .read op fun r => liftQuery (k r)
  | .write hw _ _ => nomatch hw
  | .bothK l r k => .bothK (liftQuery l) (liftQuery r) fun ab => liftQuery (k ab)

/-- Read the current `Moment` (wall time and trace seed) in either `QueryM` or `TxnM`. -/
def getMoment {eff : Effect} {Db : Type} : DbM eff Db Moment :=
  .moment .pure

/-- Wall time in Unix seconds as `Int64`, available in both `QueryM` and `TxnM`. -/
def now {eff : Effect} {Db : Type} : DbM eff Db Int64 :=
  .moment fun m => .pure (Int64.ofNat (m.now_ms / 1000))

/-- Wall time in Unix milliseconds, available in both `QueryM` and `TxnM`. -/
def nowMs {eff : Effect} {Db : Type} : DbM eff Db Nat :=
  .moment fun m => .pure m.now_ms

/-- Allocate a fresh `Int64` identifier inside a write transaction (lazy and retry-memoized at
runtime; universally quantified in `wp` and `wpTotal`). -/
def freshId {Db : Type} : TxnM Db Int64 :=
  .freshIdK rfl .pure

/-- Applicative pipelining: runs `left` and `right` sequentially in Lean semantics, and compiles to
1-RTT heterogeneous extended-query pipelining on PostgreSQL. -/
def both {eff : Effect} {Db α β : Type} (left : DbM eff Db α) (right : DbM eff Db β) :
    DbM eff Db (α × β) :=
  .bothK left right .pure

end DbM

/-- Read-only raw SQL escape hatch strictly on `QueryM` (`eff = .read`, never `TxnM`): executes
parameterized `$1..$n` SQL inside a `SERIALIZABLE READ ONLY` transaction on SQL backends while
evaluating `spec db` in pure `DbM.run`/`wp` proofs so `QueryM.preserves_all` stays 100% sound. -/
def QueryM.rawSql {Db β : Type} (sql : String) (params : List Value)
    (decode : List Row → Except String β) (spec : Db → β) : QueryM Db β :=
  .read {
    sql := .rawRead sql params
    decode := fun
      | .rows rs => decode rs
      | _ => .error "expected rows from rawRead"
    eval := spec
  } .pure

namespace DbM

/-! ### Deterministic semantics (`run`), lazy retry-memoized `freshId` (`IdMemo`, `runMemo`),
and pure SQL execution (`runViaSql`) -/

/-- Run a `DbM` deterministically over typed state `Db` given a `Moment`, an `Int64` id stream
`ids`, and an initial `db`. Returns `(result, nextDb, nextIdIndex)` on commit. -/
def run {eff : Effect} {Db α : Type} :
    DbM eff Db α → Moment → (Nat → Int64) → Nat → Db → Except String (α × Db × Nat)
  | .pure a, _, _, i, db => .ok (a, db, i)
  | .abort why, _, _, _, _ => .error why
  | .moment k, m, ids, i, db => (k m).run m ids i db
  | .freshIdK _ k, m, ids, i, db => (k (ids i)).run m ids (i + 1) db
  | .read op k, m, ids, i, db => (k (op.eval db)).run m ids i db
  | .write _ op k, m, ids, i, db =>
    let (r, db') := op.eval db
    (k r).run m ids i db'
  | .bothK l r k, m, ids, i, db =>
    match l.run m ids i db with
    | .error e => .error e
    | .ok (a, db₁, i₁) =>
      match r.run m ids i₁ db₁ with
      | .error e => .error e
      | .ok (b, db₂, i₂) => (k (a, b)).run m ids i₂ db₂

/-- Run a read-only `QueryM` (needs no id stream and returns only the answer). -/
def runQuery {Db α : Type} (q : QueryM Db α) (m : Moment) (db : Db) : Except String α :=
  (q.run m (fun _ => 0) 0 db).map (·.1)

/-- Execute a `DbM` purely through `op.sql` and `op.decode` on a raw `Db` (ignoring `op.eval`
completely), proving end-to-end SQL executability for PostgreSQL and SQLite drivers. -/
def runViaSql {eff : Effect} {S α : Type} :
    DbM eff S α → Moment → (Nat → Int64) → Nat → Db → Except String (α × Db × Nat)
  | .pure a, _, _, i, db => .ok (a, db, i)
  | .abort why, _, _, _, _ => .error why
  | .moment k, m, ids, i, db => (k m).runViaSql m ids i db
  | .freshIdK _ k, m, ids, i, db => (k (ids i)).runViaSql m ids (i + 1) db
  | .read op k, m, ids, i, db =>
    match op.sql.exec db with
    | .error e => .error e
    | .ok (res, _) =>
      match op.decode res with
      | .error e => .error e
      | .ok v => (k v).runViaSql m ids i db
  | .write _ op k, m, ids, i, db =>
    match op.sql.exec db with
    | .error e => .error e
    | .ok (res, db') =>
      match op.decode res with
      | .error e => .error e
      | .ok v => (k v).runViaSql m ids i db'
  | .bothK l r k, m, ids, i, db =>
    match l.runViaSql m ids i db with
    | .error e => .error e
    | .ok (a, db₁, i₁) =>
      match r.runViaSql m ids i₁ db₁ with
      | .error e => .error e
      | .ok (b, db₂, i₂) => (k (a, b)).runViaSql m ids i₂ db₂

/-- Run a read-only `QueryM` purely via `op.sql` + `op.decode` on a raw `Db`. -/
def runQueryViaSql {S α : Type} (q : QueryM S α) (m : Moment) (db : Db) : Except String α :=
  (q.runViaSql m (fun _ => 0) 0 db).map (·.1)

/-- Pure retry-memoization buffer for `freshId`: allocates lazily on first demand and replays the
exact same IDs at index `0, 1, …` if a transaction retries after a serialization conflict. -/
structure IdMemo where
  /-- Next fresh id to draw from the underlying sequence when a new slot is needed. -/
  next : Int64 := 1
  /-- IDs already drawn by earlier attempts of this call, in call order. -/
  memo : List Int64 := []
  deriving DecidableEq, Repr

namespace IdMemo

/-- Look up or lazily allocate the `i`-th fresh id of this call. -/
def take (s : IdMemo) (i : Nat) : Int64 × IdMemo :=
  match s.memo[i]? with
  | some id => (id, s)
  | none => (s.next, { next := s.next + 1, memo := s.memo ++ [s.next] })

/-- The infinite id stream represented by `s` starting at slot `i`: reuses memoized entries
first, then yields `s.next, s.next + 1, …`. -/
def stream (s : IdMemo) (idx : Nat) : Int64 :=
  match s.memo[idx]? with
  | some id => id
  | none => s.next + Int64.ofNat (idx - s.memo.length)

theorem take_eq_stream {s : IdMemo} {i : Nat} (hle : i ≤ s.memo.length) :
    (s.take i).1 = s.stream i ∧
      (s.take i).2.stream = s.stream ∧
      i + 1 ≤ (s.take i).2.memo.length := by
  unfold take
  cases hget : s.memo[i]? with
  | some id =>
    have hlt : i < s.memo.length := by
      cases Nat.lt_or_ge i s.memo.length with
      | inl h => exact h
      | inr h => rw [List.getElem?_eq_none h] at hget; cases hget
    refine ⟨by simp [stream, hget], rfl, by dsimp only; omega⟩
  | none =>
    have heq : i = s.memo.length := by
      have hge : s.memo.length ≤ i := List.getElem?_eq_none_iff.mp hget
      omega
    subst heq
    refine ⟨by simp [stream], ?_, by simp⟩
    funext j
    simp only [stream]
    by_cases hlt : j < s.memo.length
    · rw [List.getElem?_append_left hlt, List.getElem?_eq_getElem hlt]
    · by_cases heq : j = s.memo.length
      · subst heq
        rw [List.getElem?_append_right (Nat.le_refl _), List.getElem?_eq_none (Nat.le_refl _)]
        simp
      · have hgt : s.memo.length < j := by omega
        have hlen : (s.memo ++ [s.next]).length = s.memo.length + 1 := by simp
        rw [List.getElem?_eq_none (by omega : s.memo.length ≤ j)]
        rw [List.getElem?_eq_none (by rw [hlen]; omega : (s.memo ++ [s.next]).length ≤ j)]
        rw [hlen]
        have hsub : j - s.memo.length = 1 + (j - (s.memo.length + 1)) := by omega
        rw [hsub, Int64.ofNat_add, Int64.add_assoc]
        rfl

end IdMemo

/-- Execute a `DbM` with lazy, retry-memoized `freshId` allocation. Pass the returned `IdMemo` into
any retry attempt (starting again at slot `0`) so the retry observes the exact same IDs. -/
def runMemo {eff : Effect} {Db α : Type} :
    DbM eff Db α → Moment → IdMemo → Nat → Db → Except String (α × Db × Nat) × IdMemo
  | .pure a, _, memo, i, db => (.ok (a, db, i), memo)
  | .abort why, _, memo, _, _ => (.error why, memo)
  | .moment k, m, memo, i, db => (k m).runMemo m memo i db
  | .freshIdK _ k, m, memo, i, db =>
    let (id, memo') := memo.take i
    (k id).runMemo m memo' (i + 1) db
  | .read op k, m, memo, i, db => (k (op.eval db)).runMemo m memo i db
  | .write _ op k, m, memo, i, db =>
    let (r, db') := op.eval db
    (k r).runMemo m memo i db'
  | .bothK l r k, m, memo, i, db =>
    match l.runMemo m memo i db with
    | (.error e, memo₁) => (.error e, memo₁)
    | (.ok (a, db₁, i₁), memo₁) =>
      match r.runMemo m memo₁ i₁ db₁ with
      | (.error e, memo₂) => (.error e, memo₂)
      | (.ok (b, db₂, i₂), memo₂) => (k (a, b)).runMemo m memo₂ i₂ db₂

/-- Lazy retry-memoized execution (`runMemo`) agrees identically with `run` on `memo.stream`,
and preserves the stream invariant across steps and retries. -/
theorem runMemo_eq_run {eff : Effect} {Db α : Type} (t : DbM eff Db α) (m : Moment)
    (memo : IdMemo) (i : Nat) (db : Db) (hle : i ≤ memo.memo.length) :
    (t.runMemo m memo i db).1 = t.run m memo.stream i db ∧
      (t.runMemo m memo i db).2.stream = memo.stream ∧
      ∀ a db' i', (t.runMemo m memo i db).1 = .ok (a, db', i') →
        i' ≤ (t.runMemo m memo i db).2.memo.length := by
  induction t generalizing memo i db with
  | pure a =>
    exact ⟨rfl, rfl, fun a' db' i' h => by
      simp only [runMemo, Except.ok.injEq, Prod.mk.injEq] at h
      rcases h with ⟨_, _, rfl⟩; exact hle⟩
  | abort why =>
    exact ⟨rfl, rfl, fun _ _ _ h => by cases h⟩
  | moment k ih =>
    exact ih m memo i db hle
  | freshIdK _ k ih =>
    obtain ⟨hid, hst, hle'⟩ := IdMemo.take_eq_stream hle
    have hih := ih (memo.take i).1 (memo.take i).2 (i + 1) db hle'
    simp only [runMemo, run]
    rw [hid]
    rw [hid, hst] at hih
    exact hih
  | read op k ih =>
    exact ih (op.eval db) memo i db hle
  | write _ op k ih =>
    exact ih (op.eval db).1 memo i (op.eval db).2 hle
  | bothK l r k ihl ihr ihk =>
    simp only [runMemo, run]
    obtain ⟨hl1, hl2, hl3⟩ := ihl memo i db hle
    cases hml : l.runMemo m memo i db with
    | mk res₁ memo₁ =>
      rw [hml] at hl1 hl2 hl3
      dsimp only at hl1 hl2 hl3
      rw [← hl1]
      cases res₁ with
      | error e =>
        exact ⟨rfl, hl2, fun _ _ _ h => by cases h⟩
      | ok p₁ =>
        rcases p₁ with ⟨a₁, db₁, i₁⟩
        dsimp only
        have hle₁ := hl3 a₁ db₁ i₁ rfl
        obtain ⟨hr1, hr2, hr3⟩ := ihr memo₁ i₁ db₁ hle₁
        cases hmr : r.runMemo m memo₁ i₁ db₁ with
        | mk res₂ memo₂ =>
          rw [hmr] at hr1 hr2 hr3
          dsimp only at hr1 hr2 hr3
          rw [hl2] at hr1
          rw [← hr1]
          cases res₂ with
          | error e =>
            exact ⟨rfl, hr2.trans hl2, fun _ _ _ h => by cases h⟩
          | ok p₂ =>
            rcases p₂ with ⟨b₁, db₂, i₂⟩
            dsimp only
            have hle₂ := hr3 b₁ db₂ i₂ rfl
            obtain ⟨hk1, hk2, hk3⟩ := ihk (a₁, b₁) memo₂ i₂ db₂ hle₂
            rw [hr2, hl2] at hk1
            exact ⟨hk1, (hk2.trans hr2).trans hl2, hk3⟩

/-! ### Weakest precondition (`wp`) & total/commit-existence (`wpTotal`, `commits`) -/

/-- Partial weakest precondition: every committed run of `t` at `m` from `db` (for every fresh-id
stream) satisfies `post a db'`. -/
def wp {eff : Effect} {Db α : Type} :
    DbM eff Db α → (α → Db → Prop) → Moment → Db → Prop
  | .pure a, post, _, db => post a db
  | .abort _, _, _, _ => True
  | .moment k, post, m, db => (k m).wp post m db
  | .freshIdK _ k, post, m, db => ∀ id : Int64, (k id).wp post m db
  | .read op k, post, m, db => (k (op.eval db)).wp post m db
  | .write _ op k, post, m, db =>
    let (r, db') := op.eval db
    (k r).wp post m db'
  | .bothK l r k, post, m, db =>
    l.wp (fun a db₁ => r.wp (fun b db₂ => (k (a, b)).wp post m db₂) m db₁) m db

/-- Total weakest precondition: `t` commits (never aborts) for every fresh-id stream and its
committed answer and post-state satisfy `post a db'`. -/
def wpTotal {eff : Effect} {Db α : Type} :
    DbM eff Db α → (α → Db → Prop) → Moment → Db → Prop
  | .pure a, post, _, db => post a db
  | .abort _, _, _, _ => False
  | .moment k, post, m, db => (k m).wpTotal post m db
  | .freshIdK _ k, post, m, db => ∀ id : Int64, (k id).wpTotal post m db
  | .read op k, post, m, db => (k (op.eval db)).wpTotal post m db
  | .write _ op k, post, m, db =>
    let (r, db') := op.eval db
    (k r).wpTotal post m db'
  | .bothK l r k, post, m, db =>
    l.wpTotal (fun a db₁ => r.wpTotal (fun b db₂ => (k (a, b)).wpTotal post m db₂) m db₁) m db

/-- Commit-existence predicate: `t` commits without aborting from `db` at `m` for every id stream. -/
def commits {eff : Effect} {Db α : Type} (t : DbM eff Db α) (m : Moment) (db : Db) : Prop :=
  t.wpTotal (fun _ _ => True) m db

theorem wp_sound {eff : Effect} {Db α : Type} (t : DbM eff Db α) (post : α → Db → Prop)
    (m : Moment) (db : Db) (hwp : t.wp post m db) :
    ∀ ids i a db' i', t.run m ids i db = .ok (a, db', i') → post a db' := by
  induction t generalizing db with
  | pure a =>
    intro ids i a' db' i' hrun
    simp only [run, Except.ok.injEq, Prod.mk.injEq] at hrun
    rcases hrun with ⟨rfl, rfl, _⟩
    exact hwp
  | abort why =>
    intro ids i a' db' i' hrun; cases hrun
  | moment k ih =>
    intro ids i a' db' i' hrun
    exact ih m post db hwp ids i a' db' i' hrun
  | freshIdK _ k ih =>
    intro ids i a' db' i' hrun
    exact ih (ids i) post db (hwp (ids i)) ids (i + 1) a' db' i' hrun
  | read op k ih =>
    intro ids i a' db' i' hrun
    exact ih (op.eval db) post db hwp ids i a' db' i' hrun
  | write _ op k ih =>
    intro ids i a' db' i' hrun
    exact ih (op.eval db).1 post (op.eval db).2 hwp ids i a' db' i' hrun
  | bothK l r k ihl ihr ihk =>
    intro ids i a' db' i' hrun
    simp only [run] at hrun
    cases hl : l.run m ids i db with
    | error e => simp [hl] at hrun
    | ok res₁ =>
      rcases res₁ with ⟨a₁, db₁, i₁⟩
      simp only [hl] at hrun
      cases hr : r.run m ids i₁ db₁ with
      | error e => simp [hr] at hrun
      | ok res₂ =>
        rcases res₂ with ⟨b₁, db₂, i₂⟩
        simp only [hr] at hrun
        have h1 := ihl _ db hwp ids i a₁ db₁ i₁ hl
        have h2 := ihr _ db₁ h1 ids i₁ b₁ db₂ i₂ hr
        exact ihk (a₁, b₁) post db₂ h2 ids i₂ a' db' i' hrun

theorem wpTotal_sound {eff : Effect} {Db α : Type} (t : DbM eff Db α) (post : α → Db → Prop)
    (m : Moment) (db : Db) (hwp : t.wpTotal post m db) :
    ∀ ids i, ∃ a db' i', t.run m ids i db = .ok (a, db', i') ∧ post a db' := by
  induction t generalizing db with
  | pure a =>
    intro ids i
    exact ⟨a, db, i, rfl, hwp⟩
  | abort _ =>
    exact False.elim hwp
  | moment k ih =>
    intro ids i
    exact ih m post db hwp ids i
  | freshIdK _ k ih =>
    intro ids i
    exact ih (ids i) post db (hwp (ids i)) ids (i + 1)
  | read op k ih =>
    intro ids i
    exact ih (op.eval db) post db hwp ids i
  | write _ op k ih =>
    intro ids i
    exact ih (op.eval db).1 post (op.eval db).2 hwp ids i
  | bothK l r k ihl ihr ihk =>
    intro ids i
    obtain ⟨a₁, db₁, i₁, hl, hp₁⟩ := ihl _ db hwp ids i
    obtain ⟨b₁, db₂, i₂, hr, hp₂⟩ := ihr _ db₁ hp₁ ids i₁
    obtain ⟨a', db', i', hk, hp'⟩ := ihk (a₁, b₁) post db₂ hp₂ ids i₂
    exact ⟨a', db', i', by simp [run, hl, hr, hk], hp'⟩

theorem commits_sound {eff : Effect} {Db α : Type} (t : DbM eff Db α) (m : Moment) (db : Db)
    (hc : t.commits m db) :
    ∀ ids i, ∃ a db' i', t.run m ids i db = .ok (a, db', i') := by
  intro ids i
  obtain ⟨a, db', i', hrun, _⟩ := wpTotal_sound t _ m db hc ids i
  exact ⟨a, db', i', hrun⟩

theorem wp_mono {eff : Effect} {Db α : Type} {t : DbM eff Db α} {P Q : α → Db → Prop}
    {m : Moment} {db : Db} (h : t.wp P m db) (himpl : ∀ a db', P a db' → Q a db') :
    t.wp Q m db := by
  induction t generalizing db with
  | pure a => exact himpl a db h
  | abort _ => trivial
  | moment k ih => exact ih m h himpl
  | freshIdK _ k ih => intro id; exact ih id (h id) himpl
  | read op k ih => exact ih (op.eval db) h himpl
  | write _ op k ih => exact ih (op.eval db).1 h himpl
  | bothK l r k ihl ihr ihk =>
    exact ihl h fun a db₁ h₁ =>
      ihr h₁ fun b db₂ h₂ =>
        ihk (a, b) h₂ himpl

theorem wpTotal_implies_wp {eff : Effect} {Db α : Type} {t : DbM eff Db α} {post : α → Db → Prop}
    {m : Moment} {db : Db} (h : t.wpTotal post m db) : t.wp post m db := by
  induction t generalizing db with
  | pure _ => exact h
  | abort _ => exact False.elim h
  | moment k ih => exact ih m h
  | freshIdK _ k ih => intro id; exact ih id (h id)
  | read op k ih => exact ih (op.eval db) h
  | write _ op k ih => exact ih (op.eval db).1 h
  | bothK l r k ihl ihr ihk =>
    simp only [wpTotal, wp] at h ⊢
    exact wp_mono (ihl h) fun a db₁ h₁ =>
      wp_mono (ihr h₁) fun b db₂ h₂ => ihk (a, b) h₂

/-- Every read-only `QueryM` leaves `db` completely unchanged. -/
theorem query_run_db_eq {Db α : Type} (q : QueryM Db α) (m : Moment) (ids : Nat → Int64)
    (i : Nat) (db : Db) {a : α} {db' : Db} {i' : Nat}
    (h : q.run m ids i db = .ok (a, db', i')) : db' = db := by
  induction q generalizing i db db' i' with
  | pure x =>
    simp only [run, Except.ok.injEq, Prod.mk.injEq] at h
    exact h.2.1.symm
  | abort _ => cases h
  | moment k ih => exact ih m i db h
  | freshIdK hw _ => cases hw
  | read op k ih => exact ih (op.eval db) i db h
  | write hw _ _ => cases hw
  | bothK l r k ihl ihr ihk =>
    simp only [run] at h
    cases hl : l.run m ids i db with
    | error _ => simp [hl] at h
    | ok r₁ =>
      rcases r₁ with ⟨a₁, db₁, i₁⟩
      simp only [hl] at h
      cases hr : r.run m ids i₁ db₁ with
      | error _ => simp [hr] at h
      | ok r₂ =>
        rcases r₂ with ⟨b₁, db₂, i₂⟩
        simp only [hr] at h
        have hdb1 := ihl i db hl
        have hdb2 := ihr i₁ db₁ hr
        have hdb3 := ihk (a₁, b₁) i₂ db₂ h
        rw [hdb3, hdb2, hdb1]

theorem wpTotal_mono {eff : Effect} {Db α : Type} {t : DbM eff Db α} {P Q : α → Db → Prop}
    {m : Moment} {db : Db} (h : t.wpTotal P m db) (himpl : ∀ a db', P a db' → Q a db') :
    t.wpTotal Q m db := by
  induction t generalizing db with
  | pure a => exact himpl a db h
  | abort _ => exact False.elim h
  | moment k ih => exact ih m h himpl
  | freshIdK _ k ih => intro id; exact ih id (h id) himpl
  | read op k ih => exact ih (op.eval db) h himpl
  | write _ op k ih => exact ih (op.eval db).1 h himpl
  | bothK l r k ihl ihr ihk =>
    exact ihl h fun a db₁ h₁ =>
      ihr h₁ fun b db₂ h₂ =>
        ihk (a, b) h₂ himpl

/-- Every `QueryM` preserves every invariant `P : Db → Prop` trivially. -/
theorem query_wp_const {Db α : Type} (q : QueryM Db α) (P : Db → Prop) (m : Moment) (db : Db)
    (hp : P db) : q.wp (fun _ db' => P db') m db := by
  induction q generalizing db with
  | pure _ => exact hp
  | abort _ => trivial
  | moment k ih => exact ih m db hp
  | freshIdK hw _ => cases hw
  | read op k ih => exact ih (op.eval db) db hp
  | write hw _ _ => cases hw
  | bothK l r k ihl ihr ihk =>
    simp only [wp]
    exact wp_mono (ihl db hp) fun a db₁ h₁ =>
      wp_mono (ihr db₁ h₁) fun b db₂ h₂ =>
        ihk (a, b) db₂ h₂

/-! ### `wp` and `wpTotal` rewrite lemmas -/

@[simp] theorem wp_pure {eff : Effect} {Db α : Type} (a : α) (post : α → Db → Prop) (m : Moment)
    (db : Db) : (DbM.pure (eff := eff) a).wp post m db ↔ post a db := .rfl

@[simp] theorem wp_abort {eff : Effect} {Db α : Type} (why : String) (post : α → Db → Prop)
    (m : Moment) (db : Db) : (DbM.abort (eff := eff) (α := α) why).wp post m db ↔ True := .rfl

@[simp] theorem wp_moment {eff : Effect} {Db α : Type} (k : Moment → DbM eff Db α)
    (post : α → Db → Prop) (m : Moment) (db : Db) :
    (DbM.moment k).wp post m db ↔ (k m).wp post m db := .rfl

@[simp] theorem wp_freshIdK {eff : Effect} {Db α : Type} (hw : eff = .write)
    (k : Int64 → DbM eff Db α) (post : α → Db → Prop) (m : Moment) (db : Db) :
    (DbM.freshIdK hw k).wp post m db ↔ ∀ id : Int64, (k id).wp post m db := .rfl

@[simp] theorem wp_read {eff : Effect} {Db α β : Type} (op : ReadOp Db β)
    (k : β → DbM eff Db α) (post : α → Db → Prop) (m : Moment) (db : Db) :
    (DbM.read op k).wp post m db ↔ (k (op.eval db)).wp post m db := .rfl

@[simp] theorem wp_write {eff : Effect} {Db α β : Type} (hw : eff = .write) (op : WriteOp Db β)
    (k : β → DbM eff Db α) (post : α → Db → Prop) (m : Moment) (db : Db) :
    (DbM.write hw op k).wp post m db ↔ (k (op.eval db).1).wp post m (op.eval db).2 := .rfl

@[simp] theorem wp_bothK {eff : Effect} {Db α β γ : Type} (l : DbM eff Db β) (r : DbM eff Db γ)
    (k : β × γ → DbM eff Db α) (post : α → Db → Prop) (m : Moment) (db : Db) :
    (DbM.bothK l r k).wp post m db ↔
      l.wp (fun a db₁ => r.wp (fun b db₂ => (k (a, b)).wp post m db₂) m db₁) m db := .rfl

theorem wp_bind {eff : Effect} {Db α β : Type} (t : DbM eff Db α) (f : α → DbM eff Db β)
    (post : β → Db → Prop) (m : Moment) (db : Db) :
    (t.bind f).wp post m db ↔ t.wp (fun a db' => (f a).wp post m db') m db := by
  induction t generalizing db with
  | pure a => rfl
  | abort _ => rfl
  | moment k ih => exact ih m f db
  | freshIdK _ k ih =>
    simp only [bind, wp]
    exact forall_congr' fun id => ih id f db
  | read op k ih => exact ih (op.eval db) f db
  | write _ op k ih => exact ih (op.eval db).1 f (op.eval db).2
  | bothK l r k ihl ihr ihk =>
    simp only [bind, wp]
    constructor
    · intro h
      exact wp_mono h fun a db₁ h₁ =>
        wp_mono h₁ fun b db₂ h₂ => (ihk (a, b) f db₂).mp h₂
    · intro h
      exact wp_mono h fun a db₁ h₁ =>
        wp_mono h₁ fun b db₂ h₂ => (ihk (a, b) f db₂).mpr h₂

theorem wp_map {eff : Effect} {Db α β : Type} (f : α → β) (t : DbM eff Db α)
    (post : β → Db → Prop) (m : Moment) (db : Db) :
    (f <$> t).wp post m db ↔ t.wp (fun a db' => post (f a) db') m db :=
  wp_bind t (fun a => DbM.pure (f a)) post m db

theorem wp_seq {eff : Effect} {Db α β : Type} (t : DbM eff Db α) (u : Unit → DbM eff Db β)
    (post : β → Db → Prop) (m : Moment) (db : Db) :
    (SeqRight.seqRight t u).wp post m db ↔ t.wp (fun _ db' => (u ()).wp post m db') m db :=
  wp_bind t (fun _ => u ()) post m db

theorem wp_seqLeft {eff : Effect} {Db α β : Type} (t : DbM eff Db α) (u : Unit → DbM eff Db β)
    (post : α → Db → Prop) (m : Moment) (db : Db) :
    (SeqLeft.seqLeft t u).wp post m db ↔
      t.wp (fun a db' => (u ()).wp (fun _ db'' => post a db'') m db') m db := by
  change (t.bind fun a => (u ()).bind fun _ => DbM.pure a).wp post m db ↔ _
  simp only [wp_bind, wp_pure]

theorem wp_ite {eff : Effect} {Db α : Type} (c : Prop) [Decidable c]
    (t e : DbM eff Db α) (post : α → Db → Prop) (m : Moment) (db : Db) :
    (if c then t else e).wp post m db ↔ (c → t.wp post m db) ∧ (¬ c → e.wp post m db) := by
  by_cases hc : c <;> simp [hc]

theorem wp_liftQuery {Db α : Type} (q : QueryM Db α) (post : α → Db → Prop)
    (m : Moment) (db : Db) :
    (liftQuery q).wp post m db ↔ q.wp post m db := by
  induction q generalizing db with
  | pure a => rfl
  | abort _ => rfl
  | moment k ih => exact ih m post db
  | freshIdK hw _ => cases hw
  | read op k ih => exact ih (op.eval db) post db
  | write hw _ _ => cases hw
  | bothK l r k ihl ihr ihk =>
    simp only [liftQuery, wp]
    constructor
    · intro h
      exact (ihl _ db).mp (wp_mono h fun a db₁ h₁ =>
        (ihr _ db₁).mp (wp_mono h₁ fun b db₂ h₂ => (ihk (a, b) post db₂).mp h₂))
    · intro h
      exact (ihl _ db).mpr (wp_mono h fun a db₁ h₁ =>
        (ihr _ db₁).mpr (wp_mono h₁ fun b db₂ h₂ => (ihk (a, b) post db₂).mpr h₂))

theorem wp_getMoment {eff : Effect} {Db : Type} (post : Moment → Db → Prop)
    (m : Moment) (db : Db) :
    (getMoment (eff := eff) (Db := Db)).wp post m db ↔ post m db := .rfl

theorem wp_now {eff : Effect} {Db : Type} (post : Int64 → Db → Prop)
    (m : Moment) (db : Db) :
    (now (eff := eff) (Db := Db)).wp post m db ↔ post (Int64.ofNat (m.now_ms / 1000)) db := .rfl

theorem wp_nowMs {eff : Effect} {Db : Type} (post : Nat → Db → Prop)
    (m : Moment) (db : Db) :
    (nowMs (eff := eff) (Db := Db)).wp post m db ↔ post m.now_ms db := .rfl

theorem wp_freshId {Db : Type} (post : Int64 → Db → Prop) (m : Moment) (db : Db) :
    (freshId (Db := Db)).wp post m db ↔ ∀ id : Int64, post id db := .rfl

theorem wp_both {eff : Effect} {Db α β : Type} (l : DbM eff Db α) (r : DbM eff Db β)
    (post : α × β → Db → Prop) (m : Moment) (db : Db) :
    (both l r).wp post m db ↔
      l.wp (fun a db₁ => r.wp (fun b db₂ => post (a, b) db₂) m db₁) m db := .rfl

@[simp] theorem wpTotal_pure {eff : Effect} {Db α : Type} (a : α) (post : α → Db → Prop)
    (m : Moment) (db : Db) : (DbM.pure (eff := eff) a).wpTotal post m db ↔ post a db := .rfl

@[simp] theorem wpTotal_abort {eff : Effect} {Db α : Type} (why : String) (post : α → Db → Prop)
    (m : Moment) (db : Db) : (DbM.abort (eff := eff) (α := α) why).wpTotal post m db ↔ False := .rfl

@[simp] theorem wpTotal_moment {eff : Effect} {Db α : Type} (k : Moment → DbM eff Db α)
    (post : α → Db → Prop) (m : Moment) (db : Db) :
    (DbM.moment k).wpTotal post m db ↔ (k m).wpTotal post m db := .rfl

@[simp] theorem wpTotal_freshIdK {eff : Effect} {Db α : Type} (hw : eff = .write)
    (k : Int64 → DbM eff Db α) (post : α → Db → Prop) (m : Moment) (db : Db) :
    (DbM.freshIdK hw k).wpTotal post m db ↔ ∀ id : Int64, (k id).wpTotal post m db := .rfl

@[simp] theorem wpTotal_read {eff : Effect} {Db α β : Type} (op : ReadOp Db β)
    (k : β → DbM eff Db α) (post : α → Db → Prop) (m : Moment) (db : Db) :
    (DbM.read op k).wpTotal post m db ↔ (k (op.eval db)).wpTotal post m db := .rfl

@[simp] theorem wpTotal_write {eff : Effect} {Db α β : Type} (hw : eff = .write)
    (op : WriteOp Db β) (k : β → DbM eff Db α) (post : α → Db → Prop) (m : Moment) (db : Db) :
    (DbM.write hw op k).wpTotal post m db ↔ (k (op.eval db).1).wpTotal post m (op.eval db).2 := .rfl

@[simp] theorem wpTotal_bothK {eff : Effect} {Db α β γ : Type} (l : DbM eff Db β)
    (r : DbM eff Db γ) (k : β × γ → DbM eff Db α) (post : α → Db → Prop) (m : Moment) (db : Db) :
    (DbM.bothK l r k).wpTotal post m db ↔
      l.wpTotal (fun a db₁ => r.wpTotal (fun b db₂ => (k (a, b)).wpTotal post m db₂) m db₁) m db := .rfl

theorem wpTotal_bind {eff : Effect} {Db α β : Type} (t : DbM eff Db α) (f : α → DbM eff Db β)
    (post : β → Db → Prop) (m : Moment) (db : Db) :
    (t.bind f).wpTotal post m db ↔ t.wpTotal (fun a db' => (f a).wpTotal post m db') m db := by
  induction t generalizing db with
  | pure a => rfl
  | abort _ => rfl
  | moment k ih => exact ih m f db
  | freshIdK _ k ih =>
    simp only [bind, wpTotal]
    exact forall_congr' fun id => ih id f db
  | read op k ih => exact ih (op.eval db) f db
  | write _ op k ih => exact ih (op.eval db).1 f (op.eval db).2
  | bothK l r k ihl ihr ihk =>
    simp only [bind, wpTotal]
    constructor
    · intro h
      exact wpTotal_mono h fun a db₁ h₁ =>
        wpTotal_mono h₁ fun b db₂ h₂ => (ihk (a, b) f db₂).mp h₂
    · intro h
      exact wpTotal_mono h fun a db₁ h₁ =>
        wpTotal_mono h₁ fun b db₂ h₂ => (ihk (a, b) f db₂).mpr h₂

theorem wpTotal_map {eff : Effect} {Db α β : Type} (f : α → β) (t : DbM eff Db α)
    (post : β → Db → Prop) (m : Moment) (db : Db) :
    (f <$> t).wpTotal post m db ↔ t.wpTotal (fun a db' => post (f a) db') m db :=
  wpTotal_bind t (fun a => DbM.pure (f a)) post m db

theorem wpTotal_seq {eff : Effect} {Db α β : Type} (t : DbM eff Db α) (u : Unit → DbM eff Db β)
    (post : β → Db → Prop) (m : Moment) (db : Db) :
    (SeqRight.seqRight t u).wpTotal post m db ↔ t.wpTotal (fun _ db' => (u ()).wpTotal post m db') m db :=
  wpTotal_bind t (fun _ => u ()) post m db

theorem wpTotal_seqLeft {eff : Effect} {Db α β : Type} (t : DbM eff Db α) (u : Unit → DbM eff Db β)
    (post : α → Db → Prop) (m : Moment) (db : Db) :
    (SeqLeft.seqLeft t u).wpTotal post m db ↔
      t.wpTotal (fun a db' => (u ()).wpTotal (fun _ db'' => post a db'') m db') m db := by
  change (t.bind fun a => (u ()).bind fun _ => DbM.pure a).wpTotal post m db ↔ _
  simp only [wpTotal_bind, wpTotal_pure]

theorem wpTotal_ite {eff : Effect} {Db α : Type} (c : Prop) [Decidable c]
    (t e : DbM eff Db α) (post : α → Db → Prop) (m : Moment) (db : Db) :
    (if c then t else e).wpTotal post m db ↔
      (c → t.wpTotal post m db) ∧ (¬ c → e.wpTotal post m db) := by
  by_cases hc : c <;> simp [hc]

theorem wpTotal_liftQuery {Db α : Type} (q : QueryM Db α) (post : α → Db → Prop)
    (m : Moment) (db : Db) :
    (liftQuery q).wpTotal post m db ↔ q.wpTotal post m db := by
  induction q generalizing db with
  | pure a => rfl
  | abort _ => rfl
  | moment k ih => exact ih m post db
  | freshIdK hw _ => cases hw
  | read op k ih => exact ih (op.eval db) post db
  | write hw _ _ => cases hw
  | bothK l r k ihl ihr ihk =>
    simp only [liftQuery, wpTotal]
    constructor
    · intro h
      exact (ihl _ db).mp (wpTotal_mono h fun a db₁ h₁ =>
        (ihr _ db₁).mp (wpTotal_mono h₁ fun b db₂ h₂ => (ihk (a, b) post db₂).mp h₂))
    · intro h
      exact (ihl _ db).mpr (wpTotal_mono h fun a db₁ h₁ =>
        (ihr _ db₁).mpr (wpTotal_mono h₁ fun b db₂ h₂ => (ihk (a, b) post db₂).mpr h₂))

theorem wpTotal_getMoment {eff : Effect} {Db : Type} (post : Moment → Db → Prop)
    (m : Moment) (db : Db) :
    (getMoment (eff := eff) (Db := Db)).wpTotal post m db ↔ post m db := .rfl

theorem wpTotal_now {eff : Effect} {Db : Type} (post : Int64 → Db → Prop)
    (m : Moment) (db : Db) :
    (now (eff := eff) (Db := Db)).wpTotal post m db ↔ post (Int64.ofNat (m.now_ms / 1000)) db := .rfl

theorem wpTotal_nowMs {eff : Effect} {Db : Type} (post : Nat → Db → Prop)
    (m : Moment) (db : Db) :
    (nowMs (eff := eff) (Db := Db)).wpTotal post m db ↔ post m.now_ms db := .rfl

theorem wpTotal_freshId {Db : Type} (post : Int64 → Db → Prop) (m : Moment) (db : Db) :
    (freshId (Db := Db)).wpTotal post m db ↔ ∀ id : Int64, post id db := .rfl

theorem wpTotal_both {eff : Effect} {Db α β : Type} (l : DbM eff Db α) (r : DbM eff Db β)
    (post : α × β → Db → Prop) (m : Moment) (db : Db) :
    (both l r).wpTotal post m db ↔
      l.wpTotal (fun a db₁ => r.wpTotal (fun b db₂ => post (a, b) db₂) m db₁) m db := .rfl

/-! ### Invariant preservation & indexed write GADT interface (`Cmd`, `TypedStore`, `TypedRunner`) -/

/-- A `DbM` preserves `I` when every committed run from an `I`-satisfying `db` ends in one. -/
def Preserves {eff : Effect} {Db α : Type} (t : DbM eff Db α) (I : Db → Prop) : Prop :=
  ∀ m db, I db → t.wp (fun _ db' => I db') m db

/-- Soundness of `Preserves` with respect to `DbM.run` over all fresh-id streams. -/
theorem Preserves.run_ok {eff : Effect} {Db α : Type} {t : DbM eff Db α} {I : Db → Prop}
    (hp : t.Preserves I) {m : Moment} {ids : Nat → Int64} {i : Nat} {db : Db}
    (hdb : I db) {a : α} {db' : Db} {i' : Nat} (hrun : t.run m ids i db = .ok (a, db', i')) :
    I db' :=
  wp_sound t (fun _ db' => I db') m db (hp m db hdb) ids i a db' i' hrun

/-- **Every read-only `QueryM` preserves every invariant `I` trivially.** -/
theorem QueryM.preserves_all {Db α : Type} (q : QueryM Db α) (I : Db → Prop) : q.Preserves I :=
  fun m db hdb => query_wp_const q I m db hdb

/-- Every write command in an indexed GADT `Cmd : Type → Type` preserves `I`. -/
def CmdPreserves {Db : Type} {Cmd : Type → Type}
    (runCmd : ∀ {R}, Cmd R → TxnM Db R) (I : Db → Prop) : Prop :=
  ∀ {R} (c : Cmd R), (runCmd c).Preserves I

/-- Every write command in `Cmd` commits without aborting from any `I`-satisfying `db`. -/
def CmdCommits {Db : Type} {Cmd : Type → Type}
    (runCmd : ∀ {R}, Cmd R → TxnM Db R) (I : Db → Prop) : Prop :=
  ∀ {R} (c : Cmd R) (m : Moment) (db : Db), I db → (runCmd c).commits m db

end DbM

/-- An indexed write-command interpreter over concrete database `Db` and GADT `Cmd : Type → Type`. -/
structure CmdHandler (Db : Type) (Cmd : Type → Type) where
  run : ∀ {R : Type}, Cmd R → TxnM Db R

/-- A live typed store over concrete database `Db` and indexed write GADT `Cmd : Type → Type`:
reads are free-standing `QueryM Db α`, writes execute typed `Cmd R` with exact return type `R`. -/
structure TypedStore (Db : Type) (Cmd : Type → Type) where
  lifetime : Lifetime := .process
  query : ∀ {α : Type}, QueryM Db α → Std.Async.Async (Result α)
  exec : ∀ {R : Type}, Cmd R → Std.Async.Async (Result R)

/-- Pure deterministic state of a typed store (for tests, loopback, and model checking). -/
structure TypedRunner (Db : Type) (Cmd : Type → Type) where
  handler : CmdHandler Db Cmd
  db : Db
  nextId : Int64 := 1

namespace TypedRunner

/-- Execute a read-only `QueryM` against `r.db` at `m`. -/
def runQuery {Db : Type} {Cmd : Type → Type} {α : Type} (r : TypedRunner Db Cmd) (m : Moment)
    (q : QueryM Db α) : Except String α :=
  q.runQuery m r.db

/-- Execute a write `Cmd R` against `r.db` at `m` using lazy `IdMemo` allocation, updating `r.db`
and `r.nextId` on commit and leaving `r.db` untouched on abort. -/
def exec {Db : Type} {Cmd : Type → Type} {R : Type} (r : TypedRunner Db Cmd) (m : Moment)
    (cmd : Cmd R) : Except String R × TypedRunner Db Cmd :=
  let (res, memo) := (r.handler.run cmd).runMemo m { next := r.nextId } 0 r.db
  match res with
  | .ok (a, db', _) => (.ok a, { r with db := db', nextId := memo.next })
  | .error e => (.error e, { r with nextId := memo.next })

end TypedRunner

/-! ## Concrete `TableRef` (Lens + `TableCodec`) & SQL-executable `DbM` operations -/

/-- Lens from a concrete application `Db` structure to one typed `TableMap K V` field, paired
with its physical `TableCodec K V` so every `DbM` operation carries a real `SqlOp` + decoder.
`lanes_data schema` generates one `TableRef` per table with definitional `rfl` laws. -/
structure TableRef (Db K V : Type) where
  codec : TableCodec K V
  getMap : Db → TableMap K V
  setMap : Db → TableMap K V → Db
  get_set : ∀ db m, getMap (setMap db m) = m
  set_get : ∀ db, setMap db (getMap db) = db
  set_set : ∀ db m₁ m₂, setMap (setMap db m₁) m₂ = setMap db m₂

attribute [simp] TableRef.get_set TableRef.set_get TableRef.set_set

namespace TableRef

variable {Db K V : Type}

abbrev table (t : TableRef Db K V) : Table := t.codec.of.table
abbrev name (t : TableRef Db K V) : String := t.codec.of.table.name

/-- Two table lenses address disjoint fields of `Db`. -/
def Disjoint {Db K₁ V₁ K₂ V₂ : Type}
    (t₁ : TableRef Db K₁ V₁) (t₂ : TableRef Db K₂ V₂) : Prop :=
  ∀ db m, t₁.getMap (t₂.setMap db m) = t₁.getMap db

theorem get_set_other {Db K₁ V₁ K₂ V₂ : Type}
    {t₁ : TableRef Db K₁ V₁} {t₂ : TableRef Db K₂ V₂}
    (hd : Disjoint t₁ t₂) (db : Db) (m : TableMap K₂ V₂) :
    t₁.getMap (t₂.setMap db m) = t₁.getMap db :=
  hd db m

/-! ### Wire row decoders & key-predicate helpers -/

def decodeRow {V : Type} (of : TableOf V) (r : Row) : Except String V :=
  match of.ofRow r with
  | some v => .ok v
  | none => .error s!"row of {of.table.name} did not decode"

def decodeRows {V : Type} (of : TableOf V) : List Row → Except String (List V)
  | [] => .ok []
  | r :: rs => do
    let v ← decodeRow of r
    let vs ← decodeRows of rs
    pure (v :: vs)

def decodeOptRow {V : Type} (of : TableOf V) : SqlResult → Except String (Option V)
  | .row none => .ok none
  | .row (some r) => (decodeRow of r).map some
  | _ => .error s!"expected optional row from {of.table.name}"

def decodeRowList {V : Type} (of : TableOf V) : SqlResult → Except String (List V)
  | .rows rs => decodeRows of rs
  | _ => .error s!"expected row list from {of.table.name}"

def decodeBool (tbl : String) : SqlResult → Except String Bool
  | .bool b => .ok b
  | _ => .error s!"expected bool from {tbl}"

def decodeCount (tbl : String) : SqlResult → Except String Nat
  | .count n => .ok n
  | _ => .error s!"expected count from {tbl}"

/-- Encode a list of primary keys into a `SqlWhere` (`pk = ANY($1)` for single-column PKs, or an
OR-disjunction of exact key conjunctions for composite PKs). -/
def keyInWhere {K V : Type} (c : TableCodec K V) (ks : List K) : SqlWhere :=
  if c.of.table.key == 1 then
    let vs := ks.filterMap fun k => match c.key.encode k with | [v] => some v | _ => none
    .atom 0 (.anyOf vs)
  else
    let keyMatch (k : K) : SqlWhere :=
      SqlWhere.ofConds ((c.key.encode k).zipIdx.map fun (v, i) => (i, SqlCond.eq v))
    match ks with
    | [] => .not .true_
    | k :: rest => rest.foldl (fun acc k' => .or acc (keyMatch k')) (keyMatch k)

/-! ### Read operations (`ReadOp`) -/

def getOp [BEq K] (t : TableRef Db K V) (k : K) : ReadOp Db (Option V) where
  sql := .get t.table (t.codec.key.encode k)
  decode := decodeOptRow t.codec.of
  eval db := (t.getMap db).get k

def get {eff : Effect} [BEq K] (t : TableRef Db K V) (k : K) : DbM eff Db (Option V) :=
  .read (t.getOp k) .pure

def containsOp [BEq K] (t : TableRef Db K V) (k : K) : ReadOp Db Bool where
  sql := .get t.table (t.codec.key.encode k)
  decode
    | .row r? => .ok r?.isSome
    | _ => .error s!"expected optional row from {t.name}"
  eval db := (t.getMap db).contains k

def contains {eff : Effect} [BEq K] (t : TableRef Db K V) (k : K) : DbM eff Db Bool :=
  .read (t.containsOp k) .pure

def getManyOp [BEq K] (t : TableRef Db K V) (ks : List K) : ReadOp Db (List V) where
  sql := .scan { table := t.table, where_ := keyInWhere t.codec ks, limit := Scan.limit_max }
  decode res := do
    let vs ← decodeRowList t.codec.of res
    pure (ks.filterMap fun k => vs.find? fun v => t.codec.key.keyOf v == k)
  eval db := (t.getMap db).getMany ks

def getMany {eff : Effect} [BEq K] (t : TableRef Db K V) (ks : List K) : DbM eff Db (List V) :=
  .read (t.getManyOp ks) .pure

def countWhereOp (t : TableRef Db K V) (w : WhereClause t.codec.of) : ReadOp Db Nat where
  sql := .count { table := t.table, where_ := w.sql, limit := 0 }
  decode := decodeCount t.name
  eval db := (t.getMap db).countWhere w.eval

def countWhere {eff : Effect} (t : TableRef Db K V) (w : WhereClause t.codec.of) :
    DbM eff Db Nat :=
  .read (t.countWhereOp w) .pure

def existsWhereOp (t : TableRef Db K V) (w : WhereClause t.codec.of) : ReadOp Db Bool where
  sql := .exists_ { table := t.table, where_ := w.sql, limit := 1 }
  decode := decodeBool t.name
  eval db := (t.getMap db).existsWhere w.eval

def existsWhere {eff : Effect} (t : TableRef Db K V) (w : WhereClause t.codec.of) :
    DbM eff Db Bool :=
  .read (t.existsWhereOp w) .pure

def scanWhereOp (t : TableRef Db K V) (w : WhereClause t.codec.of)
    (order : OrderBy t.codec.of := .pk) (limit : Nat := Scan.limit_max) : ReadOp Db (List V) where
  sql := .scan { table := t.table, where_ := w.sql, orderBy := order.specs, limit }
  decode := decodeRowList t.codec.of
  eval db := (t.getMap db).scanInOrder w.eval order.before limit

def scanWhere {eff : Effect} (t : TableRef Db K V) (w : WhereClause t.codec.of)
    (order : OrderBy t.codec.of := .pk) (limit : Nat := Scan.limit_max) : DbM eff Db (List V) :=
  .read (t.scanWhereOp w order limit) .pure

def scanKeysetOp (t : TableRef Db K V) (w : WhereClause t.codec.of)
    (order : OrderBy t.codec.of) (after? : Option (KeysetCursor t.codec.of)) (limit : Nat) :
    ReadOp Db (List V) where
  sql := .scan
    { table := t.table, where_ := w.sql, keyset := after?.map (·.bound),
      orderBy := order.specs, limit }
  decode := decodeRowList t.codec.of
  eval db := (t.getMap db).scanKeyset w.eval order.before after? (fun c v => c.eval v) limit

def scanKeyset {eff : Effect} (t : TableRef Db K V) (w : WhereClause t.codec.of)
    (order : OrderBy t.codec.of) (after? : Option (KeysetCursor t.codec.of)) (limit : Nat) :
    DbM eff Db (List V) :=
  .read (t.scanKeysetOp w order after? limit) .pure

def forUpdateSkipLockedOp (t : TableRef Db K V) (w : WhereClause t.codec.of)
    (order : OrderBy t.codec.of := .pk) (limit : Nat := Scan.limit_max) : ReadOp Db (List V) where
  sql := .scan
    { table := t.table, where_ := w.sql, orderBy := order.specs, limit,
      forUpdate := true, skipLocked := true }
  decode := decodeRowList t.codec.of
  eval db := (t.getMap db).forUpdateSkipLocked w.eval order.before limit

def forUpdateSkipLocked (t : TableRef Db K V) (w : WhereClause t.codec.of)
    (order : OrderBy t.codec.of := .pk) (limit : Nat := Scan.limit_max) : TxnM Db (List V) :=
  .read (t.forUpdateSkipLockedOp w order limit) .pure

def sumWhereOp (t : TableRef Db K V) (w : WhereClause t.codec.of)
    (col : ColOf t.codec.of Int64) : ReadOp Db Int64 where
  sql := .aggregate { table := t.table, where_ := w.sql, limit := 0 } .sum col.index
  decode
    | .agg (.sum v) => .ok v
    | _ => .error s!"expected SUM aggregate from {t.name}"
  eval db := (t.getMap db).sumWhere w.eval col.get

def sumWhere {eff : Effect} (t : TableRef Db K V) (w : WhereClause t.codec.of)
    (col : ColOf t.codec.of Int64) : DbM eff Db Int64 :=
  .read (t.sumWhereOp w col) .pure

def minWhereOp (t : TableRef Db K V) (w : WhereClause t.codec.of)
    (col : ColOf t.codec.of Int64) : ReadOp Db (Option Int64) where
  sql := .aggregate { table := t.table, where_ := w.sql, limit := 0 } .min col.index
  decode
    | .agg (.opt v) => .ok v
    | _ => .error s!"expected MIN aggregate from {t.name}"
  eval db := (t.getMap db).minWhere w.eval col.get

def minWhere {eff : Effect} (t : TableRef Db K V) (w : WhereClause t.codec.of)
    (col : ColOf t.codec.of Int64) : DbM eff Db (Option Int64) :=
  .read (t.minWhereOp w col) .pure

def maxWhereOp (t : TableRef Db K V) (w : WhereClause t.codec.of)
    (col : ColOf t.codec.of Int64) : ReadOp Db (Option Int64) where
  sql := .aggregate { table := t.table, where_ := w.sql, limit := 0 } .max col.index
  decode
    | .agg (.opt v) => .ok v
    | _ => .error s!"expected MAX aggregate from {t.name}"
  eval db := (t.getMap db).maxWhere w.eval col.get

def maxWhere {eff : Effect} (t : TableRef Db K V) (w : WhereClause t.codec.of)
    (col : ColOf t.codec.of Int64) : DbM eff Db (Option Int64) :=
  .read (t.maxWhereOp w col) .pure

def avgWhereOp (t : TableRef Db K V) (w : WhereClause t.codec.of)
    (col : ColOf t.codec.of Int64) : ReadOp Db (Option (Int64 × Nat)) where
  sql := .aggregate { table := t.table, where_ := w.sql, limit := 0 } .avg col.index
  decode
    | .agg (.avg v) => .ok v
    | _ => .error s!"expected AVG aggregate from {t.name}"
  eval db := (t.getMap db).avgWhere w.eval col.get

def avgWhere {eff : Effect} (t : TableRef Db K V) (w : WhereClause t.codec.of)
    (col : ColOf t.codec.of Int64) : DbM eff Db (Option (Int64 × Nat)) :=
  .read (t.avgWhereOp w col) .pure

/-! ### Write operations (`WriteOp`) -/

def insertOp [BEq K] [LawfulBEq K] (t : TableRef Db K V) (v : V) : WriteOp Db Bool where
  sql := .insert t.table (t.codec.of.toRow v)
  decode := decodeBool t.name
  eval db :=
    let (ok, m') := (t.getMap db).insert (t.codec.key.keyOf v) v
    (ok, t.setMap db m')

def insert [BEq K] [LawfulBEq K] (t : TableRef Db K V) (v : V) : TxnM Db Bool :=
  .write rfl (t.insertOp v) .pure

def upsertOp [BEq K] [LawfulBEq K] (t : TableRef Db K V) (v : V) : WriteOp Db Unit where
  sql := .upsert t.table (t.codec.of.toRow v)
  decode
    | .bool true => .ok ()
    | .bool false => .error s!"upsert on {t.name} violated a unique constraint"
    | _ => .error s!"expected bool from upsert on {t.name}"
  eval db := ((), t.setMap db ((t.getMap db).upsert (t.codec.key.keyOf v) v))

def upsert [BEq K] [LawfulBEq K] (t : TableRef Db K V) (v : V) : TxnM Db Unit :=
  .write rfl (t.upsertOp v) .pure

def replaceOp [BEq K] [LawfulBEq K] (t : TableRef Db K V) (v : V) : WriteOp Db Bool where
  sql := .update t.table (t.codec.of.toRow v) false
  decode := decodeBool t.name
  eval db :=
    let (ok, m') := (t.getMap db).update (t.codec.key.keyOf v) (fun _ => v)
    (ok, t.setMap db m')

/-- Whole-row `UPDATE t SET … WHERE pk = $1`. -/
def replace [BEq K] [LawfulBEq K] (t : TableRef Db K V) (v : V) : TxnM Db Bool :=
  .write rfl (t.replaceOp v) .pure

def replaceReturningOp [BEq K] [LawfulBEq K] (t : TableRef Db K V) (v : V) :
    WriteOp Db (Option V) where
  sql := .update t.table (t.codec.of.toRow v) true
  decode := decodeOptRow t.codec.of
  eval db :=
    let (r, m') := (t.getMap db).updateReturning (t.codec.key.keyOf v) (fun _ => v)
    (r, t.setMap db m')

/-- Whole-row `UPDATE t SET … WHERE pk = $1 RETURNING *`. -/
def replaceReturning [BEq K] [LawfulBEq K] (t : TableRef Db K V) (v : V) : TxnM Db (Option V) :=
  .write rfl (t.replaceReturningOp v) .pure

def patchOp [BEq K] [LawfulBEq K] (t : TableRef Db K V) (k : K)
    (sets : SetClause t.codec.of) : WriteOp Db Bool where
  sql := .patch t.table (t.codec.key.encode k) sets.sql false
  decode := decodeBool t.name
  eval db :=
    let (ok, m') := (t.getMap db).update k sets.apply
    (ok, t.setMap db m')

/-- Partial-column `UPDATE t SET <sets> WHERE pk = $1`. -/
def patch [BEq K] [LawfulBEq K] (t : TableRef Db K V) (k : K) (sets : SetClause t.codec.of) :
    TxnM Db Bool :=
  .write rfl (t.patchOp k sets) .pure

def patchReturningOp [BEq K] [LawfulBEq K] (t : TableRef Db K V) (k : K)
    (sets : SetClause t.codec.of) : WriteOp Db (Option V) where
  sql := .patch t.table (t.codec.key.encode k) sets.sql true
  decode := decodeOptRow t.codec.of
  eval db :=
    let (r, m') := (t.getMap db).updateReturning k sets.apply
    (r, t.setMap db m')

/-- Partial-column `UPDATE t SET <sets> WHERE pk = $1 RETURNING *`. -/
def patchReturning [BEq K] [LawfulBEq K] (t : TableRef Db K V) (k : K)
    (sets : SetClause t.codec.of) : TxnM Db (Option V) :=
  .write rfl (t.patchReturningOp k sets) .pure

/-- Derived SQL-executable read-modify-write for an arbitrary Lean function `f : V → V`: executes
as `SELECT … WHERE pk = $1` followed by whole-row `UPDATE … WHERE pk = $1` (zero opaque closures
in SQL). -/
def modify [BEq K] [LawfulBEq K] (t : TableRef Db K V) (k : K) (f : V → V) : TxnM Db Bool := do
  match ← t.get k with
  | none => pure false
  | some v => t.replace (f v)

/-- Derived SQL-executable read-modify-write returning the updated row (`get` + `replaceReturning`). -/
def modifyReturning [BEq K] [LawfulBEq K] (t : TableRef Db K V) (k : K) (f : V → V) :
    TxnM Db (Option V) := do
  match ← t.get k with
  | none => pure none
  | some v => t.replaceReturning (f v)

def updateWhereOp (t : TableRef Db K V) (w : WhereClause t.codec.of)
    (sets : SetClause t.codec.of) : WriteOp Db (List V) where
  sql := .updateWhere t.table [] sets.sql true w.sql
  decode := decodeRowList t.codec.of
  eval db :=
    let (rs, m') := (t.getMap db).updateWhere w.eval sets.apply
    (rs, t.setMap db m')

/-- Bulk `UPDATE t SET <sets> WHERE <w> RETURNING *`. -/
def updateWhere (t : TableRef Db K V) (w : WhereClause t.codec.of)
    (sets : SetClause t.codec.of) : TxnM Db (List V) :=
  .write rfl (t.updateWhereOp w sets) .pure

def updateWhereCountOp (t : TableRef Db K V) (w : WhereClause t.codec.of)
    (sets : SetClause t.codec.of) : WriteOp Db Nat where
  sql := .updateWhere t.table [] sets.sql false w.sql
  decode := decodeCount t.name
  eval db :=
    let (rs, m') := (t.getMap db).updateWhere w.eval sets.apply
    (rs.length, t.setMap db m')

/-- Bulk `UPDATE t SET <sets> WHERE <w>` returning the number of updated rows. -/
def updateWhereCount (t : TableRef Db K V) (w : WhereClause t.codec.of)
    (sets : SetClause t.codec.of) : TxnM Db Nat :=
  .write rfl (t.updateWhereCountOp w sets) .pure

def deleteOp [BEq K] (t : TableRef Db K V) (k : K) : WriteOp Db Bool where
  sql := .delete t.table (t.codec.key.encode k) false
  decode := decodeBool t.name
  eval db :=
    let (old, m') := (t.getMap db).deleteReturning k
    (old.isSome, t.setMap db m')

def delete [BEq K] (t : TableRef Db K V) (k : K) : TxnM Db Bool :=
  .write rfl (t.deleteOp k) .pure

def deleteReturningOp [BEq K] (t : TableRef Db K V) (k : K) : WriteOp Db (Option V) where
  sql := .delete t.table (t.codec.key.encode k) true
  decode := decodeOptRow t.codec.of
  eval db :=
    let (old, m') := (t.getMap db).deleteReturning k
    (old, t.setMap db m')

def deleteReturning [BEq K] (t : TableRef Db K V) (k : K) : TxnM Db (Option V) :=
  .write rfl (t.deleteReturningOp k) .pure

def deleteWhereOp (t : TableRef Db K V) (w : WhereClause t.codec.of) : WriteOp Db (List V) where
  sql := .deleteWhere t.table [] true w.sql
  decode := decodeRowList t.codec.of
  eval db :=
    let (rs, m') := (t.getMap db).deleteWhere w.eval
    (rs, t.setMap db m')

/-- Bulk `DELETE FROM t WHERE <w> RETURNING *`. -/
def deleteWhere (t : TableRef Db K V) (w : WhereClause t.codec.of) : TxnM Db (List V) :=
  .write rfl (t.deleteWhereOp w) .pure

def deleteWhereCountOp (t : TableRef Db K V) (w : WhereClause t.codec.of) : WriteOp Db Nat where
  sql := .deleteWhere t.table [] false w.sql
  decode := decodeCount t.name
  eval db :=
    let (rs, m') := (t.getMap db).deleteWhere w.eval
    (rs.length, t.setMap db m')

/-- Bulk `DELETE FROM t WHERE <w>` returning the number of deleted rows. -/
def deleteWhereCount (t : TableRef Db K V) (w : WhereClause t.codec.of) : TxnM Db Nat :=
  .write rfl (t.deleteWhereCountOp w) .pure

/-! ### `wp` and `wpTotal` lemmas for `TableRef` operations -/

theorem wp_get {eff : Effect} [BEq K] (t : TableRef Db K V) (k : K)
    (post : Option V → Db → Prop) (m : Moment) (db : Db) :
    (t.get (eff := eff) k).wp post m db ↔ post ((t.getMap db).get k) db := .rfl

theorem wp_contains {eff : Effect} [BEq K] (t : TableRef Db K V) (k : K)
    (post : Bool → Db → Prop) (m : Moment) (db : Db) :
    (t.contains (eff := eff) k).wp post m db ↔ post ((t.getMap db).contains k) db := .rfl

theorem wp_getMany {eff : Effect} [BEq K] (t : TableRef Db K V) (ks : List K)
    (post : List V → Db → Prop) (m : Moment) (db : Db) :
    (t.getMany (eff := eff) ks).wp post m db ↔ post ((t.getMap db).getMany ks) db := .rfl

theorem wp_countWhere {eff : Effect} (t : TableRef Db K V) (w : WhereClause t.codec.of)
    (post : Nat → Db → Prop) (m : Moment) (db : Db) :
    (t.countWhere (eff := eff) w).wp post m db ↔ post ((t.getMap db).countWhere w.eval) db := .rfl

theorem wp_existsWhere {eff : Effect} (t : TableRef Db K V) (w : WhereClause t.codec.of)
    (post : Bool → Db → Prop) (m : Moment) (db : Db) :
    (t.existsWhere (eff := eff) w).wp post m db ↔ post ((t.getMap db).existsWhere w.eval) db := .rfl

theorem wp_scanWhere {eff : Effect} (t : TableRef Db K V) (w : WhereClause t.codec.of)
    (order : OrderBy t.codec.of) (limit : Nat)
    (post : List V → Db → Prop) (m : Moment) (db : Db) :
    (t.scanWhere (eff := eff) w order limit).wp post m db ↔
      post ((t.getMap db).scanInOrder w.eval order.before limit) db := .rfl

theorem wp_scanKeyset {eff : Effect} (t : TableRef Db K V) (w : WhereClause t.codec.of)
    (order : OrderBy t.codec.of) (after? : Option (KeysetCursor t.codec.of)) (limit : Nat)
    (post : List V → Db → Prop) (m : Moment) (db : Db) :
    (t.scanKeyset (eff := eff) w order after? limit).wp post m db ↔
      post ((t.getMap db).scanKeyset w.eval order.before after? (fun c v => c.eval v) limit) db := .rfl

theorem wp_forUpdateSkipLocked (t : TableRef Db K V) (w : WhereClause t.codec.of)
    (order : OrderBy t.codec.of) (limit : Nat)
    (post : List V → Db → Prop) (m : Moment) (db : Db) :
    (t.forUpdateSkipLocked w order limit).wp post m db ↔
      post ((t.getMap db).forUpdateSkipLocked w.eval order.before limit) db := .rfl

theorem wp_sumWhere {eff : Effect} (t : TableRef Db K V) (w : WhereClause t.codec.of)
    (col : ColOf t.codec.of Int64) (post : Int64 → Db → Prop) (m : Moment) (db : Db) :
    (t.sumWhere (eff := eff) w col).wp post m db ↔
      post ((t.getMap db).sumWhere w.eval col.get) db := .rfl

theorem wp_minWhere {eff : Effect} (t : TableRef Db K V) (w : WhereClause t.codec.of)
    (col : ColOf t.codec.of Int64) (post : Option Int64 → Db → Prop) (m : Moment) (db : Db) :
    (t.minWhere (eff := eff) w col).wp post m db ↔
      post ((t.getMap db).minWhere w.eval col.get) db := .rfl

theorem wp_maxWhere {eff : Effect} (t : TableRef Db K V) (w : WhereClause t.codec.of)
    (col : ColOf t.codec.of Int64) (post : Option Int64 → Db → Prop) (m : Moment) (db : Db) :
    (t.maxWhere (eff := eff) w col).wp post m db ↔
      post ((t.getMap db).maxWhere w.eval col.get) db := .rfl

theorem wp_avgWhere {eff : Effect} (t : TableRef Db K V) (w : WhereClause t.codec.of)
    (col : ColOf t.codec.of Int64) (post : Option (Int64 × Nat) → Db → Prop) (m : Moment) (db : Db) :
    (t.avgWhere (eff := eff) w col).wp post m db ↔
      post ((t.getMap db).avgWhere w.eval col.get) db := .rfl

theorem wp_insert [BEq K] [LawfulBEq K] (t : TableRef Db K V) (v : V)
    (post : Bool → Db → Prop) (m : Moment) (db : Db) :
    (t.insert v).wp post m db ↔
      post ((t.getMap db).insert (t.codec.key.keyOf v) v).1
        (t.setMap db ((t.getMap db).insert (t.codec.key.keyOf v) v).2) := .rfl

theorem wp_upsert [BEq K] [LawfulBEq K] (t : TableRef Db K V) (v : V)
    (post : Unit → Db → Prop) (m : Moment) (db : Db) :
    (t.upsert v).wp post m db ↔
      post () (t.setMap db ((t.getMap db).upsert (t.codec.key.keyOf v) v)) := .rfl

theorem wp_replace [BEq K] [LawfulBEq K] (t : TableRef Db K V) (v : V)
    (post : Bool → Db → Prop) (m : Moment) (db : Db) :
    (t.replace v).wp post m db ↔
      post ((t.getMap db).update (t.codec.key.keyOf v) (fun _ => v)).1
        (t.setMap db ((t.getMap db).update (t.codec.key.keyOf v) (fun _ => v)).2) := .rfl

theorem wp_replaceReturning [BEq K] [LawfulBEq K] (t : TableRef Db K V) (v : V)
    (post : Option V → Db → Prop) (m : Moment) (db : Db) :
    (t.replaceReturning v).wp post m db ↔
      post ((t.getMap db).updateReturning (t.codec.key.keyOf v) (fun _ => v)).1
        (t.setMap db ((t.getMap db).updateReturning (t.codec.key.keyOf v) (fun _ => v)).2) := .rfl

theorem wp_patch [BEq K] [LawfulBEq K] (t : TableRef Db K V) (k : K) (sets : SetClause t.codec.of)
    (post : Bool → Db → Prop) (m : Moment) (db : Db) :
    (t.patch k sets).wp post m db ↔
      post ((t.getMap db).update k sets.apply).1
        (t.setMap db ((t.getMap db).update k sets.apply).2) := .rfl

theorem wp_patchReturning [BEq K] [LawfulBEq K] (t : TableRef Db K V) (k : K)
    (sets : SetClause t.codec.of) (post : Option V → Db → Prop) (m : Moment) (db : Db) :
    (t.patchReturning k sets).wp post m db ↔
      post ((t.getMap db).updateReturning k sets.apply).1
        (t.setMap db ((t.getMap db).updateReturning k sets.apply).2) := .rfl

theorem wp_updateWhere (t : TableRef Db K V) (w : WhereClause t.codec.of)
    (sets : SetClause t.codec.of) (post : List V → Db → Prop) (m : Moment) (db : Db) :
    (t.updateWhere w sets).wp post m db ↔
      post ((t.getMap db).updateWhere w.eval sets.apply).1
        (t.setMap db ((t.getMap db).updateWhere w.eval sets.apply).2) := .rfl

theorem wp_updateWhereCount (t : TableRef Db K V) (w : WhereClause t.codec.of)
    (sets : SetClause t.codec.of) (post : Nat → Db → Prop) (m : Moment) (db : Db) :
    (t.updateWhereCount w sets).wp post m db ↔
      post ((t.getMap db).updateWhere w.eval sets.apply).1.length
        (t.setMap db ((t.getMap db).updateWhere w.eval sets.apply).2) := .rfl

theorem wp_delete [BEq K] (t : TableRef Db K V) (k : K)
    (post : Bool → Db → Prop) (m : Moment) (db : Db) :
    (t.delete k).wp post m db ↔
      post ((t.getMap db).deleteReturning k).1.isSome
        (t.setMap db ((t.getMap db).deleteReturning k).2) := .rfl

theorem wp_deleteReturning [BEq K] (t : TableRef Db K V) (k : K)
    (post : Option V → Db → Prop) (m : Moment) (db : Db) :
    (t.deleteReturning k).wp post m db ↔
      post ((t.getMap db).deleteReturning k).1
        (t.setMap db ((t.getMap db).deleteReturning k).2) := .rfl

theorem wp_deleteWhere (t : TableRef Db K V) (w : WhereClause t.codec.of)
    (post : List V → Db → Prop) (m : Moment) (db : Db) :
    (t.deleteWhere w).wp post m db ↔
      post ((t.getMap db).deleteWhere w.eval).1
        (t.setMap db ((t.getMap db).deleteWhere w.eval).2) := .rfl

theorem wp_deleteWhereCount (t : TableRef Db K V) (w : WhereClause t.codec.of)
    (post : Nat → Db → Prop) (m : Moment) (db : Db) :
    (t.deleteWhereCount w).wp post m db ↔
      post ((t.getMap db).deleteWhere w.eval).1.length
        (t.setMap db ((t.getMap db).deleteWhere w.eval).2) := .rfl

theorem wpTotal_get {eff : Effect} [BEq K] (t : TableRef Db K V) (k : K)
    (post : Option V → Db → Prop) (m : Moment) (db : Db) :
    (t.get (eff := eff) k).wpTotal post m db ↔ post ((t.getMap db).get k) db := .rfl

theorem wpTotal_contains {eff : Effect} [BEq K] (t : TableRef Db K V) (k : K)
    (post : Bool → Db → Prop) (m : Moment) (db : Db) :
    (t.contains (eff := eff) k).wpTotal post m db ↔ post ((t.getMap db).contains k) db := .rfl

theorem wpTotal_getMany {eff : Effect} [BEq K] (t : TableRef Db K V) (ks : List K)
    (post : List V → Db → Prop) (m : Moment) (db : Db) :
    (t.getMany (eff := eff) ks).wpTotal post m db ↔ post ((t.getMap db).getMany ks) db := .rfl

theorem wpTotal_countWhere {eff : Effect} (t : TableRef Db K V) (w : WhereClause t.codec.of)
    (post : Nat → Db → Prop) (m : Moment) (db : Db) :
    (t.countWhere (eff := eff) w).wpTotal post m db ↔ post ((t.getMap db).countWhere w.eval) db := .rfl

theorem wpTotal_existsWhere {eff : Effect} (t : TableRef Db K V) (w : WhereClause t.codec.of)
    (post : Bool → Db → Prop) (m : Moment) (db : Db) :
    (t.existsWhere (eff := eff) w).wpTotal post m db ↔ post ((t.getMap db).existsWhere w.eval) db := .rfl

theorem wpTotal_scanWhere {eff : Effect} (t : TableRef Db K V) (w : WhereClause t.codec.of)
    (order : OrderBy t.codec.of) (limit : Nat)
    (post : List V → Db → Prop) (m : Moment) (db : Db) :
    (t.scanWhere (eff := eff) w order limit).wpTotal post m db ↔
      post ((t.getMap db).scanInOrder w.eval order.before limit) db := .rfl

theorem wpTotal_scanKeyset {eff : Effect} (t : TableRef Db K V) (w : WhereClause t.codec.of)
    (order : OrderBy t.codec.of) (after? : Option (KeysetCursor t.codec.of)) (limit : Nat)
    (post : List V → Db → Prop) (m : Moment) (db : Db) :
    (t.scanKeyset (eff := eff) w order after? limit).wpTotal post m db ↔
      post ((t.getMap db).scanKeyset w.eval order.before after? (fun c v => c.eval v) limit) db := .rfl

theorem wpTotal_forUpdateSkipLocked (t : TableRef Db K V) (w : WhereClause t.codec.of)
    (order : OrderBy t.codec.of) (limit : Nat)
    (post : List V → Db → Prop) (m : Moment) (db : Db) :
    (t.forUpdateSkipLocked w order limit).wpTotal post m db ↔
      post ((t.getMap db).forUpdateSkipLocked w.eval order.before limit) db := .rfl

theorem wpTotal_sumWhere {eff : Effect} (t : TableRef Db K V) (w : WhereClause t.codec.of)
    (col : ColOf t.codec.of Int64) (post : Int64 → Db → Prop) (m : Moment) (db : Db) :
    (t.sumWhere (eff := eff) w col).wpTotal post m db ↔
      post ((t.getMap db).sumWhere w.eval col.get) db := .rfl

theorem wpTotal_minWhere {eff : Effect} (t : TableRef Db K V) (w : WhereClause t.codec.of)
    (col : ColOf t.codec.of Int64) (post : Option Int64 → Db → Prop) (m : Moment) (db : Db) :
    (t.minWhere (eff := eff) w col).wpTotal post m db ↔
      post ((t.getMap db).minWhere w.eval col.get) db := .rfl

theorem wpTotal_maxWhere {eff : Effect} (t : TableRef Db K V) (w : WhereClause t.codec.of)
    (col : ColOf t.codec.of Int64) (post : Option Int64 → Db → Prop) (m : Moment) (db : Db) :
    (t.maxWhere (eff := eff) w col).wpTotal post m db ↔
      post ((t.getMap db).maxWhere w.eval col.get) db := .rfl

theorem wpTotal_avgWhere {eff : Effect} (t : TableRef Db K V) (w : WhereClause t.codec.of)
    (col : ColOf t.codec.of Int64) (post : Option (Int64 × Nat) → Db → Prop) (m : Moment) (db : Db) :
    (t.avgWhere (eff := eff) w col).wpTotal post m db ↔
      post ((t.getMap db).avgWhere w.eval col.get) db := .rfl

theorem wpTotal_insert [BEq K] [LawfulBEq K] (t : TableRef Db K V) (v : V)
    (post : Bool → Db → Prop) (m : Moment) (db : Db) :
    (t.insert v).wpTotal post m db ↔
      post ((t.getMap db).insert (t.codec.key.keyOf v) v).1
        (t.setMap db ((t.getMap db).insert (t.codec.key.keyOf v) v).2) := .rfl

theorem wpTotal_upsert [BEq K] [LawfulBEq K] (t : TableRef Db K V) (v : V)
    (post : Unit → Db → Prop) (m : Moment) (db : Db) :
    (t.upsert v).wpTotal post m db ↔
      post () (t.setMap db ((t.getMap db).upsert (t.codec.key.keyOf v) v)) := .rfl

theorem wpTotal_replace [BEq K] [LawfulBEq K] (t : TableRef Db K V) (v : V)
    (post : Bool → Db → Prop) (m : Moment) (db : Db) :
    (t.replace v).wpTotal post m db ↔
      post ((t.getMap db).update (t.codec.key.keyOf v) (fun _ => v)).1
        (t.setMap db ((t.getMap db).update (t.codec.key.keyOf v) (fun _ => v)).2) := .rfl

theorem wpTotal_replaceReturning [BEq K] [LawfulBEq K] (t : TableRef Db K V) (v : V)
    (post : Option V → Db → Prop) (m : Moment) (db : Db) :
    (t.replaceReturning v).wpTotal post m db ↔
      post ((t.getMap db).updateReturning (t.codec.key.keyOf v) (fun _ => v)).1
        (t.setMap db ((t.getMap db).updateReturning (t.codec.key.keyOf v) (fun _ => v)).2) := .rfl

theorem wpTotal_patch [BEq K] [LawfulBEq K] (t : TableRef Db K V) (k : K)
    (sets : SetClause t.codec.of) (post : Bool → Db → Prop) (m : Moment) (db : Db) :
    (t.patch k sets).wpTotal post m db ↔
      post ((t.getMap db).update k sets.apply).1
        (t.setMap db ((t.getMap db).update k sets.apply).2) := .rfl

theorem wpTotal_patchReturning [BEq K] [LawfulBEq K] (t : TableRef Db K V) (k : K)
    (sets : SetClause t.codec.of) (post : Option V → Db → Prop) (m : Moment) (db : Db) :
    (t.patchReturning k sets).wpTotal post m db ↔
      post ((t.getMap db).updateReturning k sets.apply).1
        (t.setMap db ((t.getMap db).updateReturning k sets.apply).2) := .rfl

theorem wpTotal_updateWhere (t : TableRef Db K V) (w : WhereClause t.codec.of)
    (sets : SetClause t.codec.of) (post : List V → Db → Prop) (m : Moment) (db : Db) :
    (t.updateWhere w sets).wpTotal post m db ↔
      post ((t.getMap db).updateWhere w.eval sets.apply).1
        (t.setMap db ((t.getMap db).updateWhere w.eval sets.apply).2) := .rfl

theorem wpTotal_updateWhereCount (t : TableRef Db K V) (w : WhereClause t.codec.of)
    (sets : SetClause t.codec.of) (post : Nat → Db → Prop) (m : Moment) (db : Db) :
    (t.updateWhereCount w sets).wpTotal post m db ↔
      post ((t.getMap db).updateWhere w.eval sets.apply).1.length
        (t.setMap db ((t.getMap db).updateWhere w.eval sets.apply).2) := .rfl

theorem wpTotal_delete [BEq K] (t : TableRef Db K V) (k : K)
    (post : Bool → Db → Prop) (m : Moment) (db : Db) :
    (t.delete k).wpTotal post m db ↔
      post ((t.getMap db).deleteReturning k).1.isSome
        (t.setMap db ((t.getMap db).deleteReturning k).2) := .rfl

theorem wpTotal_deleteReturning [BEq K] (t : TableRef Db K V) (k : K)
    (post : Option V → Db → Prop) (m : Moment) (db : Db) :
    (t.deleteReturning k).wpTotal post m db ↔
      post ((t.getMap db).deleteReturning k).1
        (t.setMap db ((t.getMap db).deleteReturning k).2) := .rfl

theorem wpTotal_deleteWhere (t : TableRef Db K V) (w : WhereClause t.codec.of)
    (post : List V → Db → Prop) (m : Moment) (db : Db) :
    (t.deleteWhere w).wpTotal post m db ↔
      post ((t.getMap db).deleteWhere w.eval).1
        (t.setMap db ((t.getMap db).deleteWhere w.eval).2) := .rfl

theorem wpTotal_deleteWhereCount (t : TableRef Db K V) (w : WhereClause t.codec.of)
    (post : Nat → Db → Prop) (m : Moment) (db : Db) :
    (t.deleteWhereCount w).wpTotal post m db ↔
      post ((t.getMap db).deleteWhere w.eval).1.length
        (t.setMap db ((t.getMap db).deleteWhere w.eval).2) := .rfl

/-! ## SQL-lowering soundness (`SqlOp.exec` ↔ `TableMap`) -/

/-- `rows` faithfully represents `m` under `codec`: every `(k, v) ∈ m.entries` satisfies
`codec.key.keyOf v = k` and `rows` is a permutation of the encoded rows of `m.entries`. -/
structure Represents [BEq K] [LawfulBEq K] (c : TableCodec K V) (m : TableMap K V)
    (rows : List Row) : Prop where
  keyConsistent : ∀ kv ∈ m.entries, c.key.keyOf kv.2 = kv.1
  perm : rows.Perm (m.entries.map fun kv => c.of.toRow kv.2)

private theorem key_encode_inj {c : TableCodec K V} {k₁ k₂ : K}
    (h : c.key.encode k₁ = c.key.encode k₂) : k₁ = k₂ := by
  have h1 := c.key.decode_encode k₁
  rw [h, c.key.decode_encode] at h1
  exact Option.some.inj h1.symm

private theorem hasKey_toRow [BEq K] [LawfulBEq K] (c : TableCodec K V) (k : K) (v : V) :
    c.of.table.hasKey (c.key.encode k) (c.of.toRow v) = (c.key.keyOf v == k) := by
  simp only [Table.hasKey, ← c.key.encode_keyOf]
  by_cases h : c.key.keyOf v = k
  · subst h; simp
  · have hne : c.key.encode (c.key.keyOf v) ≠ c.key.encode k := fun he => h (key_encode_inj he)
    simp [beq_eq_false_iff_ne.mpr h, beq_eq_false_iff_ne.mpr hne]

private theorem filter_const_true {α : Type} (l : List α) : l.filter (fun _ => true) = l := by
  induction l with
  | nil => rfl
  | cons a rest ih => simp [ih]

private theorem perm_of_perm_toRow (of : TableOf V) {l₁ l₂ : List V}
    (h : (l₁.map of.toRow).Perm (l₂.map of.toRow)) : l₁.Perm l₂ := by
  have h1 := (h.map of.ofRow).filterMap id
  have hfm : ∀ l : List V, ((l.map of.toRow).map of.ofRow).filterMap id = l := fun l => by
    induction l with
    | nil => rfl
    | cons a rest ih => simp only [List.map_cons, List.filterMap_cons, of.ofRow_toRow, id, ih]
  rwa [hfm l₁, hfm l₂] at h1

private theorem rows_setRows_of_holds (raw : Lanes.Db.Db) (n : String) (rs : List Row)
    (h : raw.holds n = true) : (raw.setRows n rs).rows n = rs := by
  unfold Lanes.Db.Db.rows Lanes.Db.Db.setRows
  unfold Lanes.Db.Db.holds at h
  generalize raw.tables = ts at h ⊢
  induction ts with
  | nil => simp at h
  | cons p rest ih =>
    rcases p with ⟨m, r₀⟩
    simp only [List.any_cons] at h
    simp only [List.map_cons, List.lookup]
    by_cases heq : m == n
    · have hnm : (n == m) = true := by
        rw [beq_iff_eq] at heq ⊢; exact heq.symm
      simp [heq, hnm]
    · have hnm : (n == m) = false := by
        rw [Bool.not_eq_true, beq_eq_false_iff_ne] at heq
        rw [beq_eq_false_iff_ne]; exact Ne.symm heq
      have hmn : (m == n) = false := Bool.eq_false_iff.mpr heq
      simp only [hmn, Bool.false_eq_true, ↓reduceIte, hnm]
      simp only [hmn, Bool.false_or] at h
      exact ih h

private theorem perm_any {α : Type} {l₁ l₂ : List α} (h : l₁.Perm l₂) (p : α → Bool) :
    l₁.any p = l₂.any p := by
  cases h1 : l₁.any p with
  | true =>
    obtain ⟨x, hx, hpx⟩ := List.any_eq_true.mp h1
    exact (List.any_eq_true.mpr ⟨x, h.subset hx, hpx⟩).symm
  | false =>
    cases h2 : l₂.any p with
    | false => rfl
    | true =>
      obtain ⟨x, hx, hpx⟩ := List.any_eq_true.mp h2
      have h1' : l₁.any p = true := List.any_eq_true.mpr ⟨x, h.symm.subset hx, hpx⟩
      rw [h1] at h1'; cases h1'

private theorem perm_find_unique {α : Type} {l₁ l₂ : List α} (h : l₁.Perm l₂) (p : α → Bool)
    (huniq : ∀ a ∈ l₂, ∀ b ∈ l₂, p a = true → p b = true → a = b) :
    l₁.find? p = l₂.find? p := by
  cases h2 : l₂.find? p with
  | none =>
    cases h1 : l₁.find? p with
    | none => rfl
    | some x =>
      have hx1 : x ∈ l₁ := List.mem_of_find?_eq_some h1
      have hpx : p x = true := List.find?_some h1
      have hnone := List.find?_eq_none.mp h2 x (h.subset hx1)
      exact absurd hpx hnone
  | some y =>
    have hy2 : y ∈ l₂ := List.mem_of_find?_eq_some h2
    have hpy : p y = true := List.find?_some h2
    cases h1 : l₁.find? p with
    | none =>
      have hnone := List.find?_eq_none.mp h1 y (h.symm.subset hy2)
      exact absurd hpy hnone
    | some x =>
      have hx2 : x ∈ l₂ := h.subset (List.mem_of_find?_eq_some h1)
      have hpx : p x = true := List.find?_some h1
      exact congrArg some (huniq x hx2 y hy2 hpx hpy)

private theorem find_map_eq_map_find {α β : Type} (l : List α) (f : α → β) (p : β → Bool) :
    (l.map f).find? p = (l.find? (fun a => p (f a))).map f := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.map_cons, List.find?_cons]
    cases p (f a) <;> simp [ih]

private theorem find_congr_mem {α : Type} (l : List α) (p q : α → Bool)
    (heq : ∀ a ∈ l, p a = q a) : l.find? p = l.find? q := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.find?_cons, heq a List.mem_cons_self]
    cases q a
    · exact ih fun b hb => heq b (List.mem_cons_of_mem _ hb)
    · rfl

private theorem any_congr_mem {α : Type} (l : List α) (p q : α → Bool)
    (heq : ∀ a ∈ l, p a = q a) : l.any p = l.any q := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.any_cons, heq a List.mem_cons_self]
    rw [ih fun b hb => heq b (List.mem_cons_of_mem _ hb)]

private theorem filter_congr_mem {α : Type} (l : List α) (p q : α → Bool)
    (heq : ∀ a ∈ l, p a = q a) : l.filter p = l.filter q := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.filter_cons, heq a List.mem_cons_self]
    rw [ih fun b hb => heq b (List.mem_cons_of_mem _ hb)]

private theorem map_congr_mem {α β : Type} (l : List α) (f g : α → β)
    (heq : ∀ a ∈ l, f a = g a) : l.map f = l.map g := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.map_cons, heq a List.mem_cons_self, ih fun b hb => heq b (List.mem_cons_of_mem _ hb)]

private theorem Represents.find_key [BEq K] [LawfulBEq K] {c : TableCodec K V} {m : TableMap K V}
    {rows : List Row} (hr : Represents c m rows) (k : K) :
    rows.find? (c.of.table.hasKey (c.key.encode k)) = (m.get k).map c.of.toRow := by
  have huniq : ∀ r₁ ∈ m.entries.map (fun kv => c.of.toRow kv.2),
      ∀ r₂ ∈ m.entries.map (fun kv => c.of.toRow kv.2),
      c.of.table.hasKey (c.key.encode k) r₁ = true →
      c.of.table.hasKey (c.key.encode k) r₂ = true → r₁ = r₂ := by
    intro r₁ hr₁ r₂ hr₂ hk₁ hk₂
    rcases List.mem_map.mp hr₁ with ⟨⟨k₁, v₁⟩, hm₁, rfl⟩
    rcases List.mem_map.mp hr₂ with ⟨⟨k₂, v₂⟩, hm₂, rfl⟩
    rw [hasKey_toRow, hr.keyConsistent _ hm₁, beq_iff_eq] at hk₁
    rw [hasKey_toRow, hr.keyConsistent _ hm₂, beq_iff_eq] at hk₂
    dsimp only at hk₁ hk₂
    rw [hk₁] at hm₁
    rw [hk₂] at hm₂
    have h1 := (TableMap.get_some_iff_mem m k v₁).mpr hm₁
    have h2 := (TableMap.get_some_iff_mem m k v₂).mpr hm₂
    rw [h1] at h2
    exact congrArg c.of.toRow (Option.some.inj h2)
  rw [perm_find_unique hr.perm _ huniq, find_map_eq_map_find]
  unfold TableMap.get
  rw [Option.map_map]
  congr 1
  exact find_congr_mem m.entries _ _ fun kv hkv => by
    rw [hasKey_toRow, hr.keyConsistent kv hkv]

private theorem Represents.any_key [BEq K] [LawfulBEq K] {c : TableCodec K V} {m : TableMap K V}
    {rows : List Row} (hr : Represents c m rows) (k : K) :
    rows.any (c.of.table.hasKey (c.key.encode k)) = m.contains k := by
  rw [perm_any hr.perm, List.any_map]
  have h1 : m.entries.any ((c.of.table.hasKey (c.key.encode k)) ∘ fun kv => c.of.toRow kv.2) =
      m.entries.any (fun kv => kv.1 == k) :=
    any_congr_mem m.entries _ _ fun kv hkv => by
      simp only [Function.comp_apply, hasKey_toRow, hr.keyConsistent kv hkv]
  rw [h1]
  unfold TableMap.contains TableMap.get
  cases hf : m.entries.find? (fun kv => kv.1 == k) with
  | none =>
    cases ha : m.entries.any (fun kv => kv.1 == k) with
    | false => rfl
    | true =>
      obtain ⟨kv, hkv, heq⟩ := List.any_eq_true.mp ha
      exact absurd heq (List.find?_eq_none.mp hf kv hkv)
  | some kv =>
    have hkv := List.mem_of_find?_eq_some hf
    have heq := List.find?_some hf
    have hany : (m.entries.any fun kv => kv.1 == k) = true :=
      List.any_eq_true.mpr ⟨kv, hkv, heq⟩
    simp [hany]

private theorem Represents.without_key [BEq K] [LawfulBEq K] {c : TableCodec K V} {m : TableMap K V}
    {rows : List Row} (hr : Represents c m rows) (k : K) :
    Represents c (m.delete k) (c.of.table.without (c.key.encode k) rows) where
  keyConsistent kv hkv := by
    simp only [TableMap.delete, List.mem_filter] at hkv
    exact hr.keyConsistent kv hkv.1
  perm := by
    have h1 := hr.perm.filter (fun r => !c.of.table.hasKey (c.key.encode k) r)
    rw [List.filter_map] at h1
    refine h1.trans ?_
    simp only [TableMap.delete, Function.comp_def]
    rw [filter_congr_mem m.entries _ (fun kv => !(kv.1 == k)) fun kv hkv => by
      rw [hasKey_toRow, hr.keyConsistent kv hkv]]

private theorem perm_insertSorted (tbl : Table) (r : Row) (rows : List Row) :
    (tbl.insertSorted r rows).Perm (r :: rows) := by
  induction rows with
  | nil => exact .refl _
  | cons x xs ih =>
    simp only [Table.insertSorted]
    split
    · exact .refl _
    · exact (List.Perm.cons x ih).trans (List.Perm.swap r x xs)

private theorem replace_nodup_perm {α : Type} {l : List α} (p : α → Bool) (r' : α)
    (hl : (l.filter p).length = 1) :
    (l.map fun y => if p y then r' else y).Perm (r' :: l.filter (fun y => !p y)) := by
  induction l with
  | nil => simp at hl
  | cons a rest ih =>
    simp only [List.filter_cons] at hl
    cases hpa : p a with
    | true =>
      simp only [hpa, ↓reduceIte, List.length_cons, Nat.add_eq_right] at hl
      have hnone : rest.filter p = [] := List.eq_nil_of_length_eq_zero hl
      have hall : ∀ y ∈ rest, p y = false := fun y hy => by
        cases hpy : p y with
        | false => rfl
        | true =>
          have : y ∈ rest.filter p := List.mem_filter.mpr ⟨hy, hpy⟩
          rw [hnone] at this; cases this
      simp only [List.map_cons, hpa, ↓reduceIte, List.filter_cons, Bool.not_true, Bool.false_eq_true]
      have hmap : rest.map (fun y => if p y then r' else y) = rest := by
        rw [map_congr_mem rest _ id fun y hy => by simp [hall y hy], List.map_id]
      have hfilt : rest.filter (fun y => !p y) = rest := by
        rw [filter_congr_mem rest _ (fun _ => true) fun y hy => by simp [hall y hy]]
        exact filter_const_true rest
      rw [hmap, hfilt]
    | false =>
      simp only [hpa, Bool.false_eq_true, ↓reduceIte] at hl
      simp only [List.map_cons, hpa, Bool.false_eq_true, ↓reduceIte, List.filter_cons, Bool.not_false]
      exact (List.Perm.cons a (ih hl)).trans (List.Perm.swap r' a _)

private theorem nodup_filter_key_length [BEq K] [LawfulBEq K] {m : TableMap K V} {k : K}
    (hmem : m.contains k = true) :
    (m.entries.filter (fun kv => kv.1 == k)).length = 1 := by
  have ⟨v, hv⟩ := (TableMap.contains_iff_exists_get m k).mp hmem
  have hpair : (k, v) ∈ m.entries := (TableMap.get_some_iff_mem m k v).mp hv
  have hnd := m.nodup
  generalize m.entries = l at hpair hnd
  induction l with
  | nil => cases hpair
  | cons kv rest ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp hpair with rfl | hrest
    · simp only [List.filter_cons, beq_self_eq_true, ↓reduceIte, List.length_cons]
      have hempty : rest.filter (fun x => x.1 == k) = [] := by
        cases hf : rest.filter (fun x => x.1 == k) with
        | nil => rfl
        | cons y ys =>
          have hy : y ∈ rest.filter (fun x => x.1 == k) := hf ▸ List.mem_cons_self
          obtain ⟨hyr, hyk⟩ := List.mem_filter.mp hy
          rw [beq_iff_eq] at hyk
          exact absurd (List.mem_map.mpr ⟨y, hyr, hyk⟩) hnd.1
      rw [hempty]; rfl
    · have hne : kv.1 ≠ k := fun he => by
        subst he; exact hnd.1 (List.mem_map.mpr ⟨(kv.1, v), hrest, rfl⟩)
      simp only [List.filter_cons, beq_eq_false_iff_ne.mpr hne, Bool.false_eq_true, ↓reduceIte]
      exact ih hrest hnd.2

/-- **SQL-lowering soundness for `TableRef.get`:** executing `(t.getOp k).sql` via `SqlOp.exec`
and decoding with `(t.getOp k).decode` yields the exact `TableMap.get k` result. -/
theorem get_sql_sound [BEq K] [LawfulBEq K] (t : TableRef Db K V) (k : K)
    (db : Db) (raw : Lanes.Db.Db) (hr : Represents t.codec (t.getMap db) (raw.rows t.name))
    (hvalid : (t.getOp k).sql.valid = true) (hholds : raw.holds t.name = true) :
    ∃ res raw', (t.getOp k).sql.exec raw = .ok (res, raw') ∧
      (t.getOp k).decode res = .ok ((t.getOp k).eval db) ∧ raw' = raw := by
  simp only [getOp] at hvalid
  refine ⟨.row ((raw.rows t.name).find? (t.table.hasKey (t.codec.key.encode k))), raw, ?_, ?_, rfl⟩
  · simp [getOp, SqlOp.exec, SqlOp.apply, SqlOp.toResult, SqlOp.onRows, SqlOp.writes,
      SqlOp.table, Except.map, hvalid, hholds, table, name]
  · simp only [getOp, decodeOptRow, hr.find_key k]
    cases (t.getMap db).get k with
    | none => rfl
    | some v => simp [decodeRow, t.codec.of.ofRow_toRow]; rfl

/-- **SQL-lowering soundness for `TableRef.contains`.** -/
theorem contains_sql_sound [BEq K] [LawfulBEq K] (t : TableRef Db K V) (k : K)
    (db : Db) (raw : Lanes.Db.Db) (hr : Represents t.codec (t.getMap db) (raw.rows t.name))
    (hvalid : (t.containsOp k).sql.valid = true) (hholds : raw.holds t.name = true) :
    ∃ res raw', (t.containsOp k).sql.exec raw = .ok (res, raw') ∧
      (t.containsOp k).decode res = .ok ((t.containsOp k).eval db) ∧ raw' = raw := by
  simp only [containsOp] at hvalid
  refine ⟨.row ((raw.rows t.name).find? (t.table.hasKey (t.codec.key.encode k))), raw, ?_, ?_, rfl⟩
  · simp [containsOp, SqlOp.exec, SqlOp.apply, SqlOp.toResult, SqlOp.onRows, SqlOp.writes,
      SqlOp.table, Except.map, hvalid, hholds, table, name]
  · simp [containsOp, hr.find_key k, TableMap.contains]

/-- **SQL-lowering soundness for `TableRef.countWhere`.** -/
theorem countWhere_sql_sound [BEq K] [LawfulBEq K] (t : TableRef Db K V)
    (w : WhereClause t.codec.of) (db : Db) (raw : Lanes.Db.Db)
    (hr : Represents t.codec (t.getMap db) (raw.rows t.name))
    (hvalid : (t.countWhereOp w).sql.valid = true) (hholds : raw.holds t.name = true) :
    ∃ res raw', (t.countWhereOp w).sql.exec raw = .ok (res, raw') ∧
      (t.countWhereOp w).decode res = .ok ((t.countWhereOp w).eval db) ∧ raw' = raw := by
  simp only [countWhereOp] at hvalid
  let sc : RichScan := { table := t.table, where_ := w.sql, limit := 0 }
  refine ⟨.count ((raw.rows t.name).filter sc.matches).length, raw, ?_, ?_, rfl⟩
  · simp [countWhereOp, SqlOp.exec, SqlOp.apply, SqlOp.toResult, SqlOp.onRows, SqlOp.writes,
      SqlOp.table, Except.map, hvalid, hholds, table, name, sc]
  · simp only [countWhereOp, decodeCount, TableMap.countWhere]
    congr 1
    have hperm := hr.perm.filter sc.matches
    rw [hperm.length_eq, List.filter_map, List.length_map]
    congr 1
    exact filter_congr_mem (t.getMap db).entries _ _ fun kv _ => by
      simp [sc, RichScan.matches, w.sound]

/-- **SQL-lowering soundness for `TableRef.existsWhere`.** -/
theorem existsWhere_sql_sound [BEq K] [LawfulBEq K] (t : TableRef Db K V)
    (w : WhereClause t.codec.of) (db : Db) (raw : Lanes.Db.Db)
    (hr : Represents t.codec (t.getMap db) (raw.rows t.name))
    (hvalid : (t.existsWhereOp w).sql.valid = true) (hholds : raw.holds t.name = true) :
    ∃ res raw', (t.existsWhereOp w).sql.exec raw = .ok (res, raw') ∧
      (t.existsWhereOp w).decode res = .ok ((t.existsWhereOp w).eval db) ∧ raw' = raw := by
  simp only [existsWhereOp] at hvalid
  let sc : RichScan := { table := t.table, where_ := w.sql, limit := 1 }
  refine ⟨.bool ((raw.rows t.name).any sc.matches), raw, ?_, ?_, rfl⟩
  · simp [existsWhereOp, SqlOp.exec, SqlOp.apply, SqlOp.toResult, SqlOp.onRows, SqlOp.writes,
      SqlOp.table, Except.map, hvalid, hholds, table, name, sc]
  · simp only [existsWhereOp, decodeBool, TableMap.existsWhere]
    congr 1
    rw [perm_any hr.perm, List.any_map]
    exact any_congr_mem (t.getMap db).entries _ _ fun kv _ => by
      simp [sc, RichScan.matches, w.sound]

/-- **SQL-lowering soundness for `TableRef.scanWhere`:** `SqlOp.exec` succeeds, decodes every
returned row cleanly into `List V`, returns `min (countWhere w) limit` matching rows from `m`, and
when `limit ≥ m.countWhere w.eval` the decoded list is a permutation of `m.filter w.eval`. -/
theorem scanWhere_sql_sound [BEq K] [LawfulBEq K] (t : TableRef Db K V)
    (w : WhereClause t.codec.of) (order : OrderBy t.codec.of) (limit : Nat)
    (db : Db) (raw : Lanes.Db.Db) (hr : Represents t.codec (t.getMap db) (raw.rows t.name))
    (hvalid : (t.scanWhereOp w order limit).sql.valid = true) (hholds : raw.holds t.name = true) :
    ∃ res vs raw', (t.scanWhereOp w order limit).sql.exec raw = .ok (res, raw') ∧
      (t.scanWhereOp w order limit).decode res = .ok vs ∧
      vs.length = min ((t.getMap db).countWhere w.eval) limit ∧
      (∀ v ∈ vs, v ∈ (t.getMap db).filter w.eval) ∧
      ((t.getMap db).countWhere w.eval ≤ limit → vs.Perm ((t.getMap db).filter w.eval)) ∧
      raw' = raw := by
  simp only [scanWhereOp] at hvalid
  let sc : RichScan := { table := t.table, where_ := w.sql, orderBy := order.specs, limit }
  have hfiltPerm : ((raw.rows t.name).filter sc.matches).Perm
      (((t.getMap db).filter w.eval).map t.codec.of.toRow) := by
    have h1 := hr.perm.filter sc.matches
    rw [List.filter_map] at h1
    refine h1.trans ?_
    simp only [TableMap.filter, List.map_map, Function.comp_def]
    rw [filter_congr_mem (t.getMap db).entries _ (fun kv => w.eval kv.2) fun kv _ => by
      simp [sc, RichScan.matches, w.sound]]
  have hsortPerm : (((raw.rows t.name).filter sc.matches).mergeSort sc.before).Perm
      (((t.getMap db).filter w.eval).map t.codec.of.toRow) :=
    (List.mergeSort_perm _ _).trans hfiltPerm
  have hsub : sc.run (raw.rows t.name) ⊆ ((t.getMap db).filter w.eval).map t.codec.of.toRow :=
    fun r hr' => hsortPerm.subset (List.mem_of_mem_take hr')
  have hdecExists : ∀ rs : List Row, (∀ r ∈ rs, r ∈ ((t.getMap db).filter w.eval).map t.codec.of.toRow) →
      ∃ vs : List V, decodeRows t.codec.of rs = .ok vs ∧
        rs = vs.map t.codec.of.toRow ∧ ∀ v ∈ vs, v ∈ (t.getMap db).filter w.eval := by
    intro rs hrs
    induction rs with
    | nil => exact ⟨[], rfl, rfl, fun _ h => by cases h⟩
    | cons r rest ih =>
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp (hrs r List.mem_cons_self)
      obtain ⟨vs, hvs, hmap, hmem⟩ := ih fun r' hr' => hrs r' (List.mem_cons_of_mem _ hr')
      refine ⟨v :: vs, ?_, by simp [hmap], ?_⟩
      · simp [decodeRows, decodeRow, t.codec.of.ofRow_toRow, bind, Except.bind, hvs]; rfl
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact hv
        · exact hmem x hx'
  obtain ⟨vs, hdec, hmap, hmem⟩ := hdecExists (sc.run (raw.rows t.name)) hsub
  refine ⟨.rows (sc.run (raw.rows t.name)), vs, raw, ?_, ?_, ?_, hmem, ?_, rfl⟩
  · simp [scanWhereOp, SqlOp.exec, SqlOp.apply, SqlOp.toResult, SqlOp.onRows, SqlOp.writes,
      SqlOp.table, Except.map, hvalid, hholds, table, name, sc]
  · simp [scanWhereOp, decodeRowList, hdec]
  · have hlen1 : vs.length = (sc.run (raw.rows t.name)).length := by rw [hmap, List.length_map]
    rw [hlen1, RichScan.run, List.length_take, hsortPerm.length_eq, List.length_map]
    simp only [TableMap.filter, TableMap.countWhere, List.length_map, Nat.min_comm, sc]
  · intro hle
    have hlen : (((raw.rows t.name).filter sc.matches).mergeSort sc.before).length ≤ limit := by
      rw [hsortPerm.length_eq, List.length_map]
      simpa [TableMap.filter, TableMap.countWhere] using hle
    have htake : sc.run (raw.rows t.name) = ((raw.rows t.name).filter sc.matches).mergeSort sc.before :=
      List.take_of_length_le hlen
    rw [htake] at hmap
    exact perm_of_perm_toRow t.codec.of (hmap ▸ hsortPerm)

/-- **SQL-lowering soundness for `TableRef.insert`:** when no secondary unique-index clash occurs,
executing `(t.insertOp v).sql` matches `(t.insertOp v).eval` and preserves `Represents`. -/
theorem insert_sql_sound [BEq K] [LawfulBEq K] (t : TableRef Db K V) (v : V)
    (db : Db) (raw : Lanes.Db.Db) (hr : Represents t.codec (t.getMap db) (raw.rows t.name))
    (hvalid : (t.insertOp v).sql.valid = true) (hholds : raw.holds t.name = true)
    (hnoclash : t.table.clashes (raw.rows t.name) (t.codec.of.toRow v) = false) :
    ∃ res raw', (t.insertOp v).sql.exec raw = .ok (res, raw') ∧
      (t.insertOp v).decode res = .ok ((t.insertOp v).eval db).1 ∧
      Represents t.codec (t.getMap ((t.insertOp v).eval db).2) (raw'.rows t.name) := by
  simp only [insertOp] at hvalid
  have hkey : t.table.keyOf (t.codec.of.toRow v) = t.codec.key.encode (t.codec.key.keyOf v) :=
    (t.codec.key.encode_keyOf v).symm
  have hany : (raw.rows t.name).any (t.table.hasKey (t.table.keyOf (t.codec.of.toRow v))) =
      (t.getMap db).contains (t.codec.key.keyOf v) := by
    rw [hkey]; exact hr.any_key (t.codec.key.keyOf v)
  cases hcon : (t.getMap db).contains (t.codec.key.keyOf v) with
  | true =>
    refine ⟨.bool false, raw.setRows t.name (raw.rows t.name), ?_, ?_, ?_⟩
    · simp [insertOp, SqlOp.exec, SqlOp.apply, SqlOp.toResult, SqlOp.onRows, SqlOp.writes,
        SqlOp.table, Except.map, hvalid, hholds, table, name, hany, hcon, hnoclash]
    · simp [insertOp, decodeBool, TableMap.insert, hcon]
    · simp only [insertOp, TableMap.insert, hcon, ↓reduceIte, TableRef.get_set]
      rw [rows_setRows_of_holds raw t.name _ hholds]
      exact hr
  | false =>
    refine ⟨.bool true, raw.setRows t.name (t.table.insertSorted (t.codec.of.toRow v) (raw.rows t.name)),
      ?_, ?_, ?_⟩
    · simp [insertOp, SqlOp.exec, SqlOp.apply, SqlOp.toResult, SqlOp.onRows, SqlOp.writes,
        SqlOp.table, Except.map, hvalid, hholds, table, name, hany, hcon, hnoclash]
    · simp [insertOp, decodeBool, TableMap.insert, hcon]
    · simp only [insertOp, TableMap.insert, hcon, Bool.false_eq_true, ↓reduceIte, TableRef.get_set]
      rw [rows_setRows_of_holds raw t.name _ hholds]
      have hdel : (t.getMap db).delete (t.codec.key.keyOf v) = t.getMap db := by
        apply TableMap.ext
        simp only [TableMap.delete]
        exact (filter_congr_mem _ _ (fun _ => true) (fun kv hkv => by
          rcases kv with ⟨k₀, v₀⟩
          by_cases he : k₀ = t.codec.key.keyOf v
          · rw [he] at hkv
            have hg := (TableMap.get_some_iff_mem (t.getMap db) (t.codec.key.keyOf v) v₀).mpr hkv
            have : (t.getMap db).contains (t.codec.key.keyOf v) = true := by simp [TableMap.contains, hg]
            rw [hcon] at this; cases this
          · simp [beq_eq_false_iff_ne.mpr he])).trans (filter_const_true _)
      exact
        { keyConsistent := fun kv hkv => by
            simp only [TableMap.upsert, List.mem_cons] at hkv
            rcases hkv with rfl | hrest
            · rfl
            · rw [hdel] at hrest; exact hr.keyConsistent kv hrest
          perm := by
            simp only [TableMap.upsert, hdel, List.map_cons]
            exact (perm_insertSorted t.table (t.codec.of.toRow v) (raw.rows t.name)).trans
              (List.Perm.cons _ hr.perm) }

/-- **SQL-lowering soundness for `TableRef.upsert`:** when no secondary unique-index clash occurs,
executing `(t.upsertOp v).sql` matches `(t.upsertOp v).eval` and preserves `Represents`. -/
theorem upsert_sql_sound [BEq K] [LawfulBEq K] (t : TableRef Db K V) (v : V)
    (db : Db) (raw : Lanes.Db.Db) (hr : Represents t.codec (t.getMap db) (raw.rows t.name))
    (hvalid : (t.upsertOp v).sql.valid = true) (hholds : raw.holds t.name = true)
    (hnoclash : t.table.clashes (raw.rows t.name) (t.codec.of.toRow v) = false) :
    ∃ res raw', (t.upsertOp v).sql.exec raw = .ok (res, raw') ∧
      (t.upsertOp v).decode res = .ok ((t.upsertOp v).eval db).1 ∧
      Represents t.codec (t.getMap ((t.upsertOp v).eval db).2) (raw'.rows t.name) := by
  simp only [upsertOp] at hvalid
  have hkey : t.table.keyOf (t.codec.of.toRow v) = t.codec.key.encode (t.codec.key.keyOf v) :=
    (t.codec.key.encode_keyOf v).symm
  let rows' := t.table.insertSorted (t.codec.of.toRow v)
    (t.table.without (t.table.keyOf (t.codec.of.toRow v)) (raw.rows t.name))
  refine ⟨.bool true, raw.setRows t.name rows', ?_, rfl, ?_⟩
  · simp [upsertOp, SqlOp.exec, SqlOp.apply, SqlOp.toResult, SqlOp.onRows, SqlOp.writes,
      SqlOp.table, Except.map, hvalid, hholds, table, name, hnoclash, rows']
  · simp only [upsertOp, TableRef.get_set]
    rw [rows_setRows_of_holds raw t.name _ hholds]
    have hwo := hr.without_key (t.codec.key.keyOf v)
    exact
      { keyConsistent := fun kv hkv => by
          simp only [TableMap.upsert, List.mem_cons] at hkv
          rcases hkv with rfl | hrest
          · rfl
          · exact hwo.keyConsistent kv hrest
        perm := by
          simp only [TableMap.upsert, List.map_cons, rows', hkey]
          exact (perm_insertSorted t.table (t.codec.of.toRow v) _).trans
            (List.Perm.cons _ hwo.perm) }

/-- **SQL-lowering soundness for `TableRef.replace` (whole-row `UPDATE … WHERE pk = $1`).** -/
theorem replace_sql_sound [BEq K] [LawfulBEq K] (t : TableRef Db K V) (v : V)
    (db : Db) (raw : Lanes.Db.Db) (hr : Represents t.codec (t.getMap db) (raw.rows t.name))
    (hvalid : (t.replaceOp v).sql.valid = true) (hholds : raw.holds t.name = true)
    (hnoclash : t.table.clashes (raw.rows t.name) (t.codec.of.toRow v) = false) :
    ∃ res raw', (t.replaceOp v).sql.exec raw = .ok (res, raw') ∧
      (t.replaceOp v).decode res = .ok ((t.replaceOp v).eval db).1 ∧
      Represents t.codec (t.getMap ((t.replaceOp v).eval db).2) (raw'.rows t.name) := by
  simp only [replaceOp] at hvalid
  let k := t.codec.key.keyOf v
  have hkey : t.table.keyOf (t.codec.of.toRow v) = t.codec.key.encode k :=
    (t.codec.key.encode_keyOf v).symm
  have hany : (raw.rows t.name).any (t.table.hasKey (t.table.keyOf (t.codec.of.toRow v))) =
      (t.getMap db).contains k := by
    rw [hkey]; exact hr.any_key k
  cases hcon : (t.getMap db).contains k with
  | false =>
    have hnone : (t.getMap db).get k = none := by
      cases hg : (t.getMap db).get k with
      | none => rfl
      | some _ => simp [TableMap.contains, hg] at hcon
    refine ⟨.bool false, raw.setRows t.name (raw.rows t.name), ?_, ?_, ?_⟩
    · simp [replaceOp, SqlOp.exec, SqlOp.apply, SqlOp.toResult, SqlOp.onRows, SqlOp.writes,
        SqlOp.table, Except.map, hvalid, hholds, table, name, hany, hcon, hnoclash]
    · simp [replaceOp, decodeBool, TableMap.update, TableMap.updateReturning, k, hnone]
    · simp only [replaceOp, TableMap.update, TableMap.updateReturning, k, hnone, TableRef.get_set]
      rw [rows_setRows_of_holds raw t.name _ hholds]
      exact hr
  | true =>
    obtain ⟨old, hold⟩ := (TableMap.contains_iff_exists_get (t.getMap db) k).mp hcon
    let rows' := (raw.rows t.name).map fun x =>
      if t.table.hasKey (t.table.keyOf (t.codec.of.toRow v)) x then t.codec.of.toRow v else x
    refine ⟨.bool true, raw.setRows t.name rows', ?_, ?_, ?_⟩
    · simp [replaceOp, SqlOp.exec, SqlOp.apply, SqlOp.toResult, SqlOp.onRows, SqlOp.writes,
        SqlOp.table, Except.map, hvalid, hholds, table, name, hany, hcon, hnoclash, rows']
    · simp [replaceOp, decodeBool, TableMap.update, TableMap.updateReturning, k, hold]
    · simp only [replaceOp, TableMap.update, TableMap.updateReturning, k, hold, TableRef.get_set]
      rw [rows_setRows_of_holds raw t.name _ hholds]
      have hwo := hr.without_key k
      have hfltLen : ((raw.rows t.name).filter (t.table.hasKey (t.codec.key.encode k))).length = 1 := by
        rw [(hr.perm.filter _).length_eq, List.filter_map, List.length_map]
        rw [filter_congr_mem (t.getMap db).entries _ (fun kv => kv.1 == k) fun kv hkv => by
          simp only [Function.comp_apply, hasKey_toRow, hr.keyConsistent kv hkv]]
        exact nodup_filter_key_length hcon
      exact
        { keyConsistent := fun kv hkv => by
            simp only [TableMap.upsert, List.mem_cons] at hkv
            rcases hkv with rfl | hrest
            · rfl
            · exact hwo.keyConsistent kv hrest
          perm := by
            simp only [TableMap.upsert, List.map_cons, rows', hkey]
            exact (replace_nodup_perm (t.table.hasKey (t.codec.key.encode k))
              (t.codec.of.toRow v) hfltLen).trans (List.Perm.cons _ hwo.perm) }

/-- **SQL-lowering soundness for `TableRef.patch` (partial-column `UPDATE t SET <sets> WHERE pk = $1`).** -/
theorem patch_sql_sound [BEq K] [LawfulBEq K] (t : TableRef Db K V) (k : K)
    (sets : SetClause t.codec.of) (db : Db) (raw : Lanes.Db.Db)
    (hr : Represents t.codec (t.getMap db) (raw.rows t.name))
    (hvalid : (t.patchOp k sets).sql.valid = true) (hholds : raw.holds t.name = true)
    (hadmit : ∀ v, (t.getMap db).get k = some v →
      t.table.admits (t.codec.of.toRow (sets.apply v)) = true ∧
      t.table.clashes (raw.rows t.name) (t.codec.of.toRow (sets.apply v)) = false) :
    ∃ res raw', (t.patchOp k sets).sql.exec raw = .ok (res, raw') ∧
      (t.patchOp k sets).decode res = .ok ((t.patchOp k sets).eval db).1 ∧
      Represents t.codec (t.getMap ((t.patchOp k sets).eval db).2) (raw'.rows t.name) := by
  simp only [patchOp] at hvalid
  have hfind := hr.find_key k
  cases hg : (t.getMap db).get k with
  | none =>
    rw [hg] at hfind
    refine ⟨.bool false, raw.setRows t.name (raw.rows t.name), ?_, ?_, ?_⟩
    · simp [patchOp, SqlOp.exec, SqlOp.apply, SqlOp.toResult, SqlOp.onRows, SqlOp.writes,
        SqlOp.table, Except.map, hvalid, hholds, table, name, hfind]
    · simp [patchOp, decodeBool, TableMap.update, TableMap.updateReturning, hg]
    · simp only [patchOp, TableMap.update, TableMap.updateReturning, hg, TableRef.get_set]
      rw [rows_setRows_of_holds raw t.name _ hholds]
      exact hr
  | some v =>
    rw [hg] at hfind
    obtain ⟨hadm, hnc⟩ := hadmit v hg
    have hsets : applySets (t.codec.of.toRow v) sets.sql = t.codec.of.toRow (sets.apply v) :=
      sets.sound v
    let rows' := (raw.rows t.name).map fun x =>
      if t.table.hasKey (t.codec.key.encode k) x then t.codec.of.toRow (sets.apply v) else x
    refine ⟨.bool true, raw.setRows t.name rows', ?_, ?_, ?_⟩
    · simp [patchOp, SqlOp.exec, SqlOp.apply, SqlOp.toResult, SqlOp.onRows, SqlOp.writes,
        SqlOp.table, Except.map, hvalid, hholds, table, name, hfind, hsets, hadm, hnc, rows']
    · simp [patchOp, decodeBool, TableMap.update, TableMap.updateReturning, hg]
    · simp only [patchOp, TableMap.update, TableMap.updateReturning, hg, TableRef.get_set]
      rw [rows_setRows_of_holds raw t.name _ hholds]
      have hcon : (t.getMap db).contains k = true := by simp [TableMap.contains, hg]
      have hwo := hr.without_key k
      have hfltLen : ((raw.rows t.name).filter (t.table.hasKey (t.codec.key.encode k))).length = 1 := by
        rw [(hr.perm.filter _).length_eq, List.filter_map, List.length_map]
        rw [filter_congr_mem (t.getMap db).entries _ (fun kv => kv.1 == k) fun kv hkv => by
          simp only [Function.comp_apply, hasKey_toRow, hr.keyConsistent kv hkv]]
        exact nodup_filter_key_length hcon
      have hv_key : t.codec.key.keyOf (sets.apply v) = k := by
        have hmem := (TableMap.get_some_iff_mem (t.getMap db) k v).mp hg
        have hk0 : t.codec.key.keyOf v = k := hr.keyConsistent (k, v) hmem
        have hke := sets.apply_preserves_key v
        rw [← t.codec.key.encode_keyOf, ← t.codec.key.encode_keyOf] at hke
        exact (key_encode_inj hke).trans hk0
      exact
        { keyConsistent := fun kv hkv => by
            simp only [TableMap.upsert, List.mem_cons] at hkv
            rcases hkv with rfl | hrest
            · exact hv_key
            · exact hwo.keyConsistent kv hrest
          perm := by
            simp only [TableMap.upsert, List.map_cons, rows']
            exact (replace_nodup_perm (t.table.hasKey (t.codec.key.encode k))
              (t.codec.of.toRow (sets.apply v)) hfltLen).trans (List.Perm.cons _ hwo.perm) }

/-- **SQL-lowering soundness for `TableRef.delete`.** -/
theorem delete_sql_sound [BEq K] [LawfulBEq K] (t : TableRef Db K V) (k : K)
    (db : Db) (raw : Lanes.Db.Db) (hr : Represents t.codec (t.getMap db) (raw.rows t.name))
    (hvalid : (t.deleteOp k).sql.valid = true) (hholds : raw.holds t.name = true) :
    ∃ res raw', (t.deleteOp k).sql.exec raw = .ok (res, raw') ∧
      (t.deleteOp k).decode res = .ok ((t.deleteOp k).eval db).1 ∧
      Represents t.codec (t.getMap ((t.deleteOp k).eval db).2) (raw'.rows t.name) := by
  simp only [deleteOp] at hvalid
  refine ⟨.bool ((raw.rows t.name).any (t.table.hasKey (t.codec.key.encode k))),
    raw.setRows t.name (t.table.without (t.codec.key.encode k) (raw.rows t.name)), ?_, ?_, ?_⟩
  · simp [deleteOp, SqlOp.exec, SqlOp.apply, SqlOp.toResult, SqlOp.onRows, SqlOp.writes,
      SqlOp.table, Except.map, hvalid, hholds, table, name]
  · simp [deleteOp, decodeBool, hr.any_key k, TableMap.deleteReturning, TableMap.contains]
  · simp only [deleteOp, TableMap.deleteReturning, TableRef.get_set]
    rw [rows_setRows_of_holds raw t.name _ hholds]
    exact hr.without_key k

/-- **SQL-lowering soundness for `TableRef.updateWhere`:** when updated rows satisfy schema bounds
and secondary unique indexes, `SqlOp.exec` preserves `Represents` and decodes a permutation of the
updated rows returned by `TableMap.updateWhere`. -/
theorem updateWhere_sql_sound [BEq K] [LawfulBEq K] (t : TableRef Db K V)
    (w : WhereClause t.codec.of) (sets : SetClause t.codec.of)
    (db : Db) (raw : Lanes.Db.Db) (hr : Represents t.codec (t.getMap db) (raw.rows t.name))
    (hvalid : (t.updateWhereOp w sets).sql.valid = true) (hholds : raw.holds t.name = true)
    (hok :
      let sc : RichScan := { table := t.table, where_ := w.sql }
      let nextRows := (raw.rows t.name).map fun r => if sc.matches r then applySets r sets.sql else r
      let updated := ((raw.rows t.name).filter sc.matches).map (applySets · sets.sql)
      (updated.all t.table.admits && !(updated.any fun r => t.table.clashes nextRows r)) = true) :
    ∃ res vs raw', (t.updateWhereOp w sets).sql.exec raw = .ok (res, raw') ∧
      (t.updateWhereOp w sets).decode res = .ok vs ∧
      vs.Perm ((t.updateWhereOp w sets).eval db).1 ∧
      Represents t.codec (t.getMap ((t.updateWhereOp w sets).eval db).2) (raw'.rows t.name) := by
  simp only [updateWhereOp] at hvalid
  dsimp only at hok
  let sc : RichScan := { table := t.table, where_ := w.sql }
  let nextRows := (raw.rows t.name).map fun r => if sc.matches r then applySets r sets.sql else r
  let updated := ((raw.rows t.name).filter sc.matches).map (applySets · sets.sql)
  have hupdPerm : updated.Perm (((t.getMap db).updateWhere w.eval sets.apply).1.map t.codec.of.toRow) := by
    have h1 := (hr.perm.filter sc.matches).map (applySets · sets.sql)
    refine h1.trans ?_
    simp only [TableMap.updateWhere, List.filter_map, List.map_map, Function.comp_def]
    rw [filter_congr_mem (t.getMap db).entries _ (fun kv => w.eval kv.2) fun kv _ => by
      simp [sc, RichScan.matches, w.sound]]
    rw [map_congr_mem _ _ (fun kv => t.codec.of.toRow (sets.apply kv.2)) fun kv _ => sets.sound kv.2]
  have hdecExists : ∀ rs : List Row,
      (∀ r ∈ rs, r ∈ ((t.getMap db).updateWhere w.eval sets.apply).1.map t.codec.of.toRow) →
      ∃ vs : List V, decodeRows t.codec.of rs = .ok vs ∧ rs = vs.map t.codec.of.toRow := by
    intro rs hrs
    induction rs with
    | nil => exact ⟨[], rfl, rfl⟩
    | cons r rest ih =>
      obtain ⟨v, _, rfl⟩ := List.mem_map.mp (hrs r List.mem_cons_self)
      obtain ⟨vs, hvs, hmap⟩ := ih fun r' hr' => hrs r' (List.mem_cons_of_mem _ hr')
      exact ⟨v :: vs, by simp [decodeRows, decodeRow, t.codec.of.ofRow_toRow, bind, Except.bind, hvs]; rfl,
        by simp [hmap]⟩
  obtain ⟨vs, hdec, hmap⟩ := hdecExists updated fun r hr' => hupdPerm.subset hr'
  have hvsPerm : vs.Perm ((t.getMap db).updateWhere w.eval sets.apply).1 :=
    perm_of_perm_toRow t.codec.of (hmap ▸ hupdPerm)
  refine ⟨.rows updated, vs, raw.setRows t.name nextRows, ?_, ?_, hvsPerm, ?_⟩
  · simp only [updateWhereOp, SqlOp.exec, SqlOp.apply, SqlOp.toResult, SqlOp.onRows, SqlOp.writes,
      SqlOp.table, hvalid, hholds, Bool.and_self, ↓reduceIte, Except.map, table, name]
    change Except.ok (SqlResult.rows (if _ then updated else []),
      raw.setRows t.name (if _ then nextRows else _)) = _
    simp only [table, name] at hok ⊢
    simp only [hok, ↓reduceIte]
  · simp [updateWhereOp, decodeRowList, hdec]
  · simp only [updateWhereOp, TableRef.get_set]
    rw [rows_setRows_of_holds raw t.name _ hholds]
    exact
      { keyConsistent := fun kv hkv => by
          simp only [TableMap.updateWhere, List.mem_map] at hkv
          obtain ⟨⟨k₀, v₀⟩, hm₀, rfl⟩ := hkv
          dsimp only
          split
          · have hke := sets.apply_preserves_key v₀
            rw [← t.codec.key.encode_keyOf, ← t.codec.key.encode_keyOf] at hke
            exact (key_encode_inj hke).trans (hr.keyConsistent (k₀, v₀) hm₀)
          · exact hr.keyConsistent (k₀, v₀) hm₀
        perm := by
          have h1 := hr.perm.map (fun r => if sc.matches r then applySets r sets.sql else r)
          refine h1.trans ?_
          simp only [TableMap.updateWhere, List.map_map, Function.comp_def]
          rw [map_congr_mem (t.getMap db).entries _
            (fun kv => t.codec.of.toRow (if w.eval kv.2 = true then (kv.1, sets.apply kv.2) else kv).2)
            fun kv _ => by
              simp only [sc, RichScan.matches, List.all_nil, Bool.true_and, Option.all_none,
                Bool.and_true, w.sound]
              cases w.eval kv.2 <;> simp [sets.sound]] }

/-- **SQL-lowering soundness for `TableRef.deleteWhere`:** `SqlOp.exec` preserves `Represents` and
decodes a permutation of the deleted rows returned by `TableMap.deleteWhere`. -/
theorem deleteWhere_sql_sound [BEq K] [LawfulBEq K] (t : TableRef Db K V)
    (w : WhereClause t.codec.of) (db : Db) (raw : Lanes.Db.Db)
    (hr : Represents t.codec (t.getMap db) (raw.rows t.name))
    (hvalid : (t.deleteWhereOp w).sql.valid = true) (hholds : raw.holds t.name = true) :
    ∃ res vs raw', (t.deleteWhereOp w).sql.exec raw = .ok (res, raw') ∧
      (t.deleteWhereOp w).decode res = .ok vs ∧
      vs.Perm ((t.deleteWhereOp w).eval db).1 ∧
      Represents t.codec (t.getMap ((t.deleteWhereOp w).eval db).2) (raw'.rows t.name) := by
  simp only [deleteWhereOp] at hvalid
  let sc : RichScan := { table := t.table, where_ := w.sql }
  let removed := (raw.rows t.name).filter sc.matches
  let kept := (raw.rows t.name).filter (!sc.matches ·)
  have hremPerm : removed.Perm (((t.getMap db).deleteWhere w.eval).1.map t.codec.of.toRow) := by
    have h1 := hr.perm.filter sc.matches
    refine h1.trans ?_
    simp only [TableMap.deleteWhere, List.filter_map, List.map_map, Function.comp_def]
    rw [filter_congr_mem (t.getMap db).entries _ (fun kv => w.eval kv.2) fun kv _ => by
      simp [sc, RichScan.matches, w.sound]]
  have hdecExists : ∀ rs : List Row,
      (∀ r ∈ rs, r ∈ ((t.getMap db).deleteWhere w.eval).1.map t.codec.of.toRow) →
      ∃ vs : List V, decodeRows t.codec.of rs = .ok vs ∧ rs = vs.map t.codec.of.toRow := by
    intro rs hrs
    induction rs with
    | nil => exact ⟨[], rfl, rfl⟩
    | cons r rest ih =>
      obtain ⟨v, _, rfl⟩ := List.mem_map.mp (hrs r List.mem_cons_self)
      obtain ⟨vs, hvs, hmap⟩ := ih fun r' hr' => hrs r' (List.mem_cons_of_mem _ hr')
      exact ⟨v :: vs, by simp [decodeRows, decodeRow, t.codec.of.ofRow_toRow, bind, Except.bind, hvs]; rfl,
        by simp [hmap]⟩
  obtain ⟨vs, hdec, hmap⟩ := hdecExists removed fun r hr' => hremPerm.subset hr'
  have hvsPerm : vs.Perm ((t.getMap db).deleteWhere w.eval).1 :=
    perm_of_perm_toRow t.codec.of (hmap ▸ hremPerm)
  refine ⟨.rows removed, vs, raw.setRows t.name kept, ?_, ?_, hvsPerm, ?_⟩
  · simp [deleteWhereOp, SqlOp.exec, SqlOp.apply, SqlOp.toResult, SqlOp.onRows, SqlOp.writes,
      SqlOp.table, Except.map, hvalid, hholds, table, name, sc, removed, kept]
  · simp [deleteWhereOp, decodeRowList, hdec]
  · simp only [deleteWhereOp, TableRef.get_set]
    rw [rows_setRows_of_holds raw t.name _ hholds]
    exact
      { keyConsistent := fun kv hkv => by
          simp only [TableMap.deleteWhere, List.mem_filter] at hkv
          exact hr.keyConsistent kv hkv.1
        perm := by
          have h1 := hr.perm.filter (fun r => !sc.matches r)
          refine h1.trans ?_
          simp only [TableMap.deleteWhere, List.filter_map, Function.comp_def]
          rw [filter_congr_mem (t.getMap db).entries _ (fun kv => !w.eval kv.2) fun kv _ => by
            simp [sc, RichScan.matches, w.sound]] }

end TableRef

/-! ## `db_wp` tactic: collapses `DbM.wp`, `DbM.wpTotal`, and `DbM.commits` directly to `TableMap` goals -/

syntax (name := dbWp) "db_wp" (" [" Lean.Parser.Tactic.simpLemma,* "]")? : tactic

macro_rules
  | `(tactic| db_wp [$defs,*]) => `(tactic|
      simp only [$defs,*, DbM.commits, DbM.bind_eq, DbM.pure_eq,
        DbM.wp_pure, DbM.wp_abort, DbM.wp_moment, DbM.wp_freshIdK, DbM.wp_read, DbM.wp_write,
        DbM.wp_bothK, DbM.wp_bind, DbM.wp_map, DbM.wp_seq, DbM.wp_seqLeft, DbM.wp_ite,
        DbM.wp_liftQuery, DbM.wp_getMoment, DbM.wp_now, DbM.wp_nowMs, DbM.wp_freshId, DbM.wp_both,
        DbM.wpTotal_pure, DbM.wpTotal_abort, DbM.wpTotal_moment, DbM.wpTotal_freshIdK,
        DbM.wpTotal_read, DbM.wpTotal_write, DbM.wpTotal_bothK, DbM.wpTotal_bind, DbM.wpTotal_map,
        DbM.wpTotal_seq, DbM.wpTotal_seqLeft, DbM.wpTotal_ite, DbM.wpTotal_liftQuery,
        DbM.wpTotal_getMoment, DbM.wpTotal_now, DbM.wpTotal_nowMs, DbM.wpTotal_freshId,
        DbM.wpTotal_both,
        TableRef.wp_get, TableRef.wp_contains, TableRef.wp_getMany, TableRef.wp_countWhere,
        TableRef.wp_existsWhere, TableRef.wp_scanWhere, TableRef.wp_scanKeyset,
        TableRef.wp_forUpdateSkipLocked, TableRef.wp_sumWhere, TableRef.wp_minWhere,
        TableRef.wp_maxWhere, TableRef.wp_avgWhere, TableRef.wp_insert, TableRef.wp_upsert,
        TableRef.wp_replace, TableRef.wp_replaceReturning, TableRef.wp_patch,
        TableRef.wp_patchReturning, TableRef.wp_updateWhere, TableRef.wp_updateWhereCount,
        TableRef.wp_delete, TableRef.wp_deleteReturning, TableRef.wp_deleteWhere,
        TableRef.wp_deleteWhereCount,
        TableRef.wpTotal_get, TableRef.wpTotal_contains, TableRef.wpTotal_getMany,
        TableRef.wpTotal_countWhere, TableRef.wpTotal_existsWhere, TableRef.wpTotal_scanWhere,
        TableRef.wpTotal_scanKeyset, TableRef.wpTotal_forUpdateSkipLocked,
        TableRef.wpTotal_sumWhere, TableRef.wpTotal_minWhere, TableRef.wpTotal_maxWhere,
        TableRef.wpTotal_avgWhere, TableRef.wpTotal_insert, TableRef.wpTotal_upsert,
        TableRef.wpTotal_replace, TableRef.wpTotal_replaceReturning, TableRef.wpTotal_patch,
        TableRef.wpTotal_patchReturning, TableRef.wpTotal_updateWhere,
        TableRef.wpTotal_updateWhereCount, TableRef.wpTotal_delete, TableRef.wpTotal_deleteReturning,
        TableRef.wpTotal_deleteWhere, TableRef.wpTotal_deleteWhereCount,
        implies_true, and_true, true_and])
  | `(tactic| db_wp) => `(tactic| db_wp [DbM.bind_eq])

end Lanes.Db
