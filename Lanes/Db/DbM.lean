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
Production single effect-indexed database monad `DbM (.read | .write) Db E α` (`QueryME`, `TxnME`, `QueryM`, `TxnM`)
with genuinely SQL-executable steps (`ReadOp`, `WriteOp`, `SqlOp`, `SqlResult`, `DbM.runViaSql`),
typed SQL clause ASTs (`WhereClause`, `OrderBy`, `SetClause`, `KeysetCursor`) built from `ColOf`,
concrete `TableRef` lenses carrying `TableCodec` with unique secondary-index enforcement,
`Moment`/`nowMs`, lazy retry-memoized `freshId`, read-only applicative `both` pipelining, and
indexed write interface (`CmdHandlerE`, `TypedStoreE`, `TypedRunnerE`). Weakest preconditions,
`db_wp`, and SQL-lowering soundness theorems live in `Lanes/Db/DbMSound.lean`.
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

/-- `col = ANY($1)` on a non-null `Scalar β` column, capped at `Scan.in_max` (512) values to match
`SqlWhere.condValid`. -/
def anyOf {V β : Type} {t : TableOf V} [Scalar β] [BEq β] [LawfulBEq β]
    (col : ColOf t β) (xs : List β)
    (henc : col.encode = ColumnOf.toValue := by rfl) : WhereClause t where
  sql := .atom col.index (.anyOf ((xs.take Scan.in_max).map Scalar.toValue))
  eval v := (xs.take Scan.in_max).contains (col.get v)
  sound v := by
    simp only [SqlWhere.holds, col.get_encode, henc, SqlCond.holds, ColumnOf.toValue_scalar,
      scalar_toValue_bne_null, Bool.true_and, List.any_map]
    induction (xs.take Scan.in_max) with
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

/-! ## SQL-executable step descriptors (`ReadOp`, `WriteOp`), `FromRawDb`, & `DbM (.read | .write) Db E` -/

/-- Optional decoder from raw `Lanes.Db.Db` rows into a typed schema `Db`, used by the in-memory
store to evaluate standalone `RawQuery` specs without a SQL engine. `lanes_data schema` derives
this automatically. -/
class FromRawDb (Db : Type) where
  fromRaw? : Option (Lanes.Db.Db → Db)

instance (priority := low) {Db : Type} : FromRawDb Db where
  fromRaw? := none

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

/-- Single effect-indexed monad for both read-only `QueryM`/`QueryME` (`Effect.read`) and
`SERIALIZABLE` `TxnM`/`TxnME` (`Effect.write`), parameterized by typed abort error `E`.
`freshIdK` and `write` carry `eff = .write` so they are statically excluded from read-only queries,
while `bothK` carries `eff = .read` so applicative 1-RTT pipelining is statically restricted to
read-only branches (lift into `TxnME` via `DbM.liftQuery`). -/
inductive DbM (eff : Effect) (Db : Type) (E : Type) : Type → Type 1 where
  | pure {α} : α → DbM eff Db E α
  | abort {α} : E → DbM eff Db E α
  | moment {α} : (Moment → DbM eff Db E α) → DbM eff Db E α
  | freshIdK {α} (hw : eff = .write) : (Int64 → DbM eff Db E α) → DbM eff Db E α
  | read {α β} (op : ReadOp Db β) (k : β → DbM eff Db E α) : DbM eff Db E α
  | write {α β} (hw : eff = .write) (op : WriteOp Db β) (k : β → DbM eff Db E α) : DbM eff Db E α
  | bothK {α β γ} (hr : eff = .read) (left : DbM eff Db E β) (right : DbM eff Db E γ)
      (k : β × γ → DbM eff Db E α) : DbM eff Db E α

abbrev QueryME (Db E α : Type) := DbM .read Db E α
abbrev TxnME (Db E α : Type) := DbM .write Db E α
abbrev QueryM (Db α : Type) := DbM .read Db String α
abbrev TxnM (Db α : Type) := DbM .write Db String α

/-- Error returned by pure SQL execution (`DbM.runViaSql`): either a typed domain abort `aborted e`
or a wire/schema/decode error `sql msg`. -/
inductive SqlError (E : Type) where
  | aborted (e : E)
  | sql (msg : String)
  deriving DecidableEq, Repr, Hashable

/-- One attempt outcome of a typed-error `DbM eff Db E A` on a live SQL connection. -/
inductive TypedAttempt (E A : Type) where
  | committed (a : A)
  | abortedE (e : E)
  | aborted (why : String)
  | conflict
  | dropped
  | unknown
  | error (code : String)
  deriving DecidableEq, Repr, Hashable

namespace TypedAttempt

def toAttempt {E A : Type} : TypedAttempt E A → Attempt A
  | .committed a => .committed a
  | .abortedE _ => .aborted "aborted"
  | .aborted why => .aborted why
  | .conflict => .conflict
  | .dropped => .dropped
  | .unknown => .unknown
  | .error code => .error code

def ofAttempt {E A : Type} : Attempt A → TypedAttempt E A
  | .committed a => .committed a
  | .aborted why => .aborted why
  | .conflict => .conflict
  | .dropped => .dropped
  | .unknown => .unknown
  | .error code => .error code

end TypedAttempt

namespace DbM

def bind {eff : Effect} {Db E α β : Type} :
    DbM eff Db E α → (α → DbM eff Db E β) → DbM eff Db E β
  | .pure a, f => f a
  | .abort e, _ => .abort e
  | .moment k, f => .moment fun m => bind (k m) f
  | .freshIdK hw k, f => .freshIdK hw fun id => bind (k id) f
  | .read op k, f => .read op fun r => bind (k r) f
  | .write hw op k, f => .write hw op fun r => bind (k r) f
  | .bothK hr l r k, f => .bothK hr l r fun ab => bind (k ab) f

instance {eff : Effect} {Db E : Type} : Monad (DbM eff Db E) where
  pure := DbM.pure
  bind := DbM.bind

theorem bind_pure {eff : Effect} {Db E α : Type} (t : DbM eff Db E α) :
    t.bind DbM.pure = t := by
  induction t with
  | pure _ => rfl
  | abort _ => rfl
  | moment k ih => simp only [bind]; congr; funext m; exact ih m
  | freshIdK hw k ih => simp only [bind]; congr; funext id; exact ih id
  | read op k ih => simp only [bind]; congr; funext r; exact ih r
  | write hw op k ih => simp only [bind]; congr; funext r; exact ih r
  | bothK hr l r k _ _ ihk => simp only [bind]; congr; funext ab; exact ihk ab

theorem bind_assoc {eff : Effect} {Db E α β γ : Type} (t : DbM eff Db E α)
    (f : α → DbM eff Db E β) (g : β → DbM eff Db E γ) :
    (t.bind f).bind g = t.bind fun a => (f a).bind g := by
  induction t with
  | pure _ => rfl
  | abort _ => rfl
  | moment k ih => simp only [bind]; congr; funext m; exact ih m f
  | freshIdK hw k ih => simp only [bind]; congr; funext id; exact ih id f
  | read op k ih => simp only [bind]; congr; funext r; exact ih r f
  | write hw op k ih => simp only [bind]; congr; funext r; exact ih r f
  | bothK hr l r k _ _ ihk => simp only [bind]; congr; funext ab; exact ihk ab f

instance {eff : Effect} {Db E : Type} : LawfulMonad (DbM eff Db E) :=
  LawfulMonad.mk'
    (id_map := fun t => by show t.bind DbM.pure = t; exact bind_pure t)
    (pure_bind := fun _ _ => rfl)
    (bind_assoc := fun t f g => bind_assoc t f g)

theorem bind_eq {eff : Effect} {Db E α β : Type} (t : DbM eff Db E α) (f : α → DbM eff Db E β) :
    (t >>= f) = t.bind f := rfl

theorem pure_eq {eff : Effect} {Db E α : Type} (a : α) :
    (Pure.pure a : DbM eff Db E α) = DbM.pure a := rfl

/-- Transform the typed abort error `E` to `E'` without changing any database steps. -/
def mapError {eff : Effect} {Db E E' α : Type} (f : E → E') :
    DbM eff Db E α → DbM eff Db E' α
  | .pure a => .pure a
  | .abort e => .abort (f e)
  | .moment k => .moment fun m => mapError f (k m)
  | .freshIdK hw k => .freshIdK hw fun id => mapError f (k id)
  | .read op k => .read op fun r => mapError f (k r)
  | .write hw op k => .write hw op fun r => mapError f (k r)
  | .bothK hr l r k => .bothK hr (mapError f l) (mapError f r) fun ab => mapError f (k ab)

/-- Embed a read-only `QueryME` into a read-write `TxnME`. -/
def liftQuery {Db E α : Type} : QueryME Db E α → TxnME Db E α
  | .pure a => .pure a
  | .abort e => .abort e
  | .moment k => .moment fun m => liftQuery (k m)
  | .freshIdK hw _ => nomatch hw
  | .read op k => .read op fun r => liftQuery (k r)
  | .write hw _ _ => nomatch hw
  | .bothK _ l r k =>
    (liftQuery l).bind fun a => (liftQuery r).bind fun b => liftQuery (k (a, b))

/-- Read the current `Moment` (wall time and trace seed) in either `QueryME` or `TxnME`. -/
def getMoment {eff : Effect} {Db E : Type} : DbM eff Db E Moment :=
  .moment .pure

/-- Wall time in Unix epoch milliseconds as `Int64`, available in both `QueryME` and `TxnME`. -/
def nowMs {eff : Effect} {Db E : Type} : DbM eff Db E Int64 :=
  .moment fun m => .pure (Int64.ofNat m.now_ms)

/-- Allocate a fresh `Int64` identifier inside a write transaction (lazy and retry-memoized at
runtime; universally quantified in `wp`, `wpTotal`, and `wpResult`). -/
def freshId {Db E : Type} : TxnME Db E Int64 :=
  .freshIdK rfl .pure

/-- Applicative pipelining on read-only queries: runs `left` and `right` sequentially in Lean
semantics, and compiles to 1-RTT heterogeneous extended-query pipelining on PostgreSQL.
Statically restricted to `QueryME` so writes can never race with pipelined reads; lift into
`TxnME` via `DbM.liftQuery`. -/
def both {Db E α β : Type} (left : QueryME Db E α) (right : QueryME Db E β) :
    QueryME Db E (α × β) :=
  .bothK rfl left right .pure

/-! ### Deterministic semantics (`run`), lazy retry-memoized `freshId` (`IdMemo`, `runMemo`),
and pure SQL execution (`runViaSql`) -/

/-- Run a `DbM` deterministically over typed state `Db` given a `Moment`, an `Int64` id stream
`ids`, and an initial `db`. Returns `(result, nextDb, nextIdIndex)` on commit or `.error e` on
typed abort (leaving pre-state untouched by the caller). -/
def run {eff : Effect} {Db E α : Type} :
    DbM eff Db E α → Moment → (Nat → Int64) → Nat → Db → Except E (α × Db × Nat)
  | .pure a, _, _, i, db => .ok (a, db, i)
  | .abort e, _, _, _, _ => .error e
  | .moment k, m, ids, i, db => (k m).run m ids i db
  | .freshIdK _ k, m, ids, i, db => (k (ids i)).run m ids (i + 1) db
  | .read op k, m, ids, i, db => (k (op.eval db)).run m ids i db
  | .write _ op k, m, ids, i, db =>
    let (r, db') := op.eval db
    (k r).run m ids i db'
  | .bothK _ l r k, m, ids, i, db =>
    match l.run m ids i db with
    | .error e => .error e
    | .ok (a, db₁, i₁) =>
      match r.run m ids i₁ db₁ with
      | .error e => .error e
      | .ok (b, db₂, i₂) => (k (a, b)).run m ids i₂ db₂

/-- Run a read-only `QueryME` (needs no id stream and returns only the answer or typed abort). -/
def runQuery {Db E α : Type} (q : QueryME Db E α) (m : Moment) (db : Db) : Except E α :=
  (q.run m (fun _ => 0) 0 db).map (·.1)

/-- Execute a `DbM` purely through `op.sql` and `op.decode` on a raw `Db` (ignoring `op.eval`
completely), proving end-to-end SQL executability for PostgreSQL and SQLite drivers. -/
def runViaSql {eff : Effect} {S E α : Type} :
    DbM eff S E α → Moment → (Nat → Int64) → Nat → Db → Except (SqlError E) (α × Db × Nat)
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
  | .write _ op k, m, ids, i, db =>
    match op.sql.exec db with
    | .error e => .error (.sql e)
    | .ok (res, db') =>
      match op.decode res with
      | .error e => .error (.sql e)
      | .ok v => (k v).runViaSql m ids i db'
  | .bothK _ l r k, m, ids, i, db =>
    match l.runViaSql m ids i db with
    | .error e => .error e
    | .ok (a, db₁, i₁) =>
      match r.runViaSql m ids i₁ db₁ with
      | .error e => .error e
      | .ok (b, db₂, i₂) => (k (a, b)).runViaSql m ids i₂ db₂

/-- Run a read-only `QueryME` purely via `op.sql` + `op.decode` on a raw `Db`. -/
def runQueryViaSql {S E α : Type} (q : QueryME S E α) (m : Moment) (db : Db) :
    Except (SqlError E) α :=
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

end IdMemo

/-- Execute a `DbM` with lazy, retry-memoized `freshId` allocation. Pass the returned `IdMemo` into
any retry attempt (starting again at slot `0`) so the retry observes the exact same IDs. -/
def runMemo {eff : Effect} {Db E α : Type} :
    DbM eff Db E α → Moment → IdMemo → Nat → Db → Except E (α × Db × Nat) × IdMemo
  | .pure a, _, memo, i, db => (.ok (a, db, i), memo)
  | .abort e, _, memo, _, _ => (.error e, memo)
  | .moment k, m, memo, i, db => (k m).runMemo m memo i db
  | .freshIdK _ k, m, memo, i, db =>
    let (id, memo') := memo.take i
    (k id).runMemo m memo' (i + 1) db
  | .read op k, m, memo, i, db => (k (op.eval db)).runMemo m memo i db
  | .write _ op k, m, memo, i, db =>
    let (r, db') := op.eval db
    (k r).runMemo m memo i db'
  | .bothK _ l r k, m, memo, i, db =>
    match l.runMemo m memo i db with
    | (.error e, memo₁) => (.error e, memo₁)
    | (.ok (a, db₁, i₁), memo₁) =>
      match r.runMemo m memo₁ i₁ db₁ with
      | (.error e, memo₂) => (.error e, memo₂)
      | (.ok (b, db₂, i₂), memo₂) => (k (a, b)).runMemo m memo₂ i₂ db₂

end DbM

/-- An indexed write-command interpreter over concrete database `Db`, typed abort error `E`,
and GADT `Cmd : Type → Type`. -/
structure CmdHandlerE (Db E : Type) (Cmd : Type → Type) where
  run : ∀ {R : Type}, Cmd R → TxnME Db E R

abbrev CmdHandler (Db : Type) (Cmd : Type → Type) := CmdHandlerE Db String Cmd

/-- A live typed store over concrete database `Db`, typed abort error `E`, and indexed write
GADT `Cmd : Type → Type`, returning 4-way `Db.Outcome E α` (`ok`/`aborted`/`failed`/`unknown`). -/
structure TypedStoreE (Db E : Type) (Cmd : Type → Type) where
  lifetime : Lifetime := .process
  query : ∀ {α : Type}, QueryME Db E α → Std.Async.Async (Outcome E α)
  exec : ∀ {R : Type}, Cmd R → Std.Async.Async (Outcome E R)

abbrev TypedStore (Db : Type) (Cmd : Type → Type) := TypedStoreE Db String Cmd

/-- Pure deterministic state of a typed-error store (for tests, loopback, and model checking). -/
structure TypedRunnerE (Db E : Type) (Cmd : Type → Type) where
  handler : CmdHandlerE Db E Cmd
  db : Db
  nextId : Int64 := 1

abbrev TypedRunner (Db : Type) (Cmd : Type → Type) := TypedRunnerE Db String Cmd

namespace TypedRunnerE

/-- Execute a read-only `QueryME` against `r.db` at `m`. -/
def runQuery {Db E : Type} {Cmd : Type → Type} {α : Type} (r : TypedRunnerE Db E Cmd) (m : Moment)
    (q : QueryME Db E α) : Outcome E α :=
  match q.runQuery m r.db with
  | .ok a => .ok a
  | .error e => .aborted e

/-- Execute a write `Cmd R` against `r.db` at `m` using lazy `IdMemo` allocation, updating `r.db`
and `r.nextId` on commit and leaving `r.db` untouched on abort. -/
def exec {Db E : Type} {Cmd : Type → Type} {R : Type} (r : TypedRunnerE Db E Cmd) (m : Moment)
    (cmd : Cmd R) : Outcome E R × TypedRunnerE Db E Cmd :=
  let (res, memo) := (r.handler.run cmd).runMemo m { next := r.nextId } 0 r.db
  match res with
  | .ok (a, db', _) => (.ok a, { r with db := db', nextId := memo.next })
  | .error e => (.aborted e, { r with nextId := memo.next })

end TypedRunnerE
namespace TypedRunner

abbrev runQuery := @TypedRunnerE.runQuery
abbrev exec := @TypedRunnerE.exec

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

/-! ### Unique secondary-index conflict helpers (collapse to `false` when no unique index exists) -/

/-- Whether writing `v` into `m` would collide with another row's primary key on any declared
`UNIQUE` secondary index of `t` (matching `Table.clashes` on encoded rows). -/
def clashes (t : TableRef Db K V) (m : TableMap K V) (v : V) : Bool :=
  t.table.clashes (m.entries.map fun kv => t.codec.of.toRow kv.2) (t.codec.of.toRow v)

@[simp] theorem clashes_eq_false_of_no_unique {t : TableRef Db K V}
    (h : t.table.indexes.filter (·.unique) = []) (m : TableMap K V) (v : V) :
    t.clashes m v = false :=
  Table.clashes_eq_false_of_no_unique t.table h _ _

/-- Single-row partial update enforcing `t.clashes` (identical to `TableMap.updateReturning` when
`t` has no unique secondary indexes). -/
def patchMap [BEq K] [LawfulBEq K] (t : TableRef Db K V) (m : TableMap K V) (k : K)
    (sets : SetClause t.codec.of) : Option V × TableMap K V :=
  match m.get k with
  | none => (none, m)
  | some v =>
    let v' := sets.apply v
    if t.clashes m v' then (none, m)
    else (some v', m.upsert k v')

@[simp] theorem patchMap_of_no_unique [BEq K] [LawfulBEq K] {t : TableRef Db K V}
    (h : t.table.indexes.filter (·.unique) = []) (m : TableMap K V) (k : K)
    (sets : SetClause t.codec.of) :
    t.patchMap m k sets = m.updateReturning k sets.apply := by
  unfold patchMap TableMap.updateReturning
  cases m.get k with
  | none => rfl
  | some v => simp [clashes_eq_false_of_no_unique h]

/-- Whether a bulk `UPDATE … WHERE w SET sets` would create a unique secondary-index conflict
in the resulting table state (either with an unchanged row or between two updated rows). -/
def updateWhereClashes (t : TableRef Db K V) (m : TableMap K V)
    (w : WhereClause t.codec.of) (sets : SetClause t.codec.of) : Bool :=
  let (updated, m') := m.updateWhere w.eval sets.apply
  let nextRows := m'.entries.map fun kv => t.codec.of.toRow kv.2
  updated.any fun v => t.table.clashes nextRows (t.codec.of.toRow v)

@[simp] theorem updateWhereClashes_eq_false_of_no_unique {t : TableRef Db K V}
    (h : t.table.indexes.filter (·.unique) = []) (m : TableMap K V)
    (w : WhereClause t.codec.of) (sets : SetClause t.codec.of) :
    t.updateWhereClashes m w sets = false := by
  unfold updateWhereClashes
  simp only [Table.clashes_eq_false_of_no_unique t.table h]
  induction (m.updateWhere w.eval sets.apply).1 with
  | nil => rfl
  | cons _ _ ih => simp [ih]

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

def get {eff : Effect} {E : Type} [BEq K] (t : TableRef Db K V) (k : K) :
    DbM eff Db E (Option V) :=
  .read (t.getOp k) .pure

def containsOp [BEq K] (t : TableRef Db K V) (k : K) : ReadOp Db Bool where
  sql := .get t.table (t.codec.key.encode k)
  decode
    | .row r? => .ok r?.isSome
    | _ => .error s!"expected optional row from {t.name}"
  eval db := (t.getMap db).contains k

def contains {eff : Effect} {E : Type} [BEq K] (t : TableRef Db K V) (k : K) :
    DbM eff Db E Bool :=
  .read (t.containsOp k) .pure

def getManyOp [BEq K] (t : TableRef Db K V) (ks : List K) : ReadOp Db (List V) where
  sql := .scan { table := t.table, where_ := keyInWhere t.codec ks, limit := Scan.limit_max }
  decode res := do
    let vs ← decodeRowList t.codec.of res
    pure (ks.filterMap fun k => vs.find? fun v => t.codec.key.keyOf v == k)
  eval db := (t.getMap db).getMany ks

def getMany {eff : Effect} {E : Type} [BEq K] (t : TableRef Db K V) (ks : List K) :
    DbM eff Db E (List V) :=
  .read (t.getManyOp ks) .pure

def countWhereOp (t : TableRef Db K V) (w : WhereClause t.codec.of) : ReadOp Db Nat where
  sql := .count { table := t.table, where_ := w.sql, limit := 0 }
  decode := decodeCount t.name
  eval db := (t.getMap db).countWhere w.eval

def countWhere {eff : Effect} {E : Type} (t : TableRef Db K V) (w : WhereClause t.codec.of) :
    DbM eff Db E Nat :=
  .read (t.countWhereOp w) .pure

def existsWhereOp (t : TableRef Db K V) (w : WhereClause t.codec.of) : ReadOp Db Bool where
  sql := .exists_ { table := t.table, where_ := w.sql, limit := 1 }
  decode := decodeBool t.name
  eval db := (t.getMap db).existsWhere w.eval

def existsWhere {eff : Effect} {E : Type} (t : TableRef Db K V) (w : WhereClause t.codec.of) :
    DbM eff Db E Bool :=
  .read (t.existsWhereOp w) .pure

def scanWhereOp (t : TableRef Db K V) (w : WhereClause t.codec.of)
    (order : OrderBy t.codec.of := .pk) (limit : Nat := Scan.limit_max) : ReadOp Db (List V) where
  sql := .scan { table := t.table, where_ := w.sql, orderBy := order.specs, limit }
  decode := decodeRowList t.codec.of
  eval db := (t.getMap db).scanInOrder w.eval order.before limit

def scanWhere {eff : Effect} {E : Type} (t : TableRef Db K V) (w : WhereClause t.codec.of)
    (order : OrderBy t.codec.of := .pk) (limit : Nat := Scan.limit_max) :
    DbM eff Db E (List V) :=
  .read (t.scanWhereOp w order limit) .pure

def scanKeysetOp (t : TableRef Db K V) (w : WhereClause t.codec.of)
    (order : OrderBy t.codec.of) (after? : Option (KeysetCursor t.codec.of)) (limit : Nat) :
    ReadOp Db (List V) where
  sql := .scan
    { table := t.table, where_ := w.sql, keyset := after?.map (·.bound),
      orderBy := order.specs, limit }
  decode := decodeRowList t.codec.of
  eval db := (t.getMap db).scanKeyset w.eval order.before after? (fun c v => c.eval v) limit

def scanKeyset {eff : Effect} {E : Type} (t : TableRef Db K V) (w : WhereClause t.codec.of)
    (order : OrderBy t.codec.of) (after? : Option (KeysetCursor t.codec.of)) (limit : Nat) :
    DbM eff Db E (List V) :=
  .read (t.scanKeysetOp w order after? limit) .pure

def forUpdateSkipLockedOp (t : TableRef Db K V) (w : WhereClause t.codec.of)
    (order : OrderBy t.codec.of := .pk) (limit : Nat := Scan.limit_max) : ReadOp Db (List V) where
  sql := .scan
    { table := t.table, where_ := w.sql, orderBy := order.specs, limit,
      forUpdate := true, skipLocked := true }
  decode := decodeRowList t.codec.of
  eval db := (t.getMap db).forUpdateSkipLocked w.eval order.before limit

def forUpdateSkipLocked {E : Type} (t : TableRef Db K V) (w : WhereClause t.codec.of)
    (order : OrderBy t.codec.of := .pk) (limit : Nat := Scan.limit_max) :
    TxnME Db E (List V) :=
  .read (t.forUpdateSkipLockedOp w order limit) .pure

def sumWhereOp (t : TableRef Db K V) (w : WhereClause t.codec.of)
    (col : ColOf t.codec.of Int64) : ReadOp Db Int64 where
  sql := .aggregate { table := t.table, where_ := w.sql, limit := 0 } .sum col.index
  decode
    | .agg (.sum v) => .ok v
    | _ => .error s!"expected SUM aggregate from {t.name}"
  eval db := (t.getMap db).sumWhere w.eval col.get

def sumWhere {eff : Effect} {E : Type} (t : TableRef Db K V) (w : WhereClause t.codec.of)
    (col : ColOf t.codec.of Int64) : DbM eff Db E Int64 :=
  .read (t.sumWhereOp w col) .pure

def minWhereOp (t : TableRef Db K V) (w : WhereClause t.codec.of)
    (col : ColOf t.codec.of Int64) : ReadOp Db (Option Int64) where
  sql := .aggregate { table := t.table, where_ := w.sql, limit := 0 } .min col.index
  decode
    | .agg (.opt v) => .ok v
    | _ => .error s!"expected MIN aggregate from {t.name}"
  eval db := (t.getMap db).minWhere w.eval col.get

def minWhere {eff : Effect} {E : Type} (t : TableRef Db K V) (w : WhereClause t.codec.of)
    (col : ColOf t.codec.of Int64) : DbM eff Db E (Option Int64) :=
  .read (t.minWhereOp w col) .pure

def maxWhereOp (t : TableRef Db K V) (w : WhereClause t.codec.of)
    (col : ColOf t.codec.of Int64) : ReadOp Db (Option Int64) where
  sql := .aggregate { table := t.table, where_ := w.sql, limit := 0 } .max col.index
  decode
    | .agg (.opt v) => .ok v
    | _ => .error s!"expected MAX aggregate from {t.name}"
  eval db := (t.getMap db).maxWhere w.eval col.get

def maxWhere {eff : Effect} {E : Type} (t : TableRef Db K V) (w : WhereClause t.codec.of)
    (col : ColOf t.codec.of Int64) : DbM eff Db E (Option Int64) :=
  .read (t.maxWhereOp w col) .pure

def avgWhereOp (t : TableRef Db K V) (w : WhereClause t.codec.of)
    (col : ColOf t.codec.of Int64) : ReadOp Db (Option (Int64 × Nat)) where
  sql := .aggregate { table := t.table, where_ := w.sql, limit := 0 } .avg col.index
  decode
    | .agg (.avg v) => .ok v
    | _ => .error s!"expected AVG aggregate from {t.name}"
  eval db := (t.getMap db).avgWhere w.eval col.get

def avgWhere {eff : Effect} {E : Type} (t : TableRef Db K V) (w : WhereClause t.codec.of)
    (col : ColOf t.codec.of Int64) : DbM eff Db E (Option (Int64 × Nat)) :=
  .read (t.avgWhereOp w col) .pure

/-! ### Write operations (`WriteOp`) enforcing primary-key & unique secondary-index constraints -/

def insertOp [BEq K] [LawfulBEq K] (t : TableRef Db K V) (v : V) : WriteOp Db Bool where
  sql := .insert t.table (t.codec.of.toRow v)
  decode := decodeBool t.name
  eval db :=
    let m := t.getMap db
    if t.clashes m v then (false, db)
    else
      let (ok, m') := m.insert (t.codec.key.keyOf v) v
      (ok, t.setMap db m')

def insert {E : Type} [BEq K] [LawfulBEq K] (t : TableRef Db K V) (v : V) : TxnME Db E Bool :=
  .write rfl (t.insertOp v) .pure

def upsertOp [BEq K] [LawfulBEq K] (t : TableRef Db K V) (v : V) : WriteOp Db Bool where
  sql := .upsert t.table (t.codec.of.toRow v)
  decode := decodeBool t.name
  eval db :=
    let m := t.getMap db
    if t.clashes m v then (false, db)
    else (true, t.setMap db (m.upsert (t.codec.key.keyOf v) v))

/-- Insert or replace row by PK; returns `false` (no-op) if a declared `UNIQUE` secondary index
would collide with another key. -/
def upsert {E : Type} [BEq K] [LawfulBEq K] (t : TableRef Db K V) (v : V) : TxnME Db E Bool :=
  .write rfl (t.upsertOp v) .pure

def replaceOp [BEq K] [LawfulBEq K] (t : TableRef Db K V) (v : V) : WriteOp Db Bool where
  sql := .update t.table (t.codec.of.toRow v) false
  decode := decodeBool t.name
  eval db :=
    let m := t.getMap db
    if t.clashes m v then (false, db)
    else
      let (ok, m') := m.update (t.codec.key.keyOf v) (fun _ => v)
      (ok, t.setMap db m')

/-- Whole-row `UPDATE t SET … WHERE pk = $1`. -/
def replace {E : Type} [BEq K] [LawfulBEq K] (t : TableRef Db K V) (v : V) : TxnME Db E Bool :=
  .write rfl (t.replaceOp v) .pure

def replaceReturningOp [BEq K] [LawfulBEq K] (t : TableRef Db K V) (v : V) :
    WriteOp Db (Option V) where
  sql := .update t.table (t.codec.of.toRow v) true
  decode := decodeOptRow t.codec.of
  eval db :=
    let m := t.getMap db
    if t.clashes m v then (none, db)
    else
      let (r, m') := m.updateReturning (t.codec.key.keyOf v) (fun _ => v)
      (r, t.setMap db m')

/-- Whole-row `UPDATE t SET … WHERE pk = $1 RETURNING *`. -/
def replaceReturning {E : Type} [BEq K] [LawfulBEq K] (t : TableRef Db K V) (v : V) :
    TxnME Db E (Option V) :=
  .write rfl (t.replaceReturningOp v) .pure

def patchOp [BEq K] [LawfulBEq K] (t : TableRef Db K V) (k : K)
    (sets : SetClause t.codec.of) : WriteOp Db Bool where
  sql := .patch t.table (t.codec.key.encode k) sets.sql false
  decode := decodeBool t.name
  eval db :=
    let (r, m') := t.patchMap (t.getMap db) k sets
    (r.isSome, t.setMap db m')

/-- Partial-column `UPDATE t SET <sets> WHERE pk = $1`. -/
def patch {E : Type} [BEq K] [LawfulBEq K] (t : TableRef Db K V) (k : K)
    (sets : SetClause t.codec.of) : TxnME Db E Bool :=
  .write rfl (t.patchOp k sets) .pure

def patchReturningOp [BEq K] [LawfulBEq K] (t : TableRef Db K V) (k : K)
    (sets : SetClause t.codec.of) : WriteOp Db (Option V) where
  sql := .patch t.table (t.codec.key.encode k) sets.sql true
  decode := decodeOptRow t.codec.of
  eval db :=
    let (r, m') := t.patchMap (t.getMap db) k sets
    (r, t.setMap db m')

/-- Partial-column `UPDATE t SET <sets> WHERE pk = $1 RETURNING *`. -/
def patchReturning {E : Type} [BEq K] [LawfulBEq K] (t : TableRef Db K V) (k : K)
    (sets : SetClause t.codec.of) : TxnME Db E (Option V) :=
  .write rfl (t.patchReturningOp k sets) .pure

/-- Derived SQL-executable read-modify-write for an arbitrary Lean function `f : V → V`: executes
as `SELECT … WHERE pk = $1` followed by whole-row `UPDATE … WHERE pk = $1` (zero opaque closures
in SQL). -/
def modify {E : Type} [BEq K] [LawfulBEq K] (t : TableRef Db K V) (k : K) (f : V → V) :
    TxnME Db E Bool := do
  match ← t.get k with
  | none => pure false
  | some v => t.replace (f v)

/-- Derived SQL-executable read-modify-write returning the updated row (`get` + `replaceReturning`). -/
def modifyReturning {E : Type} [BEq K] [LawfulBEq K] (t : TableRef Db K V) (k : K) (f : V → V) :
    TxnME Db E (Option V) := do
  match ← t.get k with
  | none => pure none
  | some v => t.replaceReturning (f v)

def updateWhereOp (t : TableRef Db K V) (w : WhereClause t.codec.of)
    (sets : SetClause t.codec.of) : WriteOp Db (List V) where
  sql := .updateWhere t.table [] sets.sql true w.sql
  decode res := (decodeRowList t.codec.of res).map fun vs =>
    vs.mergeSort (OrderBy.pk (t := t.codec.of)).before
  eval db :=
    let m := t.getMap db
    if t.updateWhereClashes m w sets then ([], db)
    else
      let (rs, m') := m.updateWhere w.eval sets.apply
      (rs.mergeSort (OrderBy.pk (t := t.codec.of)).before, t.setMap db m')

/-- Bulk `UPDATE t SET <sets> WHERE <w> RETURNING *` (returned rows sorted deterministically by PK). -/
def updateWhere {E : Type} (t : TableRef Db K V) (w : WhereClause t.codec.of)
    (sets : SetClause t.codec.of) : TxnME Db E (List V) :=
  .write rfl (t.updateWhereOp w sets) .pure

abbrev updateWhereReturning {E : Type} (t : TableRef Db K V) (w : WhereClause t.codec.of)
    (sets : SetClause t.codec.of) : TxnME Db E (List V) :=
  t.updateWhere w sets

def updateWhereCountOp (t : TableRef Db K V) (w : WhereClause t.codec.of)
    (sets : SetClause t.codec.of) : WriteOp Db Nat where
  sql := .updateWhere t.table [] sets.sql false w.sql
  decode := decodeCount t.name
  eval db :=
    let m := t.getMap db
    if t.updateWhereClashes m w sets then (0, db)
    else
      let (rs, m') := m.updateWhere w.eval sets.apply
      (rs.length, t.setMap db m')

/-- Bulk `UPDATE t SET <sets> WHERE <w>` returning the number of updated rows. -/
def updateWhereCount {E : Type} (t : TableRef Db K V) (w : WhereClause t.codec.of)
    (sets : SetClause t.codec.of) : TxnME Db E Nat :=
  .write rfl (t.updateWhereCountOp w sets) .pure

def deleteOp [BEq K] (t : TableRef Db K V) (k : K) : WriteOp Db Bool where
  sql := .delete t.table (t.codec.key.encode k) false
  decode := decodeBool t.name
  eval db :=
    let (old, m') := (t.getMap db).deleteReturning k
    (old.isSome, t.setMap db m')

def delete {E : Type} [BEq K] (t : TableRef Db K V) (k : K) : TxnME Db E Bool :=
  .write rfl (t.deleteOp k) .pure

def deleteReturningOp [BEq K] (t : TableRef Db K V) (k : K) : WriteOp Db (Option V) where
  sql := .delete t.table (t.codec.key.encode k) true
  decode := decodeOptRow t.codec.of
  eval db :=
    let (old, m') := (t.getMap db).deleteReturning k
    (old, t.setMap db m')

def deleteReturning {E : Type} [BEq K] (t : TableRef Db K V) (k : K) : TxnME Db E (Option V) :=
  .write rfl (t.deleteReturningOp k) .pure

def deleteWhereOp (t : TableRef Db K V) (w : WhereClause t.codec.of) : WriteOp Db (List V) where
  sql := .deleteWhere t.table [] true w.sql
  decode res := (decodeRowList t.codec.of res).map fun vs =>
    vs.mergeSort (OrderBy.pk (t := t.codec.of)).before
  eval db :=
    let (rs, m') := (t.getMap db).deleteWhere w.eval
    (rs.mergeSort (OrderBy.pk (t := t.codec.of)).before, t.setMap db m')

/-- Bulk `DELETE FROM t WHERE <w> RETURNING *` (returned rows sorted deterministically by PK). -/
def deleteWhere {E : Type} (t : TableRef Db K V) (w : WhereClause t.codec.of) :
    TxnME Db E (List V) :=
  .write rfl (t.deleteWhereOp w) .pure

abbrev deleteWhereReturning {E : Type} (t : TableRef Db K V) (w : WhereClause t.codec.of) :
    TxnME Db E (List V) :=
  t.deleteWhere w

def deleteWhereCountOp (t : TableRef Db K V) (w : WhereClause t.codec.of) : WriteOp Db Nat where
  sql := .deleteWhere t.table [] false w.sql
  decode := decodeCount t.name
  eval db :=
    let (rs, m') := (t.getMap db).deleteWhere w.eval
    (rs.length, t.setMap db m')

/-- Bulk `DELETE FROM t WHERE <w>` returning the number of deleted rows. -/
def deleteWhereCount {E : Type} (t : TableRef Db K V) (w : WhereClause t.codec.of) :
    TxnME Db E Nat :=
  .write rfl (t.deleteWhereCountOp w) .pure


end TableRef

end Lanes.Db
