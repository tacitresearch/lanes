/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Std
public import Lanes.Data.Moment

/-!
Prototype Track 3A database layer: typed finite maps (`TableMap`) with primary-key uniqueness
by construction, lens-based `TableRef` handles with disjoint-table framing, a single
effect-indexed `DbM (.read | .write) Db α` monad with `Moment`, `freshId`, applicative `both`
pipelining, SQL query/DML primitives, weakest precondition `DbM.wp`, and `db_wp` tactic.
-/

@[expose] public section

namespace Lanes.Prototype3A.Db

/-! ## SQL pattern predicates (`LIKE` / `ILIKE` / `IS NULL` / `!=` / `= ANY`) -/

def matchLikeChars : List Char → List Char → Bool
  | [], [] => true
  | '%' :: ps, cs =>
    matchLikeChars ps cs ||
      match cs with
      | [] => false
      | _ :: rest => matchLikeChars ('%' :: ps) rest
  | '_' :: ps, _ :: rest => matchLikeChars ps rest
  | p :: ps, c :: rest => p == c && matchLikeChars ps rest
  | _, _ => false

/-- SQL `LIKE` pattern match (`%` matches any substring, `_` matches any single character). -/
def sqlLike (text pat : String) : Bool :=
  matchLikeChars pat.toList text.toList

/-- Case-insensitive SQL `ILIKE` pattern match. -/
def sqlILike (text pat : String) : Bool :=
  sqlLike text.toLower pat.toLower

namespace Pred

def isNull {V A : Type} (proj : V → Option A) : V → Bool := fun v => (proj v).isNone
def isNotNull {V A : Type} (proj : V → Option A) : V → Bool := fun v => (proj v).isSome
def eq {V A : Type} [BEq A] (proj : V → A) (a : A) : V → Bool := fun v => proj v == a
def ne {V A : Type} [BEq A] (proj : V → A) (a : A) : V → Bool := fun v => proj v != a
def anyOf {V A : Type} [BEq A] (proj : V → A) (vals : List A) : V → Bool :=
  fun v => vals.contains (proj v)
def like {V : Type} (proj : V → String) (pat : String) : V → Bool :=
  fun v => sqlLike (proj v) pat
def ilike {V : Type} (proj : V → String) (pat : String) : V → Bool :=
  fun v => sqlILike (proj v) pat
def andP {V : Type} (p q : V → Bool) : V → Bool := fun v => p v && q v
def orP {V : Type} (p q : V → Bool) : V → Bool := fun v => p v || q v
def notP {V : Type} (p : V → Bool) : V → Bool := fun v => !(p v)

end Pred

/-! ## Typed finite map `TableMap` (unique primary keys by construction) -/

/-- A typed finite map representing one database table with primary key `K` and row `V`.
Primary-key uniqueness (`nodup`) holds by construction. -/
structure TableMap (K V : Type) where
  entries : List (K × V)
  nodup : (entries.map Prod.fst).Nodup

namespace TableMap

variable {K V : Type}

def empty : TableMap K V := ⟨[], List.nodup_nil⟩

instance : EmptyCollection (TableMap K V) := ⟨empty⟩
instance : Inhabited (TableMap K V) := ⟨empty⟩

def size (m : TableMap K V) : Nat := m.entries.length
def rows (m : TableMap K V) : List V := m.entries.map Prod.snd

def get [BEq K] (m : TableMap K V) (k : K) : Option V :=
  (m.entries.find? (fun kv => kv.1 == k)).map Prod.snd

def contains [BEq K] (m : TableMap K V) (k : K) : Bool :=
  (m.get k).isSome

theorem nodup_filter {l : List (K × V)} (h : (l.map Prod.fst).Nodup)
    (p : K × V → Bool) : ((l.filter p).map Prod.fst).Nodup :=
  h.sublist (List.filter_sublist.map Prod.fst)

def delete [BEq K] (m : TableMap K V) (k : K) : TableMap K V where
  entries := m.entries.filter (fun kv => !(kv.1 == k))
  nodup := nodup_filter m.nodup _

def deleteReturning [BEq K] (m : TableMap K V) (k : K) : Option V × TableMap K V :=
  (m.get k, m.delete k)

theorem not_mem_delete_keys [BEq K] [LawfulBEq K] (m : TableMap K V) (k : K) :
    k ∉ (m.delete k).entries.map Prod.fst := by
  intro hmem
  rcases List.mem_map.mp hmem with ⟨⟨k', v⟩, hfilt, rfl⟩
  simp [delete] at hfilt

def upsert [BEq K] [LawfulBEq K] (m : TableMap K V) (k : K) (v : V) : TableMap K V where
  entries := (k, v) :: (m.delete k).entries
  nodup := by
    simp only [List.map_cons, List.nodup_cons]
    exact ⟨not_mem_delete_keys m k, (m.delete k).nodup⟩

/-- `INSERT ... ON CONFLICT DO NOTHING`: inserts when absent and returns whether a row was added. -/
def insert [BEq K] [LawfulBEq K] (m : TableMap K V) (k : K) (v : V) : Bool × TableMap K V :=
  if m.contains k then (false, m) else (true, m.upsert k v)

/-- `UPDATE ... WHERE pk = $1 RETURNING *`. -/
def updateReturning [BEq K] [LawfulBEq K] (m : TableMap K V) (k : K) (f : V → V) :
    Option V × TableMap K V :=
  match m.get k with
  | none => (none, m)
  | some v =>
    let v' := f v
    (some v', m.upsert k v')

def update [BEq K] [LawfulBEq K] (m : TableMap K V) (k : K) (f : V → V) : Bool × TableMap K V :=
  let (r, m') := m.updateReturning k f
  (r.isSome, m')

theorem map_fst_updateEntries (l : List (K × V)) (p : V → Bool) (f : V → V) :
    (l.map fun kv => if p kv.2 then (kv.1, f kv.2) else kv).map Prod.fst = l.map Prod.fst := by
  induction l with
  | nil => rfl
  | cons kv rest ih =>
    simp only [List.map_cons]
    split <;> simp [ih]

/-- Bulk `UPDATE ... WHERE p RETURNING *` (partial-column or full-row update). -/
def updateWhere (m : TableMap K V) (p : V → Bool) (f : V → V) : List V × TableMap K V :=
  let updated := (m.entries.filter (fun kv => p kv.2)).map (fun kv => f kv.2)
  let entries' := m.entries.map fun kv => if p kv.2 then (kv.1, f kv.2) else kv
  (updated, ⟨entries', (map_fst_updateEntries m.entries p f) ▸ m.nodup⟩)

/-- Bulk `DELETE ... WHERE p RETURNING *`. -/
def deleteWhere (m : TableMap K V) (p : V → Bool) : List V × TableMap K V :=
  let removed := (m.entries.filter (fun kv => p kv.2)).map Prod.snd
  let kept : TableMap K V := ⟨m.entries.filter (fun kv => !(p kv.2)), nodup_filter m.nodup _⟩
  (removed, kept)

def countWhere (m : TableMap K V) (p : V → Bool) : Nat :=
  (m.entries.filter (fun kv => p kv.2)).length

def existsWhere (m : TableMap K V) (p : V → Bool) : Bool :=
  m.entries.any (fun kv => p kv.2)

def filter (m : TableMap K V) (p : V → Bool) : List V :=
  (m.entries.filter (fun kv => p kv.2)).map Prod.snd

/-- `SELECT ... WHERE proj = ANY($1::type[])`. -/
def whereIn {A : Type} [BEq A] (m : TableMap K V) (proj : V → A) (vals : List A) : List V :=
  m.filter (Pred.anyOf proj vals)

/-- `SELECT ... WHERE p ORDER BY cmp LIMIT limit` (ordering decoupled from `IN` / `= ANY`). -/
def scanInOrder (m : TableMap K V) (p : V → Bool) (cmp : V → V → Bool) (limit : Nat) : List V :=
  ((m.filter p).mergeSort cmp).take limit

/-- Tuple keyset pagination: `SELECT ... WHERE p AND (after? → past cursor) ORDER BY cmp LIMIT limit`. -/
def scanKeyset {C : Type} (m : TableMap K V) (p : V → Bool) (cmp : V → V → Bool)
    (after? : Option C) (past : C → V → Bool) (limit : Nat) : List V :=
  let pred v := p v && match after? with | none => true | some c => past c v
  m.scanInOrder pred cmp limit

/-- `SELECT ... WHERE p ORDER BY cmp LIMIT limit FOR UPDATE SKIP LOCKED`. -/
def forUpdateSkipLocked (m : TableMap K V) (p : V → Bool) (cmp : V → V → Bool)
    (limit : Nat) : List V :=
  m.scanInOrder p cmp limit

def sumWhere (m : TableMap K V) (p : V → Bool) (f : V → Int64) : Int64 :=
  (m.filter p).foldl (fun acc v => acc + f v) 0

def minWhere (m : TableMap K V) (p : V → Bool) (f : V → Int64) : Option Int64 :=
  (m.filter p).foldl (fun acc v =>
    let x := f v
    match acc with
    | none => some x
    | some cur => some (if x < cur then x else cur)) none

def maxWhere (m : TableMap K V) (p : V → Bool) (f : V → Int64) : Option Int64 :=
  (m.filter p).foldl (fun acc v =>
    let x := f v
    match acc with
    | none => some x
    | some cur => some (if cur < x then x else cur)) none

/-- Exact rational aggregate (`(sum, count)`), avoiding floating-point nondeterminism. -/
def avgWhere (m : TableMap K V) (p : V → Bool) (f : V → Int64) : Option (Int64 × Nat) :=
  let xs := m.filter p
  if xs.isEmpty then none
  else some (xs.foldl (fun acc v => acc + f v) 0, xs.length)

/-! ### `@[simp]` and relational lemmas for `TableMap` -/

theorem find?_eq_some_iff_mem [BEq K] [LawfulBEq K] {l : List (K × V)}
    (hnd : (l.map Prod.fst).Nodup) {k : K} {v : V} :
    (l.find? (fun kv => kv.1 == k)).map Prod.snd = some v ↔ (k, v) ∈ l := by
  induction l with
  | nil => simp
  | cons kv rest ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    rcases kv with ⟨k', v'⟩
    simp only [List.find?_cons]
    by_cases hk : k' = k
    · subst hk
      simp only [beq_self_eq_true, Option.map_some, Option.some.injEq, List.mem_cons,
        Prod.mk.injEq, true_and]
      constructor
      · intro h; exact Or.inl h.symm
      · intro h
        rcases h with rfl | hmem
        · rfl
        · exfalso; exact hnd.1 (List.mem_map.mpr ⟨(k', v), hmem, rfl⟩)
    · have hne : (k' == k) = false := beq_eq_false_iff_ne.mpr hk
      simp only [hne, List.mem_cons, Prod.mk.injEq, Ne.symm hk, false_and, false_or]
      exact ih hnd.2

theorem get_some_iff_mem [BEq K] [LawfulBEq K] (m : TableMap K V) (k : K) (v : V) :
    m.get k = some v ↔ (k, v) ∈ m.entries :=
  find?_eq_some_iff_mem m.nodup

@[simp] theorem get_empty [BEq K] (k : K) : (TableMap.empty : TableMap K V).get k = none := rfl
@[simp] theorem contains_empty [BEq K] (k : K) : (TableMap.empty : TableMap K V).contains k = false := rfl
@[simp] theorem countWhere_empty (p : V → Bool) : (TableMap.empty : TableMap K V).countWhere p = 0 := rfl
@[simp] theorem existsWhere_empty (p : V → Bool) : (TableMap.empty : TableMap K V).existsWhere p = false := rfl

theorem contains_eq_isSome [BEq K] (m : TableMap K V) (k : K) :
    m.contains k = (m.get k).isSome := rfl

theorem contains_iff_exists_get [BEq K] (m : TableMap K V) (k : K) :
    m.contains k = true ↔ ∃ v, m.get k = some v := by
  simp [contains, Option.isSome_iff_exists]

theorem get_eq_of_eq_mem [BEq K] [LawfulBEq K] {m₁ m₂ : TableMap K V} {k : K}
    (h : ∀ v, (k, v) ∈ m₁.entries ↔ (k, v) ∈ m₂.entries) : m₁.get k = m₂.get k := by
  cases hg : m₁.get k with
  | none =>
    cases hg2 : m₂.get k with
    | none => rfl
    | some v =>
      have := (h v).mpr ((get_some_iff_mem m₂ k v).mp hg2)
      have := (get_some_iff_mem m₁ k v).mpr this
      rw [hg] at this; cases this
  | some v =>
    have := (h v).mp ((get_some_iff_mem m₁ k v).mp hg)
    exact ((get_some_iff_mem m₂ k v).mpr this).symm

@[simp] theorem get_delete [BEq K] [LawfulBEq K] (m : TableMap K V) (k k' : K) :
    (m.delete k).get k' = if k' == k then none else m.get k' := by
  by_cases hk : k' = k
  · subst hk
    simp only [beq_self_eq_true, ↓reduceIte]
    cases hg : (m.delete k').get k' with
    | none => rfl
    | some v =>
      have hmem := (get_some_iff_mem (m.delete k') k' v).mp hg
      simp [delete] at hmem
  · have hne : (k' == k) = false := beq_eq_false_iff_ne.mpr hk
    simp only [hne, Bool.false_eq_true, ↓reduceIte]
    apply get_eq_of_eq_mem
    intro v
    simp [delete, hk]

@[simp] theorem contains_delete [BEq K] [LawfulBEq K] (m : TableMap K V) (k k' : K) :
    (m.delete k).contains k' = (k' != k && m.contains k') := by
  simp only [contains, get_delete, bne]
  cases k' == k <;> simp

@[simp] theorem get_deleteReturning_fst [BEq K] (m : TableMap K V) (k : K) :
    (m.deleteReturning k).1 = m.get k := rfl

@[simp] theorem get_deleteReturning_snd [BEq K] [LawfulBEq K] (m : TableMap K V) (k k' : K) :
    (m.deleteReturning k).2.get k' = if k' == k then none else m.get k' :=
  get_delete m k k'

@[simp] theorem contains_deleteReturning_snd [BEq K] [LawfulBEq K] (m : TableMap K V) (k k' : K) :
    (m.deleteReturning k).2.contains k' = (k' != k && m.contains k') :=
  contains_delete m k k'

@[simp] theorem get_upsert [BEq K] [LawfulBEq K] (m : TableMap K V) (k k' : K) (v : V) :
    (m.upsert k v).get k' = if k' == k then some v else m.get k' := by
  by_cases hk : k' = k
  · subst hk
    simp only [beq_self_eq_true, ↓reduceIte]
    exact (get_some_iff_mem (m.upsert k' v) k' v).mpr (by simp [upsert])
  · have hne : (k' == k) = false := beq_eq_false_iff_ne.mpr hk
    simp only [hne, Bool.false_eq_true, ↓reduceIte]
    apply get_eq_of_eq_mem
    intro v'
    simp [upsert, delete, hk]

@[simp] theorem contains_upsert [BEq K] [LawfulBEq K] (m : TableMap K V) (k k' : K) (v : V) :
    (m.upsert k v).contains k' = (k' == k || m.contains k') := by
  simp only [contains, get_upsert]
  cases k' == k <;> simp

@[simp] theorem get_insert_snd [BEq K] [LawfulBEq K] (m : TableMap K V) (k k' : K) (v : V) :
    (m.insert k v).2.get k' =
      if m.contains k then m.get k' else if k' == k then some v else m.get k' := by
  unfold insert
  cases hc : m.contains k <;> simp

@[simp] theorem contains_insert_snd [BEq K] [LawfulBEq K] (m : TableMap K V) (k k' : K) (v : V) :
    (m.insert k v).2.contains k' = (k' == k || m.contains k') := by
  unfold insert
  cases hc : m.contains k with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, contains_upsert]
  | true =>
    simp only [↓reduceIte]
    by_cases hk : k' = k
    · subst hk; simpa [contains] using hc
    · simp [beq_eq_false_iff_ne.mpr hk]

@[simp] theorem get_updateReturning_snd [BEq K] [LawfulBEq K] (m : TableMap K V) (k k' : K)
    (f : V → V) :
    (m.updateReturning k f).2.get k' = if k' == k then (m.get k).map f else m.get k' := by
  unfold updateReturning
  cases hg : m.get k with
  | none =>
    by_cases hk : k' = k
    · subst hk; simp [hg]
    · simp [beq_eq_false_iff_ne.mpr hk]
  | some v =>
    simp

@[simp] theorem contains_updateReturning_snd [BEq K] [LawfulBEq K] (m : TableMap K V) (k k' : K)
    (f : V → V) :
    (m.updateReturning k f).2.contains k' = m.contains k' := by
  simp only [contains, get_updateReturning_snd]
  by_cases hk : k' = k
  · subst hk; simp
  · simp [beq_eq_false_iff_ne.mpr hk]

@[simp] theorem get_deleteWhere_snd [BEq K] [LawfulBEq K] (m : TableMap K V) (p : V → Bool) (k : K) :
    (m.deleteWhere p).2.get k = (m.get k).bind fun v => if p v then none else some v := by
  cases hg : m.get k with
  | none =>
    simp only [Option.bind_none]
    cases hg2 : (m.deleteWhere p).2.get k with
    | none => rfl
    | some v =>
      have hmem := (get_some_iff_mem (m.deleteWhere p).2 k v).mp hg2
      simp only [deleteWhere, List.mem_filter] at hmem
      have := (get_some_iff_mem m k v).mpr hmem.1
      rw [hg] at this; cases this
  | some v =>
    simp only [Option.bind_some]
    have hmem := (get_some_iff_mem m k v).mp hg
    by_cases hp : p v = true
    · simp only [hp, ↓reduceIte]
      cases hg2 : (m.deleteWhere p).2.get k with
      | none => rfl
      | some v' =>
        have hmem' := (get_some_iff_mem (m.deleteWhere p).2 k v').mp hg2
        simp only [deleteWhere, List.mem_filter, Bool.not_eq_true'] at hmem'
        have hv : v' = v := by
          have := (get_some_iff_mem m k v').mpr hmem'.1
          rw [hg] at this; exact (Option.some.inj this).symm
        subst hv
        rw [hp] at hmem'; cases hmem'.2
    · simp only [hp]
      have hpf : p v = false := Bool.eq_false_iff.mpr hp
      exact (get_some_iff_mem (m.deleteWhere p).2 k v).mpr
        (by simp [deleteWhere, hmem, hpf])

@[simp] theorem get_updateWhere_snd [BEq K] [LawfulBEq K] (m : TableMap K V) (p : V → Bool)
    (f : V → V) (k : K) :
    (m.updateWhere p f).2.get k = (m.get k).map fun v => if p v then f v else v := by
  cases hg : m.get k with
  | none =>
    simp only [Option.map_none]
    cases hg2 : (m.updateWhere p f).2.get k with
    | none => rfl
    | some v' =>
      have hmem := (get_some_iff_mem (m.updateWhere p f).2 k v').mp hg2
      simp only [updateWhere, List.mem_map] at hmem
      rcases hmem with ⟨⟨k₀, v₀⟩, hm₀, heq⟩
      by_cases hp0 : p v₀ = true
      · simp only [hp0, ↓reduceIte, Prod.mk.injEq] at heq
        rcases heq with ⟨hk0, _⟩
        subst hk0
        have := (get_some_iff_mem m k₀ v₀).mpr hm₀; rw [hg] at this; cases this
      · have hpf : p v₀ = false := Bool.eq_false_iff.mpr hp0
        simp only [hpf, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at heq
        rcases heq with ⟨hk0, _⟩
        subst hk0
        have := (get_some_iff_mem m k₀ v₀).mpr hm₀; rw [hg] at this; cases this
  | some v =>
    simp only [Option.map_some]
    have hmem := (get_some_iff_mem m k v).mp hg
    apply (get_some_iff_mem (m.updateWhere p f).2 k _).mpr
    simp only [updateWhere, List.mem_map]
    refine ⟨(k, v), hmem, ?_⟩
    split <;> rfl

@[simp] theorem contains_updateWhere_snd [BEq K] [LawfulBEq K] (m : TableMap K V) (p : V → Bool)
    (f : V → V) (k : K) :
    (m.updateWhere p f).2.contains k = m.contains k := by
  simp [contains, get_updateWhere_snd]

theorem existsWhere_iff [BEq K] [LawfulBEq K] (m : TableMap K V) (p : V → Bool) :
    m.existsWhere p = true ↔ ∃ k v, m.get k = some v ∧ p v = true := by
  simp only [existsWhere, List.any_eq_true, Prod.exists, get_some_iff_mem]

theorem get_insert_mem [BEq K] [LawfulBEq K] {m : TableMap K V} {k k' : K} {v r : V}
    (h : (m.insert k v).2.get k' = some r) : (k' = k ∧ r = v) ∨ m.get k' = some r := by
  rw [get_insert_snd] at h
  cases hc : m.contains k
  · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
    by_cases hk : k' = k
    · subst hk; simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at h
      exact Or.inl ⟨rfl, h.symm⟩
    · simp only [beq_eq_false_iff_ne.mpr hk, Bool.false_eq_true, ↓reduceIte] at h
      exact Or.inr h
  · simp only [hc, ↓reduceIte] at h; exact Or.inr h

theorem get_deleteReturning_mem [BEq K] [LawfulBEq K] {m : TableMap K V} {k k' : K} {r : V}
    (h : (m.deleteReturning k).2.get k' = some r) : m.get k' = some r := by
  rw [get_deleteReturning_snd] at h
  by_cases hk : k' = k
  · subst hk; simp at h
  · simpa [beq_eq_false_iff_ne.mpr hk] using h

theorem get_deleteWhere_mem [BEq K] [LawfulBEq K] {m : TableMap K V} {p : V → Bool} {k : K} {r : V}
    (h : (m.deleteWhere p).2.get k = some r) : m.get k = some r ∧ p r = false := by
  rw [get_deleteWhere_snd] at h
  cases hg : m.get k with
  | none => simp [hg] at h
  | some v =>
    simp only [hg, Option.bind_some] at h
    cases hp : p v
    · simp only [hp, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
      subst h; exact ⟨rfl, hp⟩
    · simp only [hp, ↓reduceIte] at h; cases h

/-! ### Cardinality (`countWhere`) monotonicity & bound lemmas -/

theorem length_filter_filter_le {α : Type} (l : List α) (p q : α → Bool) :
    ((l.filter q).filter p).length ≤ (l.filter p).length := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    simp only [List.filter_cons]
    cases hq : q a <;> cases hp : p a <;> simp_all <;> omega

theorem countWhere_delete_le [BEq K] (m : TableMap K V) (k : K) (p : V → Bool) :
    (m.delete k).countWhere p ≤ m.countWhere p :=
  length_filter_filter_le m.entries _ _

theorem countWhere_deleteReturning_le [BEq K] (m : TableMap K V) (k : K) (p : V → Bool) :
    (m.deleteReturning k).2.countWhere p ≤ m.countWhere p :=
  countWhere_delete_le m k p

theorem countWhere_deleteWhere_le (m : TableMap K V) (q p : V → Bool) :
    (m.deleteWhere q).2.countWhere p ≤ m.countWhere p :=
  length_filter_filter_le m.entries _ _

theorem countWhere_upsert_le [BEq K] [LawfulBEq K] (m : TableMap K V) (k : K) (v : V)
    (p : V → Bool) :
    (m.upsert k v).countWhere p ≤ m.countWhere p + if p v then 1 else 0 := by
  have hdel := countWhere_delete_le m k p
  simp only [countWhere, upsert, List.filter_cons] at hdel ⊢
  cases hp : p v <;> simp_all <;> omega

theorem countWhere_insert_le [BEq K] [LawfulBEq K] (m : TableMap K V) (k : K) (v : V)
    (p : V → Bool) :
    (m.insert k v).2.countWhere p ≤ m.countWhere p + if p v then 1 else 0 := by
  unfold insert
  cases m.contains k with
  | true => simp
  | false => exact countWhere_upsert_le m k v p

private theorem length_filter_delete_lt [BEq K] [LawfulBEq K] (l : List (K × V))
    (k : K) (v : V) (p : V → Bool) (hmem : (k, v) ∈ l) (hpv : p v = true) :
    ((l.filter (fun x => !(x.1 == k))).filter (fun x => p x.2)).length + 1 ≤
      (l.filter (fun x => p x.2)).length := by
  induction l with
  | nil => cases hmem
  | cons kv rest ih =>
    rcases List.mem_cons.mp hmem with rfl | hm
    · simp only [List.filter_cons, beq_self_eq_true, Bool.not_true, Bool.false_eq_true,
        ↓reduceIte, hpv, List.length_cons]
      have := length_filter_filter_le rest (fun x => p x.2) (fun x => !(x.1 == k))
      omega
    · have hih := ih hm
      simp only [List.filter_cons] at hih ⊢
      cases hq : (kv.1 == k) <;> cases hp : p kv.2 <;> simp_all <;> omega

theorem countWhere_updateReturning_le [BEq K] [LawfulBEq K] (m : TableMap K V) (k : K)
    (f : V → V) (p : V → Bool) (hpres : ∀ v, p (f v) = true → p v = true) :
    (m.updateReturning k f).2.countWhere p ≤ m.countWhere p := by
  unfold updateReturning
  cases hg : m.get k with
  | none => exact Nat.le_refl _
  | some v =>
    dsimp only
    cases hpf : p (f v) with
    | false =>
      have := countWhere_upsert_le m k (f v) p
      simpa [hpf] using this
    | true =>
      have hpv : p v = true := hpres v hpf
      have hmem : (k, v) ∈ m.entries := (get_some_iff_mem m k v).mp hg
      have hlt := length_filter_delete_lt m.entries k v p hmem hpv
      simp only [countWhere, upsert, delete, List.filter_cons, hpf]
      exact hlt

end TableMap

/-! ## Concrete `TableRef` (Lens) & disjoint-table framing -/

/-- Lens from a concrete application `Db` structure to one typed `TableMap K V` field.
`lanes_data schema` generates one `TableRef` per table with definitional `rfl` laws. -/
structure TableRef (Db K V : Type) where
  name : String
  getMap : Db → TableMap K V
  setMap : Db → TableMap K V → Db
  get_set : ∀ db m, getMap (setMap db m) = m
  set_get : ∀ db, setMap db (getMap db) = db
  set_set : ∀ db m₁ m₂, setMap (setMap db m₁) m₂ = setMap db m₂

attribute [simp] TableRef.get_set TableRef.set_get TableRef.set_set

namespace TableRef

/-- Two table lenses address disjoint fields of `Db`. -/
def Disjoint {Db K₁ V₁ K₂ V₂ : Type}
    (t₁ : TableRef Db K₁ V₁) (t₂ : TableRef Db K₂ V₂) : Prop :=
  ∀ db m, t₁.getMap (t₂.setMap db m) = t₁.getMap db

theorem get_set_other {Db K₁ V₁ K₂ V₂ : Type}
    {t₁ : TableRef Db K₁ V₁} {t₂ : TableRef Db K₂ V₂}
    (hd : Disjoint t₁ t₂) (db : Db) (m : TableMap K₂ V₂) :
    t₁.getMap (t₂.setMap db m) = t₁.getMap db :=
  hd db m

end TableRef

/-! ## SQL plan metadata (for runtime SQL codegen, pipelining, and `Db.Live` footprints) -/

/-- Declarative SQL descriptor carried by primitive `DbM` steps; ignored by `wp`. -/
inductive SqlPlan where
  | selectByKey (table : String)
  | selectWhere (table : String) (tag : String) (limit : Option Nat) (skipLocked : Bool := false)
  | selectKeyset (table : String) (tag : String) (limit : Nat)
  | countWhere (table : String) (tag : String)
  | existsWhere (table : String) (tag : String)
  | aggregate (table : String) (fn : String) (tag : String)
  | insert (table : String)
  | upsert (table : String)
  | updateByKey (table : String) (returning : Bool)
  | updateWhere (table : String) (tag : String) (returning : Bool)
  | deleteByKey (table : String) (returning : Bool)
  | deleteWhere (table : String) (tag : String) (returning : Bool)
  deriving DecidableEq, Repr

/-! ## Single effect-indexed database monad `DbM (.read | .write) Db α` -/

inductive Effect where
  | read
  | write
  deriving DecidableEq, Repr

/-- Single effect-indexed monad for both read-only `Query` (`Effect.read`) and
`SERIALIZABLE` `Txn` (`Effect.write`). `freshId` and `write` carry `eff = .write` so they are
statically excluded from `Query`, while `eff` and `Db` stay parameters for effortless structural
induction. -/
inductive DbM (eff : Effect) (Db : Type) : Type → Type 1 where
  | pure {α} : α → DbM eff Db α
  | abort {α} : String → DbM eff Db α
  | moment {α} : (Moment → DbM eff Db α) → DbM eff Db α
  | freshId {α} (hw : eff = .write) : (Int64 → DbM eff Db α) → DbM eff Db α
  | read {α β} (plan : SqlPlan) (eval : Db → β) (k : β → DbM eff Db α) : DbM eff Db α
  | write {α β} (hw : eff = .write) (plan : SqlPlan) (eval : Db → β × Db)
      (k : β → DbM eff Db α) : DbM eff Db α
  | both {α β γ} (left : DbM eff Db β) (right : DbM eff Db γ)
      (k : β × γ → DbM eff Db α) : DbM eff Db α

abbrev Query (Db α : Type) := DbM .read Db α
abbrev Txn (Db α : Type) := DbM .write Db α

namespace DbM

def bind {eff : Effect} {Db α β : Type} : DbM eff Db α → (α → DbM eff Db β) → DbM eff Db β
  | .pure a, f => f a
  | .abort why, _ => .abort why
  | .moment k, f => .moment fun m => bind (k m) f
  | .freshId hw k, f => .freshId hw fun id => bind (k id) f
  | .read plan eval k, f => .read plan eval fun r => bind (k r) f
  | .write hw plan eval k, f => .write hw plan eval fun r => bind (k r) f
  | .both l r k, f => .both l r fun ab => bind (k ab) f

instance {eff : Effect} {Db : Type} : Monad (DbM eff Db) where
  pure := DbM.pure
  bind := DbM.bind

theorem bind_eq {eff : Effect} {Db α β : Type} (t : DbM eff Db α) (f : α → DbM eff Db β) :
    (t >>= f) = t.bind f := rfl

theorem pure_eq {eff : Effect} {Db α : Type} (a : α) :
    (Pure.pure a : DbM eff Db α) = DbM.pure a := rfl

/-- Embed a read-only `Query` into a read-write `Txn`. -/
def liftQuery {Db α : Type} : Query Db α → Txn Db α
  | .pure a => .pure a
  | .abort why => .abort why
  | .moment k => .moment fun m => liftQuery (k m)
  | .freshId hw _ => nomatch hw
  | .read plan eval k => .read plan eval fun r => liftQuery (k r)
  | .write hw _ _ _ => nomatch hw
  | .both l r k => .both (liftQuery l) (liftQuery r) fun ab => liftQuery (k ab)

/-- Read the current `Moment` (wall time and trace seed) in either `Query` or `Txn`. -/
def getMoment {eff : Effect} {Db : Type} : DbM eff Db Moment :=
  .moment .pure

/-- Wall time in Unix seconds as `Int64`, available in both `Query` and `Txn`. -/
def now {eff : Effect} {Db : Type} : DbM eff Db Int64 :=
  .moment fun m => .pure (Int64.ofNat (m.now_ms / 1000))

/-- Wall time in Unix milliseconds, available in both `Query` and `Txn`. -/
def nowMs {eff : Effect} {Db : Type} : DbM eff Db Nat :=
  .moment fun m => .pure m.now_ms

/-- Allocate a fresh `Int64` identifier inside a write transaction (lazy + retry-memoized at
runtime; universally quantified in `wp`). -/
def freshId' {Db : Type} : Txn Db Int64 :=
  .freshId rfl .pure

/-- Applicative pipelining: runs `left` and `right` sequentially in Lean semantics, and pipelines
them in 1 RTT via PostgreSQL extended-query protocol at runtime. -/
def both' {eff : Effect} {Db α β : Type} (left : DbM eff Db α) (right : DbM eff Db β) :
    DbM eff Db (α × β) :=
  .both left right .pure

/-! ### Deterministic semantics (`run`) & weakest precondition (`wp`) -/

/-- Run a `DbM` deterministically given a `Moment`, an `Int64` id stream `ids`, and an initial `db`.
Returns `(result, nextDb, nextIdIndex)` on commit. -/
def run {eff : Effect} {Db α : Type} :
    DbM eff Db α → Moment → (Nat → Int64) → Nat → Db → Except String (α × Db × Nat)
  | .pure a, _, _, i, db => .ok (a, db, i)
  | .abort why, _, _, _, _ => .error why
  | .moment k, m, ids, i, db => (k m).run m ids i db
  | .freshId _ k, m, ids, i, db => (k (ids i)).run m ids (i + 1) db
  | .read _ eval k, m, ids, i, db => (k (eval db)).run m ids i db
  | .write _ _ eval k, m, ids, i, db =>
    let (r, db') := eval db
    (k r).run m ids i db'
  | .both l r k, m, ids, i, db =>
    match l.run m ids i db with
    | .error e => .error e
    | .ok (a, db₁, i₁) =>
      match r.run m ids i₁ db₁ with
      | .error e => .error e
      | .ok (b, db₂, i₂) => (k (a, b)).run m ids i₂ db₂

/-- Run a read-only `Query` (needs no id stream and returns only the answer). -/
def runQuery {Db α : Type} (q : Query Db α) (m : Moment) (db : Db) : Except String α :=
  (q.run m (fun _ => 0) 0 db).map (·.1)

/-- Weakest precondition: every committed run of `t` at `m` from `db` (for every fresh-id stream)
satisfies `post a db'`. -/
def wp {eff : Effect} {Db α : Type} :
    DbM eff Db α → (α → Db → Prop) → Moment → Db → Prop
  | .pure a, post, _, db => post a db
  | .abort _, _, _, _ => True
  | .moment k, post, m, db => (k m).wp post m db
  | .freshId _ k, post, m, db => ∀ id : Int64, (k id).wp post m db
  | .read _ eval k, post, m, db => (k (eval db)).wp post m db
  | .write _ _ eval k, post, m, db =>
    let (r, db') := eval db
    (k r).wp post m db'
  | .both l r k, post, m, db =>
    l.wp (fun a db₁ => r.wp (fun b db₂ => (k (a, b)).wp post m db₂) m db₁) m db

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
  | freshId _ k ih =>
    intro ids i a' db' i' hrun
    exact ih (ids i) post db (hwp (ids i)) ids (i + 1) a' db' i' hrun
  | read _ eval k ih =>
    intro ids i a' db' i' hrun
    exact ih (eval db) post db hwp ids i a' db' i' hrun
  | write _ _ eval k ih =>
    intro ids i a' db' i' hrun
    exact ih (eval db).1 post (eval db).2 hwp ids i a' db' i' hrun
  | both l r k ihl ihr ihk =>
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

/-- Every read-only `Query` leaves `db` completely unchanged. -/
theorem query_run_db_eq {Db α : Type} (q : Query Db α) (m : Moment) (ids : Nat → Int64)
    (i : Nat) (db : Db) {a : α} {db' : Db} {i' : Nat}
    (h : q.run m ids i db = .ok (a, db', i')) : db' = db := by
  induction q generalizing i db db' i' with
  | pure x =>
    simp only [run, Except.ok.injEq, Prod.mk.injEq] at h
    exact h.2.1.symm
  | abort _ => cases h
  | moment k ih => exact ih m i db h
  | freshId hw _ => cases hw
  | read _ eval k ih => exact ih (eval db) i db h
  | write hw _ _ _ => cases hw
  | both l r k ihl ihr ihk =>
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

theorem wp_mono {eff : Effect} {Db α : Type} {t : DbM eff Db α} {P Q : α → Db → Prop}
    {m : Moment} {db : Db} (h : t.wp P m db) (himpl : ∀ a db', P a db' → Q a db') :
    t.wp Q m db := by
  induction t generalizing db with
  | pure a => exact himpl a db h
  | abort _ => trivial
  | moment k ih => exact ih m h himpl
  | freshId _ k ih => intro id; exact ih id (h id) himpl
  | read _ eval k ih => exact ih (eval db) h himpl
  | write _ _ eval k ih => exact ih (eval db).1 h himpl
  | both l r k ihl ihr ihk =>
    exact ihl h fun a db₁ h₁ =>
      ihr h₁ fun b db₂ h₂ =>
        ihk (a, b) h₂ himpl

/-- Every `Query` preserves every invariant `P : Db → Prop` trivially. -/
theorem query_wp_const {Db α : Type} (q : Query Db α) (P : Db → Prop) (m : Moment) (db : Db)
    (hp : P db) : q.wp (fun _ db' => P db') m db := by
  induction q generalizing db with
  | pure _ => exact hp
  | abort _ => trivial
  | moment k ih => exact ih m db hp
  | freshId hw _ => cases hw
  | read _ eval k ih => exact ih (eval db) db hp
  | write hw _ _ _ => cases hw
  | both l r k ihl ihr ihk =>
    simp only [wp]
    exact wp_mono (ihl db hp) fun a db₁ h₁ =>
      wp_mono (ihr db₁ h₁) fun b db₂ h₂ =>
        ihk (a, b) db₂ h₂

/-! ### `wp` rewrite lemmas -/

@[simp] theorem wp_pure {eff : Effect} {Db α : Type} (a : α) (post : α → Db → Prop) (m : Moment)
    (db : Db) : (DbM.pure (eff := eff) a).wp post m db ↔ post a db := .rfl

@[simp] theorem wp_abort {eff : Effect} {Db α : Type} (why : String) (post : α → Db → Prop)
    (m : Moment) (db : Db) : (DbM.abort (eff := eff) (α := α) why).wp post m db ↔ True := .rfl

@[simp] theorem wp_moment {eff : Effect} {Db α : Type} (k : Moment → DbM eff Db α)
    (post : α → Db → Prop) (m : Moment) (db : Db) :
    (DbM.moment k).wp post m db ↔ (k m).wp post m db := .rfl

@[simp] theorem wp_freshId {eff : Effect} {Db α : Type} (hw : eff = .write)
    (k : Int64 → DbM eff Db α) (post : α → Db → Prop) (m : Moment) (db : Db) :
    (DbM.freshId hw k).wp post m db ↔ ∀ id : Int64, (k id).wp post m db := .rfl

@[simp] theorem wp_read {eff : Effect} {Db α β : Type} (plan : SqlPlan) (eval : Db → β)
    (k : β → DbM eff Db α) (post : α → Db → Prop) (m : Moment) (db : Db) :
    (DbM.read plan eval k).wp post m db ↔ (k (eval db)).wp post m db := .rfl

@[simp] theorem wp_write {eff : Effect} {Db α β : Type} (hw : eff = .write) (plan : SqlPlan)
    (eval : Db → β × Db) (k : β → DbM eff Db α) (post : α → Db → Prop) (m : Moment) (db : Db) :
    (DbM.write hw plan eval k).wp post m db ↔ (k (eval db).1).wp post m (eval db).2 := .rfl

@[simp] theorem wp_both {eff : Effect} {Db α β γ : Type} (l : DbM eff Db β) (r : DbM eff Db γ)
    (k : β × γ → DbM eff Db α) (post : α → Db → Prop) (m : Moment) (db : Db) :
    (DbM.both l r k).wp post m db ↔
      l.wp (fun a db₁ => r.wp (fun b db₂ => (k (a, b)).wp post m db₂) m db₁) m db := .rfl

theorem wp_bind {eff : Effect} {Db α β : Type} (t : DbM eff Db α) (f : α → DbM eff Db β)
    (post : β → Db → Prop) (m : Moment) (db : Db) :
    (t.bind f).wp post m db ↔ t.wp (fun a db' => (f a).wp post m db') m db := by
  induction t generalizing db with
  | pure a => rfl
  | abort _ => rfl
  | moment k ih => exact ih m f db
  | freshId _ k ih =>
    simp only [bind, wp]
    exact forall_congr' fun id => ih id f db
  | read _ eval k ih => exact ih (eval db) f db
  | write _ _ eval k ih => exact ih (eval db).1 f (eval db).2
  | both l r k ihl ihr ihk =>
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

theorem wp_liftQuery {Db α : Type} (q : Query Db α) (post : α → Db → Prop)
    (m : Moment) (db : Db) :
    (liftQuery q).wp post m db ↔ q.wp post m db := by
  induction q generalizing db with
  | pure a => rfl
  | abort _ => rfl
  | moment k ih => exact ih m post db
  | freshId hw _ => cases hw
  | read _ eval k ih => exact ih (eval db) post db
  | write hw _ _ _ => cases hw
  | both l r k ihl ihr ihk =>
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

theorem wp_freshId' {Db : Type} (post : Int64 → Db → Prop) (m : Moment) (db : Db) :
    (freshId' (Db := Db)).wp post m db ↔ ∀ id : Int64, post id db := .rfl

theorem wp_both' {eff : Effect} {Db α β : Type} (l : DbM eff Db α) (r : DbM eff Db β)
    (post : α × β → Db → Prop) (m : Moment) (db : Db) :
    (both' l r).wp post m db ↔
      l.wp (fun a db₁ => r.wp (fun b db₂ => post (a, b) db₂) m db₁) m db := .rfl

/-! ### Invariant preservation for `DbM`, `Query`, and indexed write GADTs `Cmd` -/

/-- A `DbM` preserves `I` when every committed run from an `I`-satisfying `db` ends in one. -/
def Preserves {eff : Effect} {Db α : Type} (t : DbM eff Db α) (I : Db → Prop) : Prop :=
  ∀ m db, I db → t.wp (fun _ db' => I db') m db

/-- Soundness of `Preserves` with respect to `DbM.run` over all fresh-id streams. -/
theorem Preserves.run_ok {eff : Effect} {Db α : Type} {t : DbM eff Db α} {I : Db → Prop}
    (hp : t.Preserves I) {m : Moment} {ids : Nat → Int64} {i : Nat} {db : Db}
    (hdb : I db) {a : α} {db' : Db} {i' : Nat} (hrun : t.run m ids i db = .ok (a, db', i')) :
    I db' :=
  wp_sound t (fun _ db' => I db') m db (hp m db hdb) ids i a db' i' hrun

/-- **Every read-only `Query` preserves every invariant `I` trivially.** -/
theorem Query.preserves_all {Db α : Type} (q : Query Db α) (I : Db → Prop) : q.Preserves I :=
  fun m db hdb => query_wp_const q I m db hdb

/-- Every write command in an indexed GADT `Cmd : Type → Type` preserves `I`. -/
def CmdPreserves {Db : Type} {Cmd : Type → Type}
    (runCmd : ∀ {R}, Cmd R → Txn Db R) (I : Db → Prop) : Prop :=
  ∀ {R} (c : Cmd R), (runCmd c).Preserves I

end DbM

/-! ## Typed `TableRef` operations in `DbM` -/

namespace TableRef

variable {Db K V : Type}

def get {eff : Effect} [BEq K] (t : TableRef Db K V) (k : K) : DbM eff Db (Option V) :=
  .read (.selectByKey t.name) (fun db => (t.getMap db).get k) .pure

def contains {eff : Effect} [BEq K] (t : TableRef Db K V) (k : K) : DbM eff Db Bool :=
  .read (.selectByKey t.name) (fun db => (t.getMap db).contains k) .pure

def countWhere {eff : Effect} (t : TableRef Db K V) (p : V → Bool) (tag : String := "where") :
    DbM eff Db Nat :=
  .read (.countWhere t.name tag) (fun db => (t.getMap db).countWhere p) .pure

def existsWhere {eff : Effect} (t : TableRef Db K V) (p : V → Bool) (tag : String := "where") :
    DbM eff Db Bool :=
  .read (.existsWhere t.name tag) (fun db => (t.getMap db).existsWhere p) .pure

def filter {eff : Effect} (t : TableRef Db K V) (p : V → Bool) (tag : String := "where") :
    DbM eff Db (List V) :=
  .read (.selectWhere t.name tag none) (fun db => (t.getMap db).filter p) .pure

def whereIn {eff : Effect} {A : Type} [BEq A] (t : TableRef Db K V) (proj : V → A)
    (vals : List A) (tag : String := "any") : DbM eff Db (List V) :=
  .read (.selectWhere t.name tag none) (fun db => (t.getMap db).whereIn proj vals) .pure

def scanInOrder {eff : Effect} (t : TableRef Db K V) (p : V → Bool) (cmp : V → V → Bool)
    (limit : Nat) (tag : String := "order") : DbM eff Db (List V) :=
  .read (.selectWhere t.name tag (some limit)) (fun db => (t.getMap db).scanInOrder p cmp limit) .pure

def scanKeyset {eff : Effect} {C : Type} (t : TableRef Db K V) (p : V → Bool)
    (cmp : V → V → Bool) (after? : Option C) (past : C → V → Bool) (limit : Nat)
    (tag : String := "keyset") : DbM eff Db (List V) :=
  .read (.selectKeyset t.name tag limit)
    (fun db => (t.getMap db).scanKeyset p cmp after? past limit) .pure

def forUpdateSkipLocked (t : TableRef Db K V) (p : V → Bool) (cmp : V → V → Bool)
    (limit : Nat) (tag : String := "skip_locked") : Txn Db (List V) :=
  .read (.selectWhere t.name tag (some limit) true)
    (fun db => (t.getMap db).forUpdateSkipLocked p cmp limit) .pure

def sumWhere {eff : Effect} (t : TableRef Db K V) (p : V → Bool) (f : V → Int64)
    (tag : String := "sum") : DbM eff Db Int64 :=
  .read (.aggregate t.name "SUM" tag) (fun db => (t.getMap db).sumWhere p f) .pure

def minWhere {eff : Effect} (t : TableRef Db K V) (p : V → Bool) (f : V → Int64)
    (tag : String := "min") : DbM eff Db (Option Int64) :=
  .read (.aggregate t.name "MIN" tag) (fun db => (t.getMap db).minWhere p f) .pure

def maxWhere {eff : Effect} (t : TableRef Db K V) (p : V → Bool) (f : V → Int64)
    (tag : String := "max") : DbM eff Db (Option Int64) :=
  .read (.aggregate t.name "MAX" tag) (fun db => (t.getMap db).maxWhere p f) .pure

def avgWhere {eff : Effect} (t : TableRef Db K V) (p : V → Bool) (f : V → Int64)
    (tag : String := "avg") : DbM eff Db (Option (Int64 × Nat)) :=
  .read (.aggregate t.name "AVG" tag) (fun db => (t.getMap db).avgWhere p f) .pure

def insert [BEq K] [LawfulBEq K] (t : TableRef Db K V) (k : K) (v : V) : Txn Db Bool :=
  .write rfl (.insert t.name)
    (fun db =>
      let (ok, m') := (t.getMap db).insert k v
      (ok, t.setMap db m')) .pure

def upsert [BEq K] [LawfulBEq K] (t : TableRef Db K V) (k : K) (v : V) : Txn Db Unit :=
  .write rfl (.upsert t.name)
    (fun db => ((), t.setMap db ((t.getMap db).upsert k v))) .pure

def update [BEq K] [LawfulBEq K] (t : TableRef Db K V) (k : K) (f : V → V) : Txn Db Bool :=
  .write rfl (.updateByKey t.name false)
    (fun db =>
      let (ok, m') := (t.getMap db).update k f
      (ok, t.setMap db m')) .pure

def updateReturning [BEq K] [LawfulBEq K] (t : TableRef Db K V) (k : K) (f : V → V) :
    Txn Db (Option V) :=
  .write rfl (.updateByKey t.name true)
    (fun db =>
      let (r, m') := (t.getMap db).updateReturning k f
      (r, t.setMap db m')) .pure

def updateWhere (t : TableRef Db K V) (p : V → Bool) (f : V → V) (tag : String := "where") :
    Txn Db (List V) :=
  .write rfl (.updateWhere t.name tag true)
    (fun db =>
      let (rs, m') := (t.getMap db).updateWhere p f
      (rs, t.setMap db m')) .pure

def delete [BEq K] (t : TableRef Db K V) (k : K) : Txn Db Bool :=
  .write rfl (.deleteByKey t.name false)
    (fun db =>
      let (old, m') := (t.getMap db).deleteReturning k
      (old.isSome, t.setMap db m')) .pure

def deleteReturning [BEq K] (t : TableRef Db K V) (k : K) : Txn Db (Option V) :=
  .write rfl (.deleteByKey t.name true)
    (fun db =>
      let (old, m') := (t.getMap db).deleteReturning k
      (old, t.setMap db m')) .pure

def deleteWhere (t : TableRef Db K V) (p : V → Bool) (tag : String := "where") :
    Txn Db (List V) :=
  .write rfl (.deleteWhere t.name tag true)
    (fun db =>
      let (rs, m') := (t.getMap db).deleteWhere p
      (rs, t.setMap db m')) .pure

/-! ### `wp` lemmas for `TableRef` operations -/

theorem wp_get {eff : Effect} [BEq K] (t : TableRef Db K V) (k : K)
    (post : Option V → Db → Prop) (m : Moment) (db : Db) :
    (t.get (eff := eff) k).wp post m db ↔ post ((t.getMap db).get k) db := .rfl

theorem wp_contains {eff : Effect} [BEq K] (t : TableRef Db K V) (k : K)
    (post : Bool → Db → Prop) (m : Moment) (db : Db) :
    (t.contains (eff := eff) k).wp post m db ↔ post ((t.getMap db).contains k) db := .rfl

theorem wp_countWhere {eff : Effect} (t : TableRef Db K V) (p : V → Bool) (tag : String)
    (post : Nat → Db → Prop) (m : Moment) (db : Db) :
    (t.countWhere (eff := eff) p tag).wp post m db ↔ post ((t.getMap db).countWhere p) db := .rfl

theorem wp_existsWhere {eff : Effect} (t : TableRef Db K V) (p : V → Bool) (tag : String)
    (post : Bool → Db → Prop) (m : Moment) (db : Db) :
    (t.existsWhere (eff := eff) p tag).wp post m db ↔ post ((t.getMap db).existsWhere p) db := .rfl

theorem wp_filter {eff : Effect} (t : TableRef Db K V) (p : V → Bool) (tag : String)
    (post : List V → Db → Prop) (m : Moment) (db : Db) :
    (t.filter (eff := eff) p tag).wp post m db ↔ post ((t.getMap db).filter p) db := .rfl

theorem wp_insert [BEq K] [LawfulBEq K] (t : TableRef Db K V) (k : K) (v : V)
    (post : Bool → Db → Prop) (m : Moment) (db : Db) :
    (t.insert k v).wp post m db ↔
      post ((t.getMap db).insert k v).1 (t.setMap db ((t.getMap db).insert k v).2) := .rfl

theorem wp_upsert [BEq K] [LawfulBEq K] (t : TableRef Db K V) (k : K) (v : V)
    (post : Unit → Db → Prop) (m : Moment) (db : Db) :
    (t.upsert k v).wp post m db ↔ post () (t.setMap db ((t.getMap db).upsert k v)) := .rfl

theorem wp_update [BEq K] [LawfulBEq K] (t : TableRef Db K V) (k : K) (f : V → V)
    (post : Bool → Db → Prop) (m : Moment) (db : Db) :
    (t.update k f).wp post m db ↔
      post ((t.getMap db).update k f).1 (t.setMap db ((t.getMap db).update k f).2) := .rfl

theorem wp_updateReturning [BEq K] [LawfulBEq K] (t : TableRef Db K V) (k : K) (f : V → V)
    (post : Option V → Db → Prop) (m : Moment) (db : Db) :
    (t.updateReturning k f).wp post m db ↔
      post ((t.getMap db).updateReturning k f).1
        (t.setMap db ((t.getMap db).updateReturning k f).2) := .rfl

theorem wp_updateWhere (t : TableRef Db K V) (p : V → Bool) (f : V → V) (tag : String)
    (post : List V → Db → Prop) (m : Moment) (db : Db) :
    (t.updateWhere p f tag).wp post m db ↔
      post ((t.getMap db).updateWhere p f).1
        (t.setMap db ((t.getMap db).updateWhere p f).2) := .rfl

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

theorem wp_deleteWhere (t : TableRef Db K V) (p : V → Bool) (tag : String)
    (post : List V → Db → Prop) (m : Moment) (db : Db) :
    (t.deleteWhere p tag).wp post m db ↔
      post ((t.getMap db).deleteWhere p).1
        (t.setMap db ((t.getMap db).deleteWhere p).2) := .rfl

end TableRef

/-! ## `db_wp` tactic: collapses `DbM.wp` of a `do`-block directly to `TableMap` goals -/

syntax (name := dbWp) "db_wp" (" [" Lean.Parser.Tactic.simpLemma,* "]")? : tactic

macro_rules
  | `(tactic| db_wp [$defs,*]) => `(tactic|
      simp only [$defs,*, DbM.bind_eq, DbM.pure_eq,
        DbM.wp_pure, DbM.wp_abort, DbM.wp_moment, DbM.wp_freshId, DbM.wp_read, DbM.wp_write,
        DbM.wp_both, DbM.wp_bind, DbM.wp_map, DbM.wp_seq, DbM.wp_seqLeft, DbM.wp_ite,
        DbM.wp_liftQuery, DbM.wp_getMoment, DbM.wp_now, DbM.wp_nowMs, DbM.wp_freshId',
        DbM.wp_both',
        TableRef.wp_get, TableRef.wp_contains, TableRef.wp_countWhere, TableRef.wp_existsWhere,
        TableRef.wp_filter, TableRef.wp_insert, TableRef.wp_upsert, TableRef.wp_update,
        TableRef.wp_updateReturning, TableRef.wp_updateWhere, TableRef.wp_delete,
        TableRef.wp_deleteReturning, TableRef.wp_deleteWhere,
        implies_true, and_true, true_and])
  | `(tactic| db_wp) => `(tactic| db_wp [DbM.bind_eq])

end Lanes.Prototype3A.Db
