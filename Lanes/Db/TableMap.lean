/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Std

/-!
Production typed finite-map table model (`TableMap K V`) with primary-key uniqueness by
construction, SQL `LIKE` / `ILIKE` pattern matchers, relational query/DML operations,
cardinality monotonicity lemmas, and lens-based `TableRef Db K V` handles with disjoint-table
framing.
-/

@[expose] public section

namespace Lanes.Db

/-! ## SQL pattern predicates (`LIKE` / `ILIKE`) -/

/-- Polynomial-time (`O(|pat| * |text|)`) DP matcher for SQL `LIKE` (`%` and `_` wildcards),
avoiding exponential backtracking on repeated `%` patterns. -/
private def matchLikeChars (pat text : List Char) : Bool := Id.run do
  let p := pat.toArray
  let m := p.size
  let mut dp := Array.replicate (m + 1) false
  dp := dp.setIfInBounds 0 true
  for j in [:m] do
    if dp.getD j false && p.getD j '\x00' == '%' then
      dp := dp.setIfInBounds (j + 1) true
  for c in text do
    let mut next := Array.replicate (m + 1) false
    for j in [:m] do
      let pj := p.getD j '\x00'
      let matched :=
        if pj == '%' then next.getD j false || dp.getD (j + 1) false
        else if pj == '_' || pj == c then dp.getD j false
        else false
      if matched then
        next := next.setIfInBounds (j + 1) true
    dp := next
  return dp.getD m false

/-- SQL `LIKE` pattern match (`%` matches any substring, `_` matches any single character). -/
@[no_expose] def sqlLike (text pat : String) : Bool :=
  matchLikeChars pat.toList text.toList

/-- Case-insensitive SQL `ILIKE` pattern match. -/
def sqlILike (text pat : String) : Bool :=
  sqlLike text.toLower pat.toLower

/-! ## Typed finite map `TableMap` (unique primary keys by construction) -/

/-- A typed finite map representing one database table with primary key `K` and row `V`.
Primary-key uniqueness (`nodup`) holds by construction. -/
structure TableMap (K V : Type) where
  entries : List (K × V)
  nodup : (entries.map Prod.fst).Nodup

def fitsInt64 (n : Int) : Bool := decide (-(2 ^ 63) ≤ n) && decide (n < 2 ^ 63)

namespace TableMap

variable {K V : Type}

@[ext] theorem ext {m₁ m₂ : TableMap K V} (h : m₁.entries = m₂.entries) : m₁ = m₂ := by
  cases m₁; cases m₂; simp_all

instance [DecidableEq K] [DecidableEq V] : DecidableEq (TableMap K V) :=
  fun a b =>
    if h : a.entries = b.entries then isTrue (ext h)
    else isFalse fun heq => h (congrArg entries heq)

instance [Repr K] [Repr V] : Repr (TableMap K V) where
  reprPrec m p := Repr.addAppParen ("TableMap " ++ reprArg m.entries) p

instance [Hashable K] [Hashable V] : Hashable (TableMap K V) where
  hash m := hash m.entries

def empty : TableMap K V := ⟨[], List.nodup_nil⟩

instance : EmptyCollection (TableMap K V) := ⟨empty⟩
instance : Inhabited (TableMap K V) := ⟨empty⟩

def size (m : TableMap K V) : Nat := m.entries.length
def keys (m : TableMap K V) : List K := m.entries.map Prod.fst
def rows (m : TableMap K V) : List V := m.entries.map Prod.snd

def get [BEq K] (m : TableMap K V) (k : K) : Option V :=
  (m.entries.find? (fun kv => kv.1 == k)).map Prod.snd

def contains [BEq K] (m : TableMap K V) (k : K) : Bool :=
  (m.get k).isSome

def getMany [BEq K] (m : TableMap K V) (ks : List K) : List V :=
  ks.filterMap m.get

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

/-- Build a `TableMap` from key-value pairs; later entries overwrite earlier ones of the same key. -/
def ofList [BEq K] [LawfulBEq K] (kvs : List (K × V)) : TableMap K V :=
  kvs.foldl (fun acc kv => acc.upsert kv.1 kv.2) empty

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

/-- `SELECT ... WHERE p ORDER BY cmp LIMIT limit` (ordering decoupled from `IN` / `= ANY`). -/
def scanInOrder (m : TableMap K V) (p : V → Bool) (cmp : V → V → Bool) (limit : Nat) : List V :=
  ((m.filter p).mergeSort cmp).take limit

/-- Tuple keyset pagination: `SELECT ... WHERE p AND (after? → past cursor) ORDER BY cmp LIMIT limit`. -/
def scanKeyset {C : Type} (m : TableMap K V) (p : V → Bool) (cmp : V → V → Bool)
    (after? : Option C) (past : C → V → Bool) (limit : Nat) : List V :=
  let pred v := p v && match after? with | none => true | some c => past c v
  m.scanInOrder pred cmp limit

def sumWhere (m : TableMap K V) (p : V → Bool) (f : V → Int64) : Int64 :=
  (m.filter p).foldl (fun acc v => acc + f v) 0

/-- The sum in `Int`, which PostgreSQL and SQLite compute before refusing one past `Int64`. -/
def sumExact (m : TableMap K V) (p : V → Bool) (f : V → Int64) : Int :=
  (m.filter p).foldl (fun acc v => acc + (f v).toInt) 0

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

/-- Increment the count for `g` in an association list of distinct keys, or append `(g, 1)`. -/
def bumpGroupCount {G : Type} [BEq G] (g : G) : List (G × Nat) → List (G × Nat)
  | [] => [(g, 1)]
  | (k, n) :: rest => if k == g then (k, n + 1) :: rest else (k, n) :: bumpGroupCount g rest

/-- Aggregate counts per distinct value in a list. -/
def groupCountsOf {G : Type} [BEq G] (xs : List G) : List (G × Nat) :=
  xs.foldl (fun acc x => bumpGroupCount x acc) []

/-- `SELECT g, COUNT(*) FROM m WHERE p GROUP BY g ORDER BY cmp LIMIT limit`. -/
def countBy {G : Type} [BEq G] (m : TableMap K V) (p : V → Bool) (f : V → G)
    (cmp : (G × Nat) → (G × Nat) → Bool) (limit : Nat) : List (G × Nat) :=
  ((groupCountsOf ((m.filter p).map f)).mergeSort cmp).take limit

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
@[simp] theorem size_empty : (TableMap.empty : TableMap K V).size = 0 := rfl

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

@[simp] theorem isSome_deleteReturning_fst [BEq K] (m : TableMap K V) (k : K) :
    (m.deleteReturning k).1.isSome = m.contains k := rfl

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

@[simp] theorem get_update_snd [BEq K] [LawfulBEq K] (m : TableMap K V) (k k' : K) (f : V → V) :
    (m.update k f).2.get k' = if k' == k then (m.get k).map f else m.get k' :=
  get_updateReturning_snd m k k' f

@[simp] theorem contains_update_snd [BEq K] [LawfulBEq K] (m : TableMap K V) (k k' : K) (f : V → V) :
    (m.update k f).2.contains k' = m.contains k' :=
  contains_updateReturning_snd m k k' f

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

theorem get_updateWhere_mem [BEq K] [LawfulBEq K] {m : TableMap K V} {p : V → Bool}
    {f : V → V} {k : K} {r : V} (h : (m.updateWhere p f).2.get k = some r) :
    ∃ v, m.get k = some v ∧ r = if p v then f v else v := by
  rw [get_updateWhere_snd] at h
  cases hg : m.get k with
  | none => simp [hg] at h
  | some v =>
    simp only [hg, Option.map_some, Option.some.injEq] at h
    exact ⟨v, rfl, h.symm⟩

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

theorem countWhere_update_le [BEq K] [LawfulBEq K] (m : TableMap K V) (k : K)
    (f : V → V) (p : V → Bool) (hpres : ∀ v, p (f v) = true → p v = true) :
    (m.update k f).2.countWhere p ≤ m.countWhere p :=
  countWhere_updateReturning_le m k f p hpres

private theorem length_filter_map_update_le (l : List (K × V)) (q : V → Bool) (f : V → V)
    (p : V → Bool) (hpres : ∀ v, q v = true → p (f v) = true → p v = true) :
    ((l.map fun kv => if q kv.2 then (kv.1, f kv.2) else kv).filter (fun kv => p kv.2)).length ≤
      (l.filter (fun kv => p kv.2)).length := by
  induction l with
  | nil => simp
  | cons kv rest ih =>
    simp only [List.map_cons]
    cases hq : q kv.2 with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, List.filter_cons]
      cases hp : p kv.2 <;> simp_all <;> omega
    | true =>
      simp only [↓reduceIte, List.filter_cons]
      cases hpf : p (f kv.2) with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        cases hp : p kv.2 <;> simp_all <;> omega
      | true =>
        have hpv := hpres kv.2 hq hpf
        simp only [↓reduceIte, hpv, List.length_cons]
        omega

theorem countWhere_updateWhere_le (m : TableMap K V) (q : V → Bool) (f : V → V)
    (p : V → Bool) (hpres : ∀ v, q v = true → p (f v) = true → p v = true) :
    (m.updateWhere q f).2.countWhere p ≤ m.countWhere p :=
  length_filter_map_update_le m.entries q f p hpres

private theorem nodup_int_window_length_le (lo : Int) :
    ∀ (n : Nat) (l : List Int), l.Nodup → (∀ x ∈ l, lo ≤ x ∧ x < lo + n) → l.length ≤ n
  | 0, l, _, hbound => by
    cases l with
    | nil => exact Nat.le_refl 0
    | cons x _ =>
      have := hbound x List.mem_cons_self
      omega
  | n + 1, l, hnd, hbound => by
    by_cases hmem : (lo + n) ∈ l
    · have hnd' : (l.erase (lo + n)).Nodup := hnd.erase _
      have hbound' : ∀ x ∈ l.erase (lo + n), lo ≤ x ∧ x < lo + n := by
        intro x hx
        have hxl : x ∈ l := List.mem_of_mem_erase hx
        have hne : x ≠ lo + n := by
          intro heq
          subst heq
          exact (List.Nodup.not_mem_erase hnd) hx
        have hb := hbound x hxl
        omega
      have hih := nodup_int_window_length_le lo n (l.erase (lo + n)) hnd' hbound'
      have hlen : (l.erase (lo + n)).length = l.length - 1 := List.length_erase_of_mem hmem
      have hpos : 0 < l.length := List.length_pos_of_mem hmem
      omega
    · have hbound' : ∀ x ∈ l, lo ≤ x ∧ x < lo + n := by
        intro x hx
        have hne : x ≠ lo + n := fun heq => hmem (heq ▸ hx)
        have hb := hbound x hx
        omega
      have hih := nodup_int_window_length_le lo n l hnd hbound'
      omega

/-- A `TableMap` whose keys inject into an integer window `[lo, lo + n)` has at most `n` rows. -/
theorem size_le_of_key_window (m : TableMap K V) (f : K → Int)
    (hinj : ∀ a b, f a = f b → a = b) (lo : Int) (n : Nat)
    (hbound : ∀ kv ∈ m.entries, lo ≤ f kv.1 ∧ f kv.1 < lo + n) :
    m.size ≤ n := by
  have hnd : ((m.entries.map Prod.fst).map f).Nodup :=
    m.nodup.map f fun _ _ hne heq => hne (hinj _ _ heq)
  have hlen : ((m.entries.map Prod.fst).map f).length = m.size := by
    simp [size]
  rw [← hlen]
  apply nodup_int_window_length_le lo n _ hnd
  intro x hx
  rcases List.mem_map.mp hx with ⟨k, hk, rfl⟩
  rcases List.mem_map.mp hk with ⟨kv, hkv, rfl⟩
  exact hbound kv hkv

/-! ## Decidable table-wide predicates for invariants and model checking -/

/-- Every row value in the table satisfies `P`. -/
def Every (P : V → Prop) (m : TableMap K V) : Prop :=
  ∀ kv ∈ m.entries, P kv.2

instance decidableEvery (P : V → Prop) [DecidablePred P] : DecidablePred (Every (K := K) P) :=
  fun m => inferInstanceAs (Decidable (∀ kv ∈ m.entries, P kv.2))

/-- Every `(key, row)` entry in the table satisfies `P`. -/
def EveryEntry (P : K → V → Prop) (m : TableMap K V) : Prop :=
  ∀ kv ∈ m.entries, P kv.1 kv.2

instance decidableEveryEntry (P : K → V → Prop) [∀ k v, Decidable (P k v)] :
    DecidablePred (EveryEntry P) :=
  fun m => inferInstanceAs (Decidable (∀ kv ∈ m.entries, P kv.1 kv.2))

@[simp] theorem every_empty (P : V → Prop) : (empty : TableMap K V).Every P :=
  fun _ h => nomatch h

theorem every_delete [BEq K] {P : V → Prop} {m : TableMap K V} (h : m.Every P) (k : K) :
    (m.delete k).Every P := fun kv hmem => by
  simp only [delete, List.mem_filter] at hmem
  exact h kv hmem.1

theorem every_upsert [BEq K] [LawfulBEq K] {P : V → Prop} {m : TableMap K V}
    (h : m.Every P) {k : K} {v : V} (hv : P v) :
    (m.upsert k v).Every P := fun kv hmem => by
  simp only [upsert, List.mem_cons] at hmem
  rcases hmem with rfl | hrest
  · exact hv
  · exact every_delete h k kv hrest

/-- An `insert` keeps `P` of every row when the row it may add has it: a row already under `k`
is kept as it was. -/
theorem every_insert [BEq K] [LawfulBEq K] {P : V → Prop} {m : TableMap K V}
    (h : m.Every P) (k : K) {v : V} (hv : P v) :
    (m.insert k v).2.Every P := by
  unfold insert
  split
  · exact h
  · exact every_upsert h hv

theorem every_of_get [BEq K] [LawfulBEq K] {P : V → Prop} {m : TableMap K V}
    (h : ∀ k v, m.get k = some v → P v) : m.Every P := fun ⟨k, v⟩ hmem =>
  h k v ((get_some_iff_mem m k v).mpr hmem)

theorem get_of_every [BEq K] [LawfulBEq K] {P : V → Prop} {m : TableMap K V}
    (h : m.Every P) {k : K} {v : V} (hg : m.get k = some v) : P v :=
  h (k, v) ((get_some_iff_mem m k v).mp hg)

theorem every_iff_get [BEq K] [LawfulBEq K] (P : V → Prop) (m : TableMap K V) :
    m.Every P ↔ ∀ k v, m.get k = some v → P v :=
  ⟨fun h _ _ hg => get_of_every h hg, every_of_get⟩

theorem everyEntry_iff_get [BEq K] [LawfulBEq K] (P : K → V → Prop) (m : TableMap K V) :
    m.EveryEntry P ↔ ∀ k v, m.get k = some v → P k v :=
  ⟨fun h k v hg => h (k, v) ((get_some_iff_mem m k v).mp hg),
   fun h ⟨k, v⟩ hmem => h k v ((get_some_iff_mem m k v).mpr hmem)⟩

/-! ### Read-congruence lemmas over `get` and `filter` -/

theorem getMany_eq_of_get_eq [BEq K] {m₁ m₂ : TableMap K V} {ks : List K}
    (h : ∀ k ∈ ks, m₁.get k = m₂.get k) : m₁.getMany ks = m₂.getMany ks := by
  unfold getMany
  induction ks with
  | nil => rfl
  | cons k rest ih =>
    simp only [List.filterMap_cons, h k List.mem_cons_self]
    cases m₂.get k <;> simp [ih fun x hx => h x (List.mem_cons_of_mem _ hx)]

theorem countWhere_eq_length_filter (m : TableMap K V) (p : V → Bool) :
    m.countWhere p = (m.filter p).length := by
  simp [countWhere, filter]

/-- No more rows pass a filter than are stored. -/
theorem countWhere_le_size (m : TableMap K V) (p : V → Bool) : m.countWhere p ≤ m.size := by
  rw [countWhere_eq_length_filter]
  simpa [filter, size] using List.length_filter_le _ m.entries

/-- Counting every row counts the rows stored. -/
@[simp] theorem countWhere_true (m : TableMap K V) : m.countWhere (fun _ => true) = m.size := by
  simp [countWhere, size]

/-- Deleting a stored key removes a row. -/
theorem size_delete_lt [BEq K] [LawfulBEq K] {m : TableMap K V} {k : K}
    (h : m.contains k = true) : (m.delete k).size < m.size := by
  obtain ⟨v, hv⟩ := (contains_iff_exists_get m k).mp h
  exact List.length_filter_lt_length_iff_exists.mpr
    ⟨(k, v), (get_some_iff_mem m k v).mp hv, by simp⟩

/-- An upsert adds at most one row. -/
theorem size_upsert_le [BEq K] [LawfulBEq K] (m : TableMap K V) (k : K) (v : V) :
    (m.upsert k v).size ≤ m.size + 1 := by
  simpa [upsert, size, delete] using List.length_filter_le _ m.entries

/-- An upsert under a key the table holds adds no row. -/
theorem size_upsert_of_contains [BEq K] [LawfulBEq K] {m : TableMap K V} {k : K}
    (h : m.contains k = true) (v : V) : (m.upsert k v).size ≤ m.size := by
  have hlt := size_delete_lt h
  have : (m.upsert k v).size = (m.delete k).size + 1 := by
    simp [upsert, size]
  omega

theorem existsWhere_eq_not_isEmpty_filter (m : TableMap K V) (p : V → Bool) :
    m.existsWhere p = !(m.filter p).isEmpty := by
  unfold existsWhere filter
  induction m.entries with
  | nil => rfl
  | cons kv rest ih =>
    simp only [List.any_cons, List.filter_cons]
    cases p kv.2 <;> simp [ih]

theorem countWhere_eq_of_filter_eq {m₁ m₂ : TableMap K V} {p : V → Bool}
    (h : m₁.filter p = m₂.filter p) : m₁.countWhere p = m₂.countWhere p := by
  rw [countWhere_eq_length_filter, countWhere_eq_length_filter, h]

theorem existsWhere_eq_of_filter_eq {m₁ m₂ : TableMap K V} {p : V → Bool}
    (h : m₁.filter p = m₂.filter p) : m₁.existsWhere p = m₂.existsWhere p := by
  rw [existsWhere_eq_not_isEmpty_filter, existsWhere_eq_not_isEmpty_filter, h]

/-- A scan in order returns the rows that pass its filter, as many as its limit allows. -/
theorem length_scanInOrder (m : TableMap K V) (p : V → Bool) (cmp : V → V → Bool) (limit : Nat) :
    (m.scanInOrder p cmp limit).length = min limit (m.countWhere p) := by
  simp [scanInOrder, List.length_take, List.length_mergeSort, countWhere_eq_length_filter]

theorem scanInOrder_eq_of_filter_eq {m₁ m₂ : TableMap K V} {p : V → Bool}
    (cmp : V → V → Bool) (limit : Nat) (h : m₁.filter p = m₂.filter p) :
    m₁.scanInOrder p cmp limit = m₂.scanInOrder p cmp limit := by
  simp [scanInOrder, h]

theorem scanKeyset_eq_of_filter_eq {C : Type} {m₁ m₂ : TableMap K V} {p : V → Bool}
    (cmp : V → V → Bool) (after? : Option C) (past : C → V → Bool) (limit : Nat)
    (h : m₁.filter (fun v => p v && match after? with | none => true | some c => past c v) =
         m₂.filter (fun v => p v && match after? with | none => true | some c => past c v)) :
    m₁.scanKeyset p cmp after? past limit = m₂.scanKeyset p cmp after? past limit := by
  simp [scanKeyset, scanInOrder, h]

theorem sumWhere_eq_of_filter_eq {m₁ m₂ : TableMap K V} {p : V → Bool} (f : V → Int64)
    (h : m₁.filter p = m₂.filter p) : m₁.sumWhere p f = m₂.sumWhere p f := by
  simp [sumWhere, h]

theorem minWhere_eq_of_filter_eq {m₁ m₂ : TableMap K V} {p : V → Bool} (f : V → Int64)
    (h : m₁.filter p = m₂.filter p) : m₁.minWhere p f = m₂.minWhere p f := by
  simp [minWhere, h]

theorem maxWhere_eq_of_filter_eq {m₁ m₂ : TableMap K V} {p : V → Bool} (f : V → Int64)
    (h : m₁.filter p = m₂.filter p) : m₁.maxWhere p f = m₂.maxWhere p f := by
  simp [maxWhere, h]

theorem avgWhere_eq_of_filter_eq {m₁ m₂ : TableMap K V} {p : V → Bool} (f : V → Int64)
    (h : m₁.filter p = m₂.filter p) : m₁.avgWhere p f = m₂.avgWhere p f := by
  simp [avgWhere, h]

/-! ### Inserts at a known key, and what a filter or a scan holds -/

/-- An insert at an absent key is an upsert that reports a new row. -/
theorem insert_of_get_none [BEq K] [LawfulBEq K] {m : TableMap K V} {k : K}
    (h : m.get k = none) (v : V) : m.insert k v = (true, m.upsert k v) := by
  simp [insert, contains, h]

/-- An insert at a stored key reports no new row and changes nothing. -/
theorem insert_of_get_some [BEq K] [LawfulBEq K] {m : TableMap K V} {k : K} {r : V}
    (h : m.get k = some r) (v : V) : m.insert k v = (false, m) := by
  simp [insert, contains, h]

/-- An upsert's entries: the new one first, then the rest without the key. -/
theorem entries_upsert [BEq K] [LawfulBEq K] (m : TableMap K V) (k : K) (v : V) :
    (m.upsert k v).entries = (k, v) :: (m.delete k).entries := rfl

/-- An insert at a key the table holds changes nothing; at another it is an upsert. -/
theorem insert_eq [BEq K] [LawfulBEq K] (m : TableMap K V) (k : K) (v : V) :
    m.insert k v = if m.contains k then (false, m) else (true, m.upsert k v) := rfl

/-- An update of a stored row is the upsert of its changed value, reporting it. -/
theorem updateReturning_of_get_some [BEq K] [LawfulBEq K] {m : TableMap K V} {k : K} {v : V}
    (h : m.get k = some v) (f : V → V) : m.updateReturning k f = (some (f v), m.upsert k (f v)) := by
  simp [updateReturning, h]

theorem update_of_get_some [BEq K] [LawfulBEq K] {m : TableMap K V} {k : K} {v : V}
    (h : m.get k = some v) (f : V → V) : m.update k f = (true, m.upsert k (f v)) := by
  simp [update, updateReturning_of_get_some h]

/-- What `deleteWhere` keeps: the entries `p` rejects. -/
theorem entries_deleteWhere (m : TableMap K V) (p : V → Bool) :
    (m.deleteWhere p).2.entries = m.entries.filter (fun kv => !(p kv.2)) := rfl

/-- The rows a filter keeps are the stored rows that pass it. -/
theorem mem_filter [BEq K] [LawfulBEq K] {m : TableMap K V} {p : V → Bool} {v : V} :
    v ∈ m.filter p ↔ (∃ k, m.get k = some v) ∧ p v = true := by
  simp only [filter, List.mem_map, List.mem_filter, Prod.exists]
  constructor
  · rintro ⟨k, v', ⟨hmem, hp⟩, rfl⟩
    exact ⟨⟨k, (get_some_iff_mem m k _).mpr hmem⟩, hp⟩
  · rintro ⟨⟨k, hget⟩, hp⟩
    exact ⟨k, v, ⟨(get_some_iff_mem m k v).mp hget, hp⟩, rfl⟩

/-- Filtering by a conjunction keeps what both filters keep, in the table's order. -/
theorem filter_and (m : TableMap K V) (p q : V → Bool) :
    m.filter (fun v => p v && q v) = (m.filter p).filter q := by
  simp [filter, List.filter_map, List.filter_filter, Function.comp_def, Bool.and_comm]

/-- Every row a scan returns is a stored row that passes its filter. -/
theorem mem_scanInOrder [BEq K] [LawfulBEq K] {m : TableMap K V} {p : V → Bool}
    {cmp : V → V → Bool} {limit : Nat} {v : V} (h : v ∈ m.scanInOrder p cmp limit) :
    (∃ k, m.get k = some v) ∧ p v = true :=
  mem_filter.mp (List.mem_mergeSort.mp (List.mem_of_mem_take h))

/-- The first row a scan returns comes before every stored row that passes its filter, when its
order is total and transitive: `ORDER BY … LIMIT 1` returns the least row. -/
theorem scanInOrder_head_before [BEq K] [LawfulBEq K] {m : TableMap K V} {p : V → Bool}
    {cmp : V → V → Bool} (trans : ∀ a b c, cmp a b → cmp b c → cmp a c)
    (total : ∀ a b, cmp a b || cmp b a) {limit : Nat} {x : V} {rest : List V}
    (hscan : m.scanInOrder p cmp limit = x :: rest) {k : K} {v : V} (hget : m.get k = some v)
    (hp : p v = true) : cmp x v = true := by
  have hsorted := List.pairwise_mergeSort trans total (m.filter p)
  have hmem : v ∈ (m.filter p).mergeSort cmp :=
    List.mem_mergeSort.mpr (mem_filter.mpr ⟨⟨k, hget⟩, hp⟩)
  unfold scanInOrder at hscan
  cases hs : (m.filter p).mergeSort cmp with
  | nil => rw [hs] at hmem; cases hmem
  | cons y ys =>
    cases limit with
    | zero => simp at hscan
    | succ n =>
      rw [hs, List.take_succ_cons] at hscan
      obtain ⟨rfl, -⟩ := List.cons.inj hscan
      rw [hs] at hmem hsorted
      rcases List.mem_cons.mp hmem with rfl | hin
      · simpa using total v v
      · exact List.rel_of_pairwise_cons hsorted hin

/-- A scan with room for a row returns one when a stored row passes its filter. -/
theorem scanInOrder_ne_nil [BEq K] [LawfulBEq K] {m : TableMap K V} {k : K} {r : V}
    (hget : m.get k = some r) {p : V → Bool} (hp : p r = true) (cmp : V → V → Bool)
    {limit : Nat} (hlimit : 0 < limit) : m.scanInOrder p cmp limit ≠ [] := by
  have hmem : r ∈ (m.filter p).mergeSort cmp :=
    List.mem_mergeSort.mpr (mem_filter.mpr ⟨⟨k, hget⟩, hp⟩)
  intro hnil
  have hlen := congrArg List.length hnil
  rw [scanInOrder, List.length_take, List.length_nil] at hlen
  have := List.length_pos_of_mem hmem
  omega

@[simp] theorem countBy_empty {G : Type} [BEq G] (p : V → Bool) (f : V → G)
    (cmp : (G × Nat) → (G × Nat) → Bool) (limit : Nat) :
    (TableMap.empty : TableMap K V).countBy p f cmp limit = [] := by
  simp [countBy, TableMap.empty, TableMap.filter, groupCountsOf]

private theorem bumpGroupCount_nodup_fst {G : Type} [BEq G] [LawfulBEq G] (g : G) :
    ∀ {acc : List (G × Nat)}, (acc.map Prod.fst).Nodup → ((bumpGroupCount g acc).map Prod.fst).Nodup
  | [], _ => by simp [bumpGroupCount]
  | (k, n) :: rest, hnd => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    simp only [bumpGroupCount]
    by_cases hkg : k = g
    · subst hkg
      simp [hnd.1, hnd.2]
    · have hne : (k == g) = false := beq_eq_false_iff_ne.mpr hkg
      simp only [hne, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.nodup_cons]
      refine ⟨fun hmem => ?_, bumpGroupCount_nodup_fst g hnd.2⟩
      have hsub : ∀ {l : List (G × Nat)} {x : G},
          x ∈ (bumpGroupCount g l).map Prod.fst → x = g ∨ x ∈ l.map Prod.fst := by
        intro l
        induction l with
        | nil => intro x hx; simp [bumpGroupCount] at hx; exact Or.inl hx
        | cons p ps ih =>
          intro x hx
          rcases p with ⟨k', n'⟩
          simp only [bumpGroupCount] at hx
          split at hx
          · simp only [List.map_cons, List.mem_cons] at hx ⊢
            exact Or.inr hx
          · simp only [List.map_cons, List.mem_cons] at hx ⊢
            rcases hx with rfl | hx
            · exact Or.inr (Or.inl rfl)
            · rcases ih hx with rfl | hrest
              · exact Or.inl rfl
              · exact Or.inr (Or.inr hrest)
      rcases hsub hmem with rfl | hrest
      · exact hkg rfl
      · exact hnd.1 hrest

private theorem bumpGroupCount_mem_self {G : Type} [BEq G] [LawfulBEq G] (g : G) :
    ∀ {acc : List (G × Nat)}, (acc.map Prod.fst).Nodup → ∀ (n : Nat),
      (g, n) ∈ bumpGroupCount g acc ↔
        (n = 1 ∧ g ∉ acc.map Prod.fst) ∨ (∃ m, n = m + 1 ∧ (g, m) ∈ acc)
  | [], _, n => by simp [bumpGroupCount]
  | (k', m') :: rest, hnd, n => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    have ih := bumpGroupCount_mem_self g hnd.2 n
    simp only [bumpGroupCount]
    by_cases hk'g : k' = g
    · subst hk'g
      simp only [beq_self_eq_true, ↓reduceIte, List.mem_cons, Prod.mk.injEq, true_and,
        List.map_cons, not_or, not_true_eq_false, false_and, and_false, false_or]
      constructor
      · rintro (rfl | hmem)
        · exact ⟨m', rfl, Or.inl rfl⟩
        · exfalso; exact hnd.1 (List.mem_map.mpr ⟨(k', n), hmem, rfl⟩)
      · rintro ⟨m, rfl, hmem⟩
        rcases hmem with rfl | hmem
        · exact Or.inl rfl
        · exfalso; exact hnd.1 (List.mem_map.mpr ⟨(k', m), hmem, rfl⟩)
    · have hne : (k' == g) = false := beq_eq_false_iff_ne.mpr hk'g
      have hgk' : g ≠ k' := Ne.symm hk'g
      simp only [hne, Bool.false_eq_true, ↓reduceIte, List.mem_cons, Prod.mk.injEq, hgk',
        false_and, false_or, List.map_cons]
      rw [ih]

private theorem bumpGroupCount_mem_ne {G : Type} [BEq G] [LawfulBEq G] {g k : G} (hne : k ≠ g) :
    ∀ (acc : List (G × Nat)) (n : Nat),
      (k, n) ∈ bumpGroupCount g acc ↔ (k, n) ∈ acc
  | [], _ => by simp [bumpGroupCount, hne]
  | (k', m') :: rest, n => by
    simp only [bumpGroupCount]
    by_cases hk'g : k' = g
    · subst hk'g
      simp [hne]
    · have hne' : (k' == g) = false := beq_eq_false_iff_ne.mpr hk'g
      simp [hne', bumpGroupCount_mem_ne hne rest n]

private theorem foldl_bumpGroupCount_spec {G : Type} [BEq G] [LawfulBEq G] :
    ∀ (xs : List G) (acc : List (G × Nat)),
      (acc.map Prod.fst).Nodup →
      ((xs.foldl (fun a x => bumpGroupCount x a) acc).map Prod.fst).Nodup ∧
      (∀ k n, (k, n) ∈ xs.foldl (fun a x => bumpGroupCount x a) acc ↔
        (∃ m, (k, m) ∈ acc ∧ n = m + xs.count k) ∨
        (k ∉ acc.map Prod.fst ∧ k ∈ xs ∧ n = xs.count k))
  | [], acc, hnd => by
    refine ⟨hnd, fun k n => ?_⟩
    simp only [List.foldl_nil, List.count_nil, Nat.add_zero, List.not_mem_nil, false_and, and_false,
      or_false]
    exact ⟨fun h => ⟨n, h, rfl⟩, fun ⟨m, hm, hnm⟩ => hnm ▸ hm⟩
  | x :: xs, acc, hnd => by
    have hnd' := bumpGroupCount_nodup_fst x hnd
    obtain ⟨hnd_res, hspec⟩ := foldl_bumpGroupCount_spec xs (bumpGroupCount x acc) hnd'
    refine ⟨hnd_res, fun k n => ?_⟩
    simp only [List.foldl_cons]
    rw [hspec k n]
    have hcount_cons : (x :: xs).count k = (if x == k then 1 else 0) + xs.count k := by
      rw [List.count_cons, Nat.add_comm]
    by_cases hkx : k = x
    · subst hkx
      simp only [beq_self_eq_true, ↓reduceIte, List.mem_cons, true_or, true_and] at hcount_cons ⊢
      have hmem_fst : k ∈ (bumpGroupCount k acc).map Prod.fst := by
        by_cases hacc : k ∈ acc.map Prod.fst
        · obtain ⟨⟨k', m'⟩, hm', rfl⟩ := List.mem_map.mp hacc
          exact List.mem_map.mpr ⟨(k', m' + 1),
            (bumpGroupCount_mem_self k' hnd (m' + 1)).mpr (Or.inr ⟨m', rfl, hm'⟩), rfl⟩
        · exact List.mem_map.mpr ⟨(k, 1),
            (bumpGroupCount_mem_self k hnd 1).mpr (Or.inl ⟨rfl, hacc⟩), rfl⟩
      simp only [hmem_fst, not_true_eq_false, false_and, or_false, hcount_cons]
      constructor
      · rintro ⟨m, hm, rfl⟩
        rw [bumpGroupCount_mem_self k hnd] at hm
        rcases hm with ⟨rfl, hnot⟩ | ⟨m₀, rfl, hm₀⟩
        · exact Or.inr ⟨hnot, by omega⟩
        · exact Or.inl ⟨m₀, hm₀, by omega⟩
      · rintro (⟨m₀, hm₀, rfl⟩ | ⟨hnot, rfl⟩)
        · exact ⟨m₀ + 1, (bumpGroupCount_mem_self k hnd _).mpr (Or.inr ⟨m₀, rfl, hm₀⟩), by omega⟩
        · exact ⟨1, (bumpGroupCount_mem_self k hnd _).mpr (Or.inl ⟨rfl, hnot⟩), by omega⟩
    · have hxk_ne : (x == k) = false := beq_eq_false_iff_ne.mpr (Ne.symm hkx)
      simp only [hxk_ne, Bool.false_eq_true, ↓reduceIte, Nat.zero_add, List.mem_cons, hkx,
        false_or] at hcount_cons ⊢
      have hmem_fst_iff : k ∈ (bumpGroupCount x acc).map Prod.fst ↔ k ∈ acc.map Prod.fst := by
        constructor
        · intro h
          obtain ⟨⟨k', m'⟩, hm', hfst⟩ := List.mem_map.mp h
          simp only at hfst; subst hfst
          exact List.mem_map.mpr ⟨(k', m'), (bumpGroupCount_mem_ne hkx acc m').mp hm', rfl⟩
        · intro h
          obtain ⟨⟨k', m'⟩, hm', hfst⟩ := List.mem_map.mp h
          simp only at hfst; subst hfst
          exact List.mem_map.mpr ⟨(k', m'), (bumpGroupCount_mem_ne hkx acc m').mpr hm', rfl⟩
      simp only [hmem_fst_iff, hcount_cons]
      constructor
      · rintro (⟨m, hm, rfl⟩ | h)
        · exact Or.inl ⟨m, (bumpGroupCount_mem_ne hkx acc m).mp hm, rfl⟩
        · exact Or.inr h
      · rintro (⟨m, hm, rfl⟩ | h)
        · exact Or.inl ⟨m, (bumpGroupCount_mem_ne hkx acc m).mpr hm, rfl⟩
        · exact Or.inr h

/-- The group keys in `groupCountsOf xs` are distinct. -/
theorem groupCountsOf_nodup_fst {G : Type} [BEq G] [LawfulBEq G] (xs : List G) :
    ((groupCountsOf xs).map Prod.fst).Nodup :=
  (foldl_bumpGroupCount_spec xs [] List.nodup_nil).1

/-- `(k, n)` appears in `groupCountsOf xs` iff `k ∈ xs` and `n = xs.count k`. -/
theorem mem_groupCountsOf_iff {G : Type} [BEq G] [LawfulBEq G] (xs : List G) (k : G) (n : Nat) :
    (k, n) ∈ groupCountsOf xs ↔ k ∈ xs ∧ n = xs.count k := by
  have h := (foldl_bumpGroupCount_spec xs [] List.nodup_nil).2 k n
  simpa [groupCountsOf] using h

private theorem nodup_of_map {α β : Type} (f : α → β) :
    ∀ {l : List α}, (l.map f).Nodup → l.Nodup
  | [], _ => List.nodup_nil
  | x :: xs, h => by
    simp only [List.map_cons, List.nodup_cons] at h
    exact List.nodup_cons.mpr ⟨fun hx => h.1 (List.mem_map.mpr ⟨x, hx, rfl⟩), nodup_of_map f h.2⟩

/-- `groupCountsOf` is permutation-invariant up to permutation of the resulting `(key, count)` list. -/
theorem groupCountsOf_perm {G : Type} [BEq G] [LawfulBEq G] {xs ys : List G} (h : xs.Perm ys) :
    (groupCountsOf xs).Perm (groupCountsOf ys) := by
  have hnd1 : (groupCountsOf xs).Nodup := nodup_of_map Prod.fst (groupCountsOf_nodup_fst xs)
  have hnd2 : (groupCountsOf ys).Nodup := nodup_of_map Prod.fst (groupCountsOf_nodup_fst ys)
  rw [List.perm_ext_iff_of_nodup hnd1 hnd2]
  intro ⟨k, n⟩
  rw [mem_groupCountsOf_iff, mem_groupCountsOf_iff, h.mem_iff, h.count_eq]

private theorem bumpGroupCount_map_inj {G H : Type} [BEq G] [LawfulBEq G] [BEq H] [LawfulBEq H]
    {f : G → H} (hinj : ∀ a b, f a = f b → a = b) (g : G) :
    ∀ acc : List (G × Nat),
      bumpGroupCount (f g) (acc.map fun p => (f p.1, p.2)) =
        (bumpGroupCount g acc).map fun p => (f p.1, p.2)
  | [] => rfl
  | (k, n) :: rest => by
    simp only [List.map_cons, bumpGroupCount]
    by_cases hkg : k = g
    · subst hkg; simp
    · have hne1 : (k == g) = false := beq_eq_false_iff_ne.mpr hkg
      have hne2 : (f k == f g) = false := beq_eq_false_iff_ne.mpr fun heq => hkg (hinj k g heq)
      simp [hne1, hne2, bumpGroupCount_map_inj hinj g rest]

/-- Mapping an injective function over the inputs commutes with `groupCountsOf`. -/
theorem groupCountsOf_map_inj {G H : Type} [BEq G] [LawfulBEq G] [BEq H] [LawfulBEq H]
    {f : G → H} (hinj : ∀ a b, f a = f b → a = b) (xs : List G) :
    groupCountsOf (xs.map f) = (groupCountsOf xs).map fun p => (f p.1, p.2) := by
  unfold groupCountsOf
  rw [List.foldl_map]
  suffices ∀ acc : List (G × Nat),
      xs.foldl (fun a x => bumpGroupCount (f x) a) (acc.map fun p => (f p.1, p.2)) =
        (xs.foldl (fun a x => bumpGroupCount x a) acc).map fun p => (f p.1, p.2) from
    this []
  induction xs with
  | nil => intro acc; rfl
  | cons x rest ih =>
    intro acc
    simp only [List.foldl_cons, bumpGroupCount_map_inj hinj x acc]
    exact ih (bumpGroupCount x acc)

end TableMap

end Lanes.Db
