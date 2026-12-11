/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Db.Memory
public import Lanes.Db.Migration
public import Lanes.Proof.List.Basic
import all Lanes.Db.Migration

/-! What a proof of a migration's obligation (`Migration.Keeps`) takes apart, and the store in memory's migrations. -/

@[expose] public section

namespace Lanes.Db

open Lanes.Db.Sql

private theorem holds_append (db : Sql.State) (more : List (String × List Row)) (name : String) :
    ({ tables := db.tables ++ more } : Sql.State).holds name = (db.holds name || more.any (·.1 == name)) := by
  simp [Sql.State.holds, List.any_append]

private theorem rows_append (db : Sql.State) (names : List String) (name : String) :
    ({ tables := db.tables ++ names.map (·, []) } : Sql.State).rows name = db.rows name := by
  unfold Sql.State.rows
  rw [List.lookup_append]
  cases h : db.tables.lookup name with
  | some _ => rfl
  | none =>
    simp only [Option.none_or]
    induction names with
    | nil => rfl
    | cons n names ih =>
      simp only [List.map_cons, List.lookup_cons]
      split <;> simp_all

private theorem lookup_replace {α : Type} (l : List (String × α)) (n m : String) (v : α) :
    (l.map fun (k, x) => if k == n then (k, v) else (k, x)).lookup m =
      if m == n && l.any (·.1 == n) then some v else l.lookup m := by
  induction l with
  | nil => simp
  | cons p ps ih =>
    rcases p with ⟨k, x⟩
    simp only [List.map_cons, List.any_cons]
    by_cases hkn : k == n
    · simp only [hkn, ↓reduceIte, Bool.true_or, Bool.and_true, List.lookup_cons]
      have hkeq : k = n := beq_iff_eq.mp hkn
      subst hkeq
      by_cases hmk : m == k
      · simp [hmk]
      · simp only [hmk, Bool.false_eq_true, ↓reduceIte]
        rw [ih]; simp [hmk]
    · simp only [hkn, Bool.false_eq_true, ↓reduceIte, Bool.false_or, List.lookup_cons]
      by_cases hmk : m == k
      · have hmn : (m == n) = false := by
          have : m = k := beq_iff_eq.mp hmk
          subst this; exact Bool.eq_false_iff.mpr hkn
        simp [hmk, hmn]
      · simp only [hmk]
        exact ih

theorem Sql.State.rows_setRows {db : Sql.State} {n : String} (hn : db.holds n = true) (m : String)
    (rows : List Row) : (db.setRows n rows).rows m = if m = n then rows else db.rows m := by
  unfold Sql.State.setRows Sql.State.rows
  rw [lookup_replace]
  have ha : db.tables.any (·.1 == n) = true := hn
  by_cases hmn : m = n
  · subst hmn; simp [ha]
  · have hmn' : (m == n) = false := beq_false_of_ne hmn
    simp [hmn, hmn']

theorem Sql.State.rows_setRows_not_held {db : Sql.State} {n : String} (hn : db.holds n = false) (m : String)
    (rows : List Row) : (db.setRows n rows).rows m = db.rows m := by
  unfold Sql.State.setRows Sql.State.rows
  rw [lookup_replace]
  have ha : db.tables.any (·.1 == n) = false := hn
  simp [ha]

theorem Sql.State.holds_create (db : Sql.State) (schema : Schema) (name : String) :
    (db.create schema).holds name = (db.holds name || schema.any (·.name == name)) := by
  unfold Sql.State.create
  rw [holds_append]
  cases h : db.holds name with
  | true => simp
  | false =>
    simp only [Bool.false_or, List.any_map]
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true, List.mem_filter, List.mem_eraseDups, List.mem_map,
      Function.comp_apply, beq_iff_eq, Bool.not_eq_true']
    constructor
    · rintro ⟨_, ⟨⟨t, ht, rfl⟩, -⟩, rfl⟩
      exact ⟨t, ht, rfl⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨t.name, ⟨⟨t, ht, rfl⟩, h⟩, rfl⟩

theorem Sql.State.rows_create (db : Sql.State) (schema : Schema) (name : String) :
    (db.create schema).rows name = db.rows name :=
  rows_append _ _ _

private theorem Sql.State.rows_mapRows {name : String} (f : Row → Row) {db : Sql.State} (hn : db.holds name = true)
    (other : String) :
    (Sql.State.mapRows name f db).rows other = if other = name then (db.rows name).map f else db.rows other :=
  Sql.State.rows_setRows hn other _

theorem Sql.State.holds_drop (db : Sql.State) (dropped name : String) :
    (db.drop dropped).holds name = (name != dropped && db.holds name) := by
  unfold Sql.State.drop Sql.State.holds
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, List.mem_filter, bne_iff_ne, beq_iff_eq, Bool.and_eq_true]
  constructor
  · rintro ⟨⟨k, rs⟩, ⟨hmem, hne⟩, rfl⟩
    exact ⟨hne, ⟨(k, rs), hmem, rfl⟩⟩
  · rintro ⟨hne, ⟨⟨k, rs⟩, hmem, rfl⟩⟩
    exact ⟨(k, rs), ⟨hmem, hne⟩, rfl⟩

theorem Sql.State.holds_rename (db : Sql.State) (oldName newName name : String) :
    (db.rename oldName newName).holds name =
      if oldName == newName || !db.holds oldName then db.holds name
      else if name == newName then true
      else if name == oldName then false
      else db.holds name := by
  unfold Sql.State.rename
  split
  · rfl
  · rename_i hcond
    simp only [Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true', not_or] at hcond
    have hne : oldName ≠ newName := hcond.1
    have ho : db.holds oldName = true := by
      cases h : db.holds oldName
      · exact absurd h hcond.2
      · rfl
    unfold Sql.State.holds
    simp only [List.any_map]
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true, List.mem_filter, Function.comp_apply, bne_iff_ne, beq_iff_eq]
    constructor
    · rintro ⟨⟨k, rs⟩, ⟨hmem, hkn⟩, hmatch⟩
      by_cases hko : k = oldName
      · simp only [hko, ↓reduceIte] at hmatch
        subst hmatch
        simp
      · simp only [hko, ↓reduceIte] at hmatch
        subst hmatch
        simp only [hkn, hko, ↓reduceIte]
        exact List.any_eq_true.mpr ⟨(k, rs), hmem, beq_self_eq_true k⟩
    · intro hr
      by_cases hnn : name = newName
      · subst hnn
        obtain ⟨⟨k, rs⟩, hmem, hko⟩ := List.any_eq_true.mp ho
        simp only [beq_iff_eq] at hko
        exact ⟨(k, rs), ⟨hmem, by rw [hko]; exact hne⟩, by simp [hko]⟩
      · simp only [hnn, ↓reduceIte] at hr
        by_cases hno : name = oldName
        · subst hno; simp at hr
        · simp only [hno, ↓reduceIte] at hr
          obtain ⟨⟨k, rs⟩, hmem, hkm⟩ := List.any_eq_true.mp hr
          simp only [beq_iff_eq] at hkm
          subst hkm
          exact ⟨(k, rs), ⟨hmem, hnn⟩, by simp [hno]⟩

namespace MigrationOp

private theorem tabled_applyLayout (op : MigrationOp) {schema : Schema} {db : Sql.State}
    (htab : ∀ u ∈ schema, db.holds u.name = true) :
    ∀ u ∈ applySchema schema op, (applyLayout db op).holds u.name = true := by
  intro u hu
  cases op with
  | createTable t =>
    simp only [applySchema, List.mem_append, List.mem_filter, List.mem_singleton] at hu
    simp only [applyLayout, Sql.State.holds_create]
    rcases hu with ⟨hu, -⟩ | rfl
    · rw [htab u hu, Bool.true_or]
    · simp
  | dropTable name =>
    simp only [applySchema, List.mem_filter, bne_iff_ne] at hu
    simp only [applyLayout, Sql.State.holds_drop, Bool.and_eq_true, bne_iff_ne]
    exact ⟨hu.2, htab u hu.1⟩
  | renameTable oldName newName =>
    simp only [applySchema, List.mem_map] at hu
    obtain ⟨v, hv, rfl⟩ := hu
    have hvd := htab v hv
    simp only [applyLayout, Sql.State.holds_rename]
    by_cases hvo : v.name = oldName
    · simp only [hvo, beq_self_eq_true, ↓reduceIte]
      have ho : db.holds oldName = true := hvo ▸ hvd
      by_cases hon : oldName = newName
      · subst hon; simp [ho]
      · have hon_b : (oldName == newName) = false := beq_false_of_ne hon
        simp [hon_b, ho]
    · have hvo_b : (v.name == oldName) = false := beq_false_of_ne hvo
      simp only [hvo_b, Bool.false_eq_true, ↓reduceIte]
      split
      · exact hvd
      · split
        · rfl
        · simp [hvd]
  | addColumn table col _ _ =>
    simp only [applySchema, List.mem_map] at hu
    obtain ⟨v, hv, rfl⟩ := hu
    split <;> exact htab v hv
  | dropColumn table col =>
    simp only [applySchema, List.mem_map] at hu
    obtain ⟨v, hv, rfl⟩ := hu
    by_cases hvn : v.name == table
    · simp only [hvn, ↓reduceIte]
      have hname : (dropColumnFromTable v col).name = v.name := by
        unfold dropColumnFromTable; split <;> rfl
      rw [hname]
      exact htab v hv
    · simp only [hvn, Bool.false_eq_true, ↓reduceIte]
      exact htab v hv
  | addIndex table idx _ =>
    simp only [applySchema, List.mem_map] at hu
    obtain ⟨v, hv, rfl⟩ := hu
    split <;> exact htab v hv
  | dropIndex table name _ =>
    simp only [applySchema, List.mem_map] at hu
    obtain ⟨v, hv, rfl⟩ := hu
    split <;> exact htab v hv
  | transformRows _ _ _ _ => exact htab u hu
  | rawSql _ _ _ => exact htab u hu
  | createSequence _ _ => exact htab u hu

theorem tabled_applyLayoutAll (ops : List MigrationOp) {schema : Schema} {db : Sql.State}
    (htab : ∀ u ∈ schema, db.holds u.name = true) :
    ∀ u ∈ applySchemaAll ops schema, (applyLayoutAll ops db).holds u.name = true := by
  unfold applySchemaAll applyLayoutAll
  induction ops generalizing schema db with
  | nil => exact htab
  | cons op rest ih =>
    simp only [List.foldl_cons]
    exact ih (tabled_applyLayout op htab)

@[simp] theorem applySchemaAll_nil (before : Schema) :
    applySchemaAll [] before = before := rfl

@[simp] theorem applySchemaAll_cons (op : MigrationOp) (ops : List MigrationOp) (before : Schema) :
    applySchemaAll (op :: ops) before = applySchemaAll ops (applySchema before op) := rfl

@[simp] theorem applySchemaAll_append (ops₁ ops₂ : List MigrationOp) (before : Schema) :
    applySchemaAll (ops₁ ++ ops₂) before = applySchemaAll ops₂ (applySchemaAll ops₁ before) := by
  unfold applySchemaAll
  exact List.foldl_append

@[simp] theorem applySchema_createSequence (schema : Schema) (name : String) (block : Nat) :
    applySchema schema (.createSequence name block) = schema := rfl

private theorem applySchemaAll_createTables_go (acc rest : Schema)
    (hdisj : ∀ a ∈ acc, ∀ u ∈ rest, a.name ≠ u.name)
    (hnodup : (rest.map (·.name)).Nodup) :
    applySchemaAll (rest.map .createTable) acc = acc ++ rest := by
  induction rest generalizing acc with
  | nil => simp [applySchemaAll]
  | cons t ts ih =>
    rw [List.map_cons, List.nodup_cons] at hnodup
    obtain ⟨ht_notin, hts_nodup⟩ := hnodup
    have hfilt : acc.filter (·.name != t.name) = acc := by
      rw [List.filter_eq_self]
      intro a ha
      exact bne_iff_ne.mpr (hdisj a ha t List.mem_cons_self)
    simp only [List.map_cons, applySchemaAll_cons, applySchema, hfilt]
    rw [ih (acc ++ [t]) _ hts_nodup, List.append_assoc, List.singleton_append]
    intro a ha u hu
    rcases List.mem_append.mp ha with ha_acc | ha_t
    · exact hdisj a ha_acc u (List.mem_cons_of_mem t hu)
    · rw [List.mem_singleton.mp ha_t]
      intro heq
      exact ht_notin (heq ▸ List.mem_map_of_mem hu)

@[simp] theorem applySchemaAll_createTables {schema : Schema}
    (hnodup : (schema.map (·.name)).Nodup) :
    applySchemaAll (schema.map .createTable) [] = schema :=
  applySchemaAll_createTables_go [] schema (fun _ h => nomatch h) hnodup

end MigrationOp

namespace Migration

@[simp] theorem schema_ofSchema (name : String) {schema : Schema}
    (hnodup : (schema.map (·.name)).Nodup) :
    (ofSchema name schema).schema [] = schema := by
  simp [ofSchema, Migration.schema, hnodup]

@[simp] theorem runSchema_ofSchema (name : String) {schema : Schema}
    (hnodup : (schema.map (·.name)).Nodup) :
    runSchema [ofSchema name schema] [] = schema := by
  simp [runSchema, hnodup]

/-- The rows of the table a column is added to are its rows before, each with the column's
value after them. -/
theorem rows_addColumn (name : String) (before : Table) (c : Sql.Column) (value : Value)
    {admits : c.admits value = true} (db : Sql.State) :
    ((addColumn name before c value admits).apply db).rows before.name =
      (db.rows before.name).map (· ++ [value]) := by
  simp only [addColumn, ofOps, apply, MigrationOp.applyAll, MigrationOp.applyAllGo, MigrationOp.applyDb]
  cases hh : db.holds before.name with
  | true =>
    rw [Sql.State.rows_mapRows _ hh]
    simp
  | false =>
    rw [Sql.State.mapRows, Sql.State.rows_setRows_not_held hh]
    unfold Sql.State.rows
    have hn : db.tables.any (·.1 == before.name) = false := hh
    rw [Lanes.lookup_none hn]
    rfl

/-- The other tables keep their rows. -/
theorem rows_addColumn_other (name : String) (before : Table) (c : Sql.Column) (value : Value)
    {admits : c.admits value = true} (db : Sql.State)
    {other : String} (hother : other ≠ before.name) :
    ((addColumn name before c value admits).apply db).rows other = db.rows other := by
  simp only [addColumn, ofOps, apply, MigrationOp.applyAll, MigrationOp.applyAllGo, MigrationOp.applyDb]
  cases hh : db.holds before.name with
  | true =>
    rw [Sql.State.rows_mapRows _ hh]
    simp [hother]
  | false =>
    rw [Sql.State.mapRows, Sql.State.rows_setRows_not_held hh]

end Migration

namespace Memory.Held

/-- Every table declared in `held.tables` is held by `held.state.db`. -/
def Tabled (held : Held) : Prop :=
  ∀ t ∈ held.tables, held.state.db.holds t.name = true

/-- **The store in memory runs migrations as their `MigrationOp`s**, and every table it has taken
after them is one its database holds. -/
theorem migrate_tabled (ms : List Migration) {held : Held} (htab : held.Tabled) :
    (migrate ms held).Tabled := by
  unfold migrate
  generalize ms.mergeSort _ = sorted
  induction sorted generalizing held with
  | nil => exact htab
  | cons m rest ih =>
    refine ih ?_
    intro u hu
    dsimp only
    rw [Migration.holds_apply]
    exact MigrationOp.tabled_applyLayoutAll m.ops htab u hu

end Memory.Held

end Lanes.Db
