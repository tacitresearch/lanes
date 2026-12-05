/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Db.Migration
public import Lanes.Db.MemorySound
public import Lanes.Db.Sound
public import Lanes.Proof.List.Basic

/-! What a proof of a migration's obligation (`Migration.Keeps`) takes apart, and the store in memory's migrations. -/

@[expose] public section

namespace Lanes.Db

theorem Db.holds_create (db : Db) (schema : Schema) (name : String) :
    (db.create schema).holds name = (db.holds name || schema.any (·.name == name)) := by
  unfold Db.create
  rw [Memory.holds_append]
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

theorem Db.rows_create (db : Db) (schema : Schema) (name : String) :
    (db.create schema).rows name = db.rows name :=
  Memory.rows_append _ _ _

theorem Db.rows_mapRows {name : String} (f : Row → Row) {db : Db} (hn : db.holds name = true)
    (other : String) :
    (Db.mapRows name f db).rows other = if other = name then (db.rows name).map f else db.rows other :=
  Db.rows_setRows hn other _

theorem Db.holds_drop (db : Db) (dropped name : String) :
    (db.drop dropped).holds name = (name != dropped && db.holds name) := by
  unfold Db.drop Db.holds
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, List.mem_filter, bne_iff_ne, beq_iff_eq, Bool.and_eq_true]
  constructor
  · rintro ⟨⟨k, rs⟩, ⟨hmem, hne⟩, rfl⟩
    exact ⟨hne, ⟨(k, rs), hmem, rfl⟩⟩
  · rintro ⟨hne, ⟨⟨k, rs⟩, hmem, rfl⟩⟩
    exact ⟨(k, rs), ⟨hmem, hne⟩, rfl⟩

theorem Db.holds_rename (db : Db) (oldName newName name : String) :
    (db.rename oldName newName).holds name =
      if oldName == newName || !db.holds oldName then db.holds name
      else if name == newName then true
      else if name == oldName then false
      else db.holds name := by
  unfold Db.rename
  split
  · rfl
  · rename_i hcond
    simp only [Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true', not_or] at hcond
    have hne : oldName ≠ newName := hcond.1
    have ho : db.holds oldName = true := by
      cases h : db.holds oldName
      · exact absurd h hcond.2
      · rfl
    unfold Db.holds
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

theorem tabled_applyLayout (op : MigrationOp) {schema : Schema} {db : Db}
    (htab : ∀ u ∈ schema, db.holds u.name = true) :
    ∀ u ∈ applySchema schema op, (applyLayout db op).holds u.name = true := by
  intro u hu
  cases op with
  | createTable t =>
    simp only [applySchema, List.mem_append, List.mem_filter, List.mem_singleton] at hu
    simp only [applyLayout, Db.holds_create]
    rcases hu with ⟨hu, -⟩ | rfl
    · rw [htab u hu, Bool.true_or]
    · simp
  | dropTable name =>
    simp only [applySchema, List.mem_filter, bne_iff_ne] at hu
    simp only [applyLayout, Db.holds_drop, Bool.and_eq_true, bne_iff_ne]
    exact ⟨hu.2, htab u hu.1⟩
  | renameTable oldName newName =>
    simp only [applySchema, List.mem_map] at hu
    obtain ⟨v, hv, rfl⟩ := hu
    have hvd := htab v hv
    simp only [applyLayout, Db.holds_rename]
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
  | addColumn table col _ =>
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

theorem tabled_applyLayoutAll (ops : List MigrationOp) {schema : Schema} {db : Db}
    (htab : ∀ u ∈ schema, db.holds u.name = true) :
    ∀ u ∈ applySchemaAll ops schema, (applyLayoutAll ops db).holds u.name = true := by
  unfold applySchemaAll applyLayoutAll
  induction ops generalizing schema db with
  | nil => exact htab
  | cons op rest ih =>
    simp only [List.foldl_cons]
    exact ih (tabled_applyLayout op htab)

end MigrationOp

namespace Migration

variable (m : Migration)

/-- The rows of a table after the migration are those its function gives, if the table is
held (for migrations not built via `ops`). -/
theorem rows_apply (db : Db) (name : String) (h : m.ops = none) :
    (m.apply db).rows name =
      if (db.create m.tables).holds name then (m.rows (db.create m.tables)).rows name else [] := by
  unfold apply
  rw [h]
  dsimp only
  unfold Db.rows Db.holds
  have := Lanes.lookup_rekey (db.create m.tables).tables
    (fun k => ((m.rows (db.create m.tables)).tables.lookup k).getD []) name
  erw [this]
  split <;> rfl

/-- The rows of the table a column is added to are its rows before, each with the column's
value after them. -/
theorem rows_addColumn (name : String) (before : Table) (c : Column) (value : Value) (db : Db) :
    ((addColumn name before c value).apply db).rows before.name =
      (db.rows before.name).map (· ++ [value]) := by
  have hheld : (db.create (addColumn name before c value).tables).holds before.name = true := by
    rw [Db.holds_create]; simp [addColumn]
  rw [rows_apply (h := rfl)]
  simp only [addColumn] at hheld ⊢
  simp only [hheld, ↓reduceIte]
  rw [Db.rows_mapRows _ hheld]
  simp only [↓reduceIte, Db.rows_create]

/-- The other tables keep their rows. -/
theorem rows_addColumn_other (name : String) (before : Table) (c : Column) (value : Value) (db : Db)
    {other : String} (hother : other ≠ before.name) :
    ((addColumn name before c value).apply db).rows other = db.rows other := by
  have hheld : (db.create (addColumn name before c value).tables).holds before.name = true := by
    rw [Db.holds_create]; simp [addColumn]
  rw [rows_apply (h := rfl)]
  simp only [addColumn] at hheld ⊢
  by_cases hh : (db.create [{ before with columns := before.columns ++ [c] }]).holds other = true
  · simp only [hh, ↓reduceIte]
    rw [Db.rows_mapRows _ hheld]
    simp only [hother, ↓reduceIte, Db.rows_create]
  · simp only [hh, Bool.false_eq_true, ↓reduceIte]
    rw [Db.holds_create, Bool.or_eq_true, not_or] at hh
    unfold Db.rows
    have hn : db.tables.any (·.1 == other) = false := by
      have := hh.1; unfold Db.holds at this; exact Bool.eq_false_iff.mpr this
    rw [Lanes.lookup_none hn]
    rfl

end Migration

namespace Memory.Held

/-- **The store in memory runs migrations as their functions**, and every table it has taken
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
    cases hm : m.ops with
    | none =>
      simp only [Migration.schema, hm, List.mem_append, List.mem_filter] at hu
      simp only [Migration.applyLayout, hm, Db.holds_create]
      rcases hu with ⟨hu, -⟩ | hu
      · rw [htab u hu, Bool.true_or]
      · exact Bool.or_eq_true_iff.mpr (.inr (List.any_eq_true.mpr ⟨u, hu, beq_self_eq_true _⟩))
    | some os =>
      simp only [Migration.schema, hm] at hu
      simp only [Migration.applyLayout, hm]
      exact MigrationOp.tabled_applyLayoutAll os htab u hu

end Memory.Held

end Lanes.Db
