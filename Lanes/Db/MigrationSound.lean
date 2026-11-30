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

namespace Migration

variable (m : Migration)

/-- The rows of a table after the migration are those its function gives, if the table is
held. -/
theorem rows_apply (db : Db) (name : String) :
    (m.apply db).rows name =
      if (db.create m.tables).holds name then (m.rows (db.create m.tables)).rows name else [] := by
  unfold apply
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
  rw [rows_apply]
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
  rw [rows_apply]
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
    simp only [Migration.schema, List.mem_append, List.mem_filter] at hu
    dsimp only
    rw [Migration.holds_apply, Db.holds_create]
    rcases hu with ⟨hu, -⟩ | hu
    · rw [htab u hu, Bool.true_or]
    · exact Bool.or_eq_true_iff.mpr (.inr (List.any_eq_true.mpr ⟨u, hu, beq_self_eq_true _⟩))

end Memory.Held

end Lanes.Db
