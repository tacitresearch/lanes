/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Db.Migration
public import Lanes.Db.MemorySound
public import Lanes.Db.Sound

/-!
What a proof of a migration's obligation (`Migration.Keeps`) takes apart: the tables a migrated
database holds (`Migration.holds_apply`, `Db.holds_create`), and the rows of each
(`Migration.rows_apply`, `Db.rows_mapRows`). The store in memory runs its migrations so that
every table it has taken is one its database holds (`Memory.Held.migrate_tabled`).
-/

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

theorem lookup_rekey {β γ : Type} (l : List (String × β)) (g : String → γ) (n : String) :
    (l.map fun x => (x.1, g x.1)).lookup n = if l.any (·.1 == n) then some (g n) else none := by
  induction l with
  | nil => simp
  | cons hd tl ih =>
    obtain ⟨k, b⟩ := hd
    by_cases h : n = k
    · subst h; simp
    · have h1 : (n == k) = false := beq_eq_false_iff_ne.mpr h
      have h2 : (k == n) = false := beq_eq_false_iff_ne.mpr (Ne.symm h)
      simp only [List.map_cons, List.lookup, h1, List.any_cons, h2, Bool.false_or] at ih ⊢
      exact ih

theorem lookup_none {β : Type} {l : List (String × β)} {n : String} (h : l.any (·.1 == n) = false) :
    l.lookup n = none := by
  induction l with
  | nil => rfl
  | cons hd tl ih =>
    obtain ⟨k, b⟩ := hd
    simp only [List.any_cons, Bool.or_eq_false_iff] at h
    have h1 : (n == k) = false := by
      have := h.1; simp only [beq_eq_false_iff_ne] at this ⊢; exact Ne.symm this
    simp only [List.lookup, h1]
    exact ih h.2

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
  have := lookup_rekey (db.create m.tables).tables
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
    rw [lookup_none hn]
    rfl

/-- The obligations of two migrations run one after the other compose. -/
theorem Keeps.trans {m₂ : Migration} {I J K : Db → Prop} (h₁ : m.Keeps I J) (h₂ : m₂.Keeps J K) :
    ∀ db, I db → K (m₂.apply (m.apply db)) :=
  fun db h => h₂ _ (h₁ db h)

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
