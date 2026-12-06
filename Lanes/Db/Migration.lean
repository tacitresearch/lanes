/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Db.Basic
public import Lanes.Db.Ddl
public import Lanes.Db.MigrationText

/-! A migration as a step on the rows that exist: typed `MigrationOp` AST compiling to PostgreSQL SQL, SQLite SQL, and pure Lean `Db` transitions, plus `Migration.Keeps` and `Migration.plan`. -/

@[expose] public section

namespace Lanes.Db

namespace Db

/-- The database with an empty table for each of `schema` it does not hold. -/
def create (db : Db) (schema : Schema) : Db :=
  { tables := db.tables ++ ((schema.map (·.name)).eraseDups.filter (!db.holds ·)).map (·, []) }

/-- Each row of the table `name`, changed by `f`. -/
def mapRows (name : String) (f : Row → Row) (db : Db) : Db :=
  db.setRows name ((db.rows name).map f)

end Db

/-- Compiled SQL for one migration: its statements and whether it requires non-transactional
execution (e.g. `CREATE INDEX CONCURRENTLY`). -/
structure CompiledSql where
  statements : List String
  noTransaction : Bool := false
  deriving DecidableEq, Repr

/-- Render compiled SQL as a migration file, prepending `-- lanes: no-transaction` when needed. -/
def CompiledSql.text (c : CompiledSql) : String :=
  let body := Ddl.renderStmts c.statements
  if c.noTransaction then MigrationText.noTransactionDirective ++ "\n" ++ body else body

/-- Typed migration operation AST: a single source of truth compiling to PostgreSQL SQL, SQLite SQL,
and pure Lean `Db` semantics. -/
inductive MigrationOp where
  | createTable (t : Table)
  | dropTable (name : String)
  | renameTable (oldName newName : String)
  | addColumn (table : String) (col : Column) (default : Value := .null)
  | dropColumn (table : String) (col : String)
  | addIndex (table : String) (idx : Index) (concurrently : Bool := false)
  | dropIndex (table : String) (name : String) (concurrently : Bool := false)
  | transformRows (table : String) (fn : Row → Row) (postgresSql : String) (sqliteSql : String)
  | rawSql (postgresSql : String) (sqliteSql : String) (leanStep : Db → Db := id)

namespace MigrationOp

def shiftColPos (removed : Nat) (n : Nat) : Nat :=
  if n > removed then n - 1 else n

def dropColumnFromTable (t : Table) (col : String) : Table :=
  match t.columns.findIdx? (·.name == col) with
  | none => t
  | some pos =>
    let cols := t.columns.eraseIdx pos
    let idxs := t.indexes.filterMap fun i =>
      if i.columns.contains pos then none
      else some { i with columns := i.columns.map (shiftColPos pos) }
    let fks := t.foreignKeys.filterMap fun fk =>
      if fk.columns.contains pos then none
      else some { fk with columns := fk.columns.map (shiftColPos pos) }
    let key := if pos < t.key then t.key - 1 else t.key
    { t with columns := cols, key, indexes := idxs, foreignKeys := fks }

/-- Whether executing `op` on PostgreSQL requires running outside a transaction block. -/
def requiresNoTransaction : MigrationOp → Bool
  | .addIndex _ _ true | .dropIndex _ _ true => true
  | .transformRows _ _ pgSql _ | .rawSql pgSql _ _ => MigrationText.noTransaction pgSql
  | _ => false

/-- Schema resulting from applying one `MigrationOp`. -/
def applySchema (schema : Schema) : MigrationOp → Schema
  | .createTable t => schema.filter (·.name != t.name) ++ [t]
  | .dropTable name => schema.filter (·.name != name)
  | .renameTable oldName newName =>
    schema.map fun t =>
      let fks := t.foreignKeys.map fun fk =>
        if fk.refTable == oldName then { fk with refTable := newName } else fk
      if t.name == oldName then { t with name := newName, foreignKeys := fks }
      else { t with foreignKeys := fks }
  | .addColumn table col _ =>
    schema.map fun t => if t.name == table then { t with columns := t.columns ++ [col] } else t
  | .dropColumn table col =>
    schema.map fun t => if t.name == table then dropColumnFromTable t col else t
  | .addIndex table idx _ =>
    schema.map fun t =>
      if t.name == table then
        { t with indexes := t.indexes.filter (·.name != idx.name) ++ [idx] }
      else t
  | .dropIndex table name _ =>
    schema.map fun t =>
      if t.name == table then
        { t with indexes := t.indexes.filter (·.name != name) }
      else t
  | .transformRows .. | .rawSql .. => schema

/-- Schema resulting from applying a sequence of `MigrationOp`s. -/
def applySchemaAll (ops : List MigrationOp) (before : Schema) : Schema :=
  ops.foldl applySchema before

/-- Layout-only effect of one `MigrationOp` on held table names (`createTable`, `dropTable`,
`renameTable`). -/
def applyLayout (db : Db) : MigrationOp → Db
  | .createTable t => db.create [t]
  | .dropTable name => db.drop name
  | .renameTable oldName newName => db.rename oldName newName
  | .addColumn .. | .dropColumn .. | .addIndex .. | .dropIndex ..
  | .transformRows .. | .rawSql .. => db

/-- Layout-only effect of a sequence of `MigrationOp`s on held table names. -/
def applyLayoutAll (ops : List MigrationOp) (db : Db) : Db :=
  ops.foldl applyLayout db

/-- Pure Lean `Db` transition for one `MigrationOp` given the current `schema`. -/
def applyDb (schema : Schema) (db : Db) : MigrationOp → Db
  | .createTable t => db.create [t]
  | .dropTable name => db.drop name
  | .renameTable oldName newName => db.rename oldName newName
  | .addColumn table _ default => Db.mapRows table (· ++ [default]) db
  | .dropColumn table col =>
    match (schema.find? (·.name == table)).bind fun t => t.columns.findIdx? (·.name == col) with
    | some pos => Db.mapRows table (·.eraseIdx pos) db
    | none => db
  | .addIndex .. | .dropIndex .. => db
  | .transformRows table fn _ _ => Db.mapRows table fn db
  | .rawSql _ _ leanStep =>
    { tables := db.tables.map fun (n, _) => (n, (leanStep db).rows n) }

/-- Pure Lean `Db` transition for a sequence of `MigrationOp`s, threading the evolving schema. -/
def applyAllGo (schema : Schema) (db : Db) : List MigrationOp → Db
  | [] => db
  | op :: rest => applyAllGo (applySchema schema op) (applyDb schema db op) rest

def applyAll (before : Schema) (ops : List MigrationOp) (db : Db) : Db :=
  applyAllGo before db ops

def indexColsSql (schema : Schema) (table : String) (idx : Index) : String :=
  match schema.find? (·.name == table) with
  | some t => ", ".intercalate (idx.columns.map (Ddl.colName t))
  | none => ", ".intercalate (idx.columns.map fun n => Ddl.quote s!"col_{n}")

/-- Compile one `MigrationOp` to PostgreSQL SQL statements given the current `schema`. -/
def postgresStmts (schema : Schema) : MigrationOp → List String
  | .createTable t => Ddl.postgresTableStmts t
  | .dropTable name => [s!"DROP TABLE {Ddl.quote name}"]
  | .renameTable oldName newName => [s!"ALTER TABLE {Ddl.quote oldName} RENAME TO {Ddl.quote newName}"]
  | .addColumn table col default =>
    let defClause := if default == .null then "" else s!" DEFAULT {Ddl.postgresLiteral default}"
    [s!"ALTER TABLE {Ddl.quote table} ADD COLUMN {Ddl.postgresColumn col}{defClause}"]
  | .dropColumn table col => [s!"ALTER TABLE {Ddl.quote table} DROP COLUMN {Ddl.quote col}"]
  | .addIndex table idx concurrently =>
    let uniq := if idx.unique then "UNIQUE " else ""
    let conc := if concurrently then "CONCURRENTLY " else ""
    let idxName := Ddl.quote (Ddl.indexSqlName table idx.name)
    let cols := indexColsSql schema table idx
    [s!"CREATE {uniq}INDEX {conc}{idxName} ON {Ddl.quote table} ({cols})"]
  | .dropIndex table name concurrently =>
    let conc := if concurrently then "CONCURRENTLY " else ""
    let idxName := Ddl.quote (Ddl.indexSqlName table name)
    [s!"DROP INDEX {conc}{idxName}"]
  | .transformRows _ _ pgSql _ => MigrationText.statements pgSql
  | .rawSql pgSql _ _ => MigrationText.statements pgSql

/-- Compile one `MigrationOp` to SQLite SQL statements given the current `schema`. -/
def sqliteStmts (schema : Schema) : MigrationOp → List String
  | .createTable t => Ddl.sqliteTableStmts t
  | .dropTable name => [s!"DROP TABLE {Ddl.quote name}"]
  | .renameTable oldName newName => [s!"ALTER TABLE {Ddl.quote oldName} RENAME TO {Ddl.quote newName}"]
  | .addColumn table col default =>
    let defClause := if default == .null then "" else s!" DEFAULT {Ddl.sqliteLiteral default}"
    let check := if col.ty == .bool then s!" CHECK ({Ddl.quote col.name} IN (0, 1))" else ""
    let notNull := if col.nullable then "" else " NOT NULL"
    [s!"ALTER TABLE {Ddl.quote table} ADD COLUMN {Ddl.quote col.name} {Ddl.sqliteTy col.ty}{notNull}{defClause}{check}"]
  | .dropColumn table col => [s!"ALTER TABLE {Ddl.quote table} DROP COLUMN {Ddl.quote col}"]
  | .addIndex table idx _ =>
    let uniq := if idx.unique then "UNIQUE " else ""
    let idxName := Ddl.quote (Ddl.indexSqlName table idx.name)
    let cols := indexColsSql schema table idx
    [s!"CREATE {uniq}INDEX {idxName} ON {Ddl.quote table} ({cols})"]
  | .dropIndex table name _ =>
    let idxName := Ddl.quote (Ddl.indexSqlName table name)
    [s!"DROP INDEX {idxName}"]
  | .transformRows _ _ _ sqSql => MigrationText.statements sqSql
  | .rawSql _ sqSql _ => MigrationText.statements sqSql

def compileGo (emit : Schema → MigrationOp → List String) (schema : Schema)
    (acc : List String) (noTx : Bool) : List MigrationOp → CompiledSql
  | [] => { statements := acc, noTransaction := noTx }
  | op :: rest =>
    compileGo emit (applySchema schema op) (acc ++ emit schema op)
      (noTx || requiresNoTransaction op) rest

/-- Compile a sequence of `MigrationOp`s to PostgreSQL SQL (and non-transactional flag). -/
def compilePostgres (ops : List MigrationOp) (before : Schema := []) : CompiledSql :=
  compileGo postgresStmts before [] false ops

/-- Compile a sequence of `MigrationOp`s to SQLite SQL. -/
def compileSqlite (ops : List MigrationOp) (before : Schema := []) : CompiledSql :=
  { statements := (compileGo sqliteStmts before [] false ops).statements, noTransaction := false }

theorem holds_applyDb (schema : Schema) (db : Db) (op : MigrationOp) (name : String) :
    (applyDb schema db op).holds name = (applyLayout db op).holds name := by
  cases op with
  | createTable t => rfl
  | dropTable n => rfl
  | renameTable o n => rfl
  | addColumn table col default =>
    simp only [applyDb, applyLayout, Db.mapRows, Db.setRows, Db.holds, List.any_map]
    congr 1
    funext p
    dsimp only [Function.comp_apply]
    split <;> rfl
  | dropColumn table col =>
    simp only [applyDb, applyLayout]
    split
    · simp only [Db.mapRows, Db.setRows, Db.holds, List.any_map]
      congr 1
      funext p
      dsimp only [Function.comp_apply]
      split <;> rfl
    · rfl
  | addIndex _ _ _ => rfl
  | dropIndex _ _ _ => rfl
  | transformRows table fn _ _ =>
    simp only [applyDb, applyLayout, Db.mapRows, Db.setRows, Db.holds, List.any_map]
    congr 1
    funext p
    dsimp only [Function.comp_apply]
    split <;> rfl
  | rawSql _ _ leanStep =>
    simp only [applyDb, applyLayout, Db.holds, List.any_map]
    rfl

private theorem holds_congr_layout {db₁ db₂ : Db}
    (h : ∀ n, db₁.holds n = db₂.holds n) (op : MigrationOp) (name : String) :
    (applyLayout db₁ op).holds name = (applyLayout db₂ op).holds name := by
  cases op with
  | createTable t =>
    simp only [applyLayout, Db.create, Db.holds, List.any_append, List.any_map]
    have h1 := h name
    have h2 := h t.name
    simp only [Db.holds] at h1 h2
    rw [h1, show ([t].map (·.name)).eraseDups = [t.name] from rfl]
    simp [h2]
  | dropTable n =>
    simp only [applyLayout, Db.drop, Db.holds]
    by_cases heq : n == name
    · simp only [beq_iff_eq] at heq; subst heq
      have hf : ∀ l : List (String × List Row), (l.filter (·.1 != n)).any (·.1 == n) = false := by
        intro l; induction l with
        | nil => rfl
        | cons x xs ih =>
          simp only [List.filter_cons]
          by_cases hx : x.1 != n
          · simp only [hx, ↓reduceIte, List.any_cons, ih, Bool.or_false]
            simpa [bne_iff_ne] using hx
          · simp [hx, ih]
      rw [hf, hf]
    · have hf : ∀ l : List (String × List Row),
          (l.filter (·.1 != n)).any (·.1 == name) = l.any (·.1 == name) := by
        intro l; induction l with
        | nil => rfl
        | cons x xs ih =>
          simp only [List.filter_cons]
          by_cases hx : x.1 != n
          · simp [hx, ih]
          · have hxn : x.1 = n := by simpa using hx
            have hne : (x.1 == name) = false := by rw [hxn]; exact Bool.eq_false_iff.mpr heq
            simp [hx, hne, ih]
      rw [hf, hf]
      exact h name
  | renameTable o n =>
    simp only [applyLayout, Db.rename]
    rw [h o]
    split
    · exact h name
    · rename_i hcond
      simp only [Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true', not_or] at hcond
      have hne : o ≠ n := hcond.1
      have ho2 : db₂.holds o = true := by
        cases h2 : db₂.holds o
        · exact absurd h2 hcond.2
        · rfl
      have ho1 : db₁.holds o = true := by rw [h o, ho2]
      have hf : ∀ db : Db, db.holds o = true →
          ({ tables := (db.tables.filter (·.1 != n)).map fun (k, rs) =>
              if k == o then (n, rs) else (k, rs) } : Db).holds name =
          if name == n then true else if name == o then false else db.holds name := by
        intro db hdb
        unfold Db.holds
        simp only [List.any_map]
        apply Bool.eq_iff_iff.mpr
        simp only [List.any_eq_true, List.mem_filter, Function.comp_apply, bne_iff_ne, beq_iff_eq]
        constructor
        · rintro ⟨⟨k, rs⟩, ⟨hmem, hkn⟩, hmatch⟩
          by_cases hko : k = o
          · simp only [hko, ↓reduceIte] at hmatch
            subst hmatch
            simp
          · simp only [hko, ↓reduceIte] at hmatch
            subst hmatch
            simp only [hkn, hko, ↓reduceIte]
            exact List.any_eq_true.mpr ⟨(k, rs), hmem, beq_self_eq_true k⟩
        · intro hr
          by_cases hnn : name = n
          · subst hnn
            obtain ⟨⟨k, rs⟩, hmem, hko⟩ := List.any_eq_true.mp hdb
            simp only [beq_iff_eq] at hko
            exact ⟨(k, rs), ⟨hmem, by rw [hko]; exact hne⟩, by simp [hko]⟩
          · simp only [hnn, ↓reduceIte] at hr
            by_cases hno : name = o
            · subst hno; simp at hr
            · simp only [hno, ↓reduceIte] at hr
              obtain ⟨⟨k, rs⟩, hmem, hkm⟩ := List.any_eq_true.mp hr
              simp only [beq_iff_eq] at hkm
              subst hkm
              exact ⟨(k, rs), ⟨hmem, hnn⟩, by simp [hno]⟩
      rw [hf db₁ ho1, hf db₂ ho2, h name]
  | _ => exact h name

theorem holds_applyAll (before : Schema) (ops : List MigrationOp) (db : Db) (name : String) :
    (applyAll before ops db).holds name = (applyLayoutAll ops db).holds name := by
  unfold applyAll applyLayoutAll
  suffices ∀ (s : Schema) (d₁ d₂ : Db), (∀ n, d₁.holds n = d₂.holds n) →
      ∀ n, (applyAllGo s d₁ ops).holds n = (ops.foldl applyLayout d₂).holds n from
    this before db db (fun _ => rfl) name
  induction ops with
  | nil => intro s d₁ d₂ h n; exact h n
  | cons op rest ih =>
    intro s d₁ d₂ h n
    simp only [applyAllGo, List.foldl_cons]
    apply ih
    intro k
    rw [holds_applyDb]
    exact holds_congr_layout h op k

end MigrationOp

/-- A migration as Lean sees it. -/
structure Migration where
  /-- The name of its file, which a store records it under. -/
  name : String
  /-- The tables it makes or changes, as they are after it (or the schema before, when `ops` is set). -/
  tables : Schema := []
  /-- The rows of each table after it, from the database before it, which holds each table of
  `tables`, empty if it did not hold it. -/
  rows : Db → Db := id
  /-- Optional typed operations (`MigrationOp`) this migration runs. When `some os`, `apply`,
  `schema`, PostgreSQL SQL, and SQLite SQL all derive from `os`. -/
  ops : Option (List MigrationOp) := none

namespace Migration

variable (m : Migration)

/-- Construct a `Migration` from a typed list of `MigrationOp`s as the single source of truth
for PostgreSQL SQL, SQLite SQL, and Lean proofs/in-memory runs. -/
def ofOps (name : String) (ops : List MigrationOp) (before : Schema := []) : Migration :=
  { name, tables := before, ops := some ops }

/-- Alias for `ofOps`: build a migration from a typed `MigrationOp` sequence. -/
abbrev fromOps := @ofOps

/-- Escape hatch: build a migration from raw PostgreSQL and SQLite SQL statements plus an optional
pure Lean `Db → Db` step via `MigrationOp.rawSql`. -/
def ofRawSql (name pgSql sqSql : String) (leanStep : Db → Db := id) (before : Schema := []) :
    Migration :=
  ofOps name [.rawSql pgSql sqSql leanStep] before

/-- Canonical `MigrationOp` representation of any `Migration` (preserving `ops` directly when set,
or lowering legacy `{ tables, rows }` shims into `.createTable` + `.rawSql`). -/
def toOps : List MigrationOp :=
  match m.ops with
  | some os => os
  | none => m.tables.map .createTable ++ [.rawSql "" "" m.rows]

/-- Compile a migration to PostgreSQL SQL through `MigrationOp.compilePostgres`. -/
def postgresCompiled (before : Schema := m.tables) : CompiledSql :=
  MigrationOp.compilePostgres m.toOps before

/-- Compile a migration to SQLite SQL through `MigrationOp.compileSqlite`. -/
def sqliteCompiled (before : Schema := m.tables) : CompiledSql :=
  MigrationOp.compileSqlite m.toOps before

/-- Pair `(name, postgresSqlText)` ready to pass to `Postgres.Typed.migrateOnce` / `prepare`. -/
def postgresFile (before : Schema := m.tables) : String × String :=
  (m.name, (m.postgresCompiled before).text)

/-- Pair `(name, sqliteSqlText)` ready to pass to `Sqlite.Database.open`. -/
def sqliteFile (before : Schema := m.tables) : String × String :=
  (m.name, (m.sqliteCompiled before).text)

/-- The layout effect of `m` on the tables held by `db`. -/
def applyLayout (db : Db) : Db :=
  match m.ops with
  | none => db.create m.tables
  | some os => MigrationOp.applyLayoutAll os db

/-- The database after the migration: the tables of the database before, with those it makes
(or drops/renames via `ops`), each holding the rows `rows` or `ops` gives it. -/
def apply (db : Db) : Db :=
  match m.ops with
  | none =>
    let made := db.create m.tables
    { tables := made.tables.map fun (name, _) => (name, (m.rows made).rows name) }
  | some os =>
    MigrationOp.applyAll m.tables os db

/-- The schema after the migration: for classic migrations, the tables of `before` it does not
name then its own; for `ofOps` migrations, `MigrationOp.applySchemaAll`. -/
def schema (before : Schema) : Schema :=
  match m.ops with
  | none => before.filter (fun t => !m.tables.any (·.name == t.name)) ++ m.tables
  | some os => MigrationOp.applySchemaAll os before

/-- Compile a sequence of `Migration`s into `(name, postgresSqlText)` pairs, threading the
evolving schema from `before`. -/
def postgresFiles : List Migration → (before : Schema := []) → List (String × String)
  | [], _ => []
  | m :: ms, before => m.postgresFile before :: postgresFiles ms (m.schema before)

/-- Compile a sequence of `Migration`s into `(name, sqliteSqlText)` pairs, threading the
evolving schema from `before`. -/
def sqliteFiles : List Migration → (before : Schema := []) → List (String × String)
  | [], _ => []
  | m :: ms, before => m.sqliteFile before :: sqliteFiles ms (m.schema before)

/-- **The obligation of a migration.** Every database `before` holds of, migrated, is one
`after` holds of. -/
def Keeps (before after : Db → Prop) : Prop := ∀ db, before db → after (m.apply db)

/-- The migration that adds the column `c` to the table `before`, after its columns, holding
`value` in every row: `ALTER TABLE … ADD COLUMN … DEFAULT …`. -/
def addColumn (name : String) (before : Table) (c : Column) (value : Value) : Migration :=
  { name, tables := [{ before with columns := before.columns ++ [c] }]
    rows := Db.mapRows before.name (· ++ [value]) }

theorem holds_apply (db : Db) (name : String) :
    (m.apply db).holds name = (m.applyLayout db).holds name := by
  cases hm : m.ops with
  | none =>
    simp only [apply, applyLayout, hm, Db.holds, List.any_map]
    rfl
  | some os =>
    simp only [apply, applyLayout, hm]
    exact MigrationOp.holds_applyAll m.tables os db name

/-! ## The plan of a start -/

/-- What a start does with its migrations, from what its store records of those that ran. -/
inductive Plan where
  | refused (why : List String)
  /-- Record the hash of each migration recorded without one, then run and record the others. -/
  | run (fill : List (String × String)) (pending : List (String × String))
  deriving DecidableEq, Repr

def editedMessage (name : String) : String :=
  s!"migration {name} is not the text that ran: a migration that ran may not change, so make the \
    change a new migration"

/-- A migration recorded without a hash, by an instance from before hashes were recorded, is
taken to have run as its text is now. -/
def plan (digest : String → String) (recorded : List (String × Option String))
    (files : List (String × String)) : Plan :=
  let edited := files.filter fun (name, text) => match recorded.lookup name with
    | some (some hash) => hash != digest text
    | some none | none => false
  if edited.isEmpty then
    .run (files.filterMap fun (name, text) =>
        if recorded.lookup name == some none then some (name, digest text) else none)
      (MigrationText.pending (recorded.map (·.1)) files)
  else .refused (((edited.map (·.1)).mergeSort fun a b => decide (a ≤ b)).map editedMessage)

end Migration

end Lanes.Db
