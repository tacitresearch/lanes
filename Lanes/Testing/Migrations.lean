/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Db.Migration

/-! Whether an application's pinned migrations make the schema its code declares. -/

@[expose] public section

namespace Lanes.Testing

/-- Whether `migrations`, run from no tables, make the tables of `schema`, as many times each,
each with its columns, key and indexes, and each compiles to PostgreSQL and SQLite: a table the
code declares and no migration makes, or one a migration makes and the code no longer declares,
fails it. Whether a table is `live` is not compared: no migration says it, the code alone does.
Not checked: the sequence ids come from, and what the SQL says beyond being there; a store
checks both as it starts (`Postgres.Database.prepareSchema`). Use it instead of comparing the
migrations' tables with the schema in an application's own tests. -/
def migrationsDeclare (migrations : List Db.Migration) (schema : Db.Sql.Schema) : Bool :=
  let stored (s : Db.Sql.Schema) := s.map ({ · with live := false })
  let made := stored (Db.Migration.runSchema migrations)
  let declared := stored schema
  made.length == declared.length && (made ++ declared).all fun t => made.count t == declared.count t
    && (Db.Migration.postgresFiles migrations).all (!·.2.isEmpty)
    && (Db.Migration.sqliteFiles migrations).all (!·.2.isEmpty)

end Lanes.Testing
