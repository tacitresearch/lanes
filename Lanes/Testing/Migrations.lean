/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Db.Migration

/-! Whether an application's pinned migrations make the schema its code declares. -/

@[expose] public section

namespace Lanes.Testing

/-- Whether `migrations`, run from no tables, make the tables of `schema`, each with its
columns, key and indexes, and each compiles to PostgreSQL and SQLite: a table the code declares
and no migration makes, or one a migration makes and the code no longer declares, fails it.
Whether a table is `live` is not compared: no migration says it, the code alone does. -/
def migrationsDeclare (migrations : List Db.Migration) (schema : Db.Sql.Schema) : Bool :=
  let stored (s : Db.Sql.Schema) := s.map ({ · with live := false })
  let made := stored (Db.Migration.runSchema migrations)
  made.all (stored schema).contains && (stored schema).all made.contains
    && (Db.Migration.postgresFiles migrations).all (!·.2.isEmpty)
    && (Db.Migration.sqliteFiles migrations).all (!·.2.isEmpty)

end Lanes.Testing
