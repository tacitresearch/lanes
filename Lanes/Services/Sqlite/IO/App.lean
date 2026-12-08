/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes
public import Lanes.Services.Sqlite.IO.Database

/-!
SQLite `Lanes.App.StoreBackend` for `Lanes.App.withStore` and `Lanes.App.run`.
-/

@[expose] public section

namespace Lanes.Sqlite.App

/-- Open a SQLite database file, run `migrations`, verify `schema`, run `body`, and always close
the database on exit. -/
def backend {S E : Type} [Db.Tables S]
    (schema : Db.Schema)
    (migrations : List (String × String) := [("0001_schema.sql", Db.Ddl.sqliteSchemaDdl schema)]) :
    Lanes.App.StoreBackend S E where
  serves := .sqlite
  withOpened path schema liveTables counts _cores body := do
    let sq ← Sqlite.Database.open path migrations (counts := some counts)
    let ps ← (sq.prepareSchema schema).block
    unless ps.isEmpty do
      sq.close
      return .error ps
    try return .ok (← body (sq.store S E liveTables) { listen := sq.listen })
    finally sq.close

end Lanes.Sqlite.App
