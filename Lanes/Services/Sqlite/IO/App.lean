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

/-- Open a SQLite database file, compile and run `migrations`, verify `schema`, run `body`, and
always close the database on exit. -/
def backend {S E : Type} [Db.Tables S]
    (config : Sqlite.Config := {})
    (allowExtraColumns : Bool := false) : Lanes.App.StoreBackend S E where
  serves := .sqlite
  withOpened path schema migrations liveTables counts _cores body := do
    let migs := Db.Migration.sqliteFiles migrations
    let cfg := { config with allowExtraColumns := config.allowExtraColumns || allowExtraColumns }
    let sq ← Sqlite.Database.open path migs cfg (counts := some counts)
    let ps ← (sq.prepareSchema schema).block
    unless ps.isEmpty do
      sq.close
      return .error ps
    try return .ok (← body (sq.store S E liveTables) { listen := sq.listen })
    finally sq.close

end Lanes.Sqlite.App
