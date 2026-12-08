/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes
public import Lanes.Services.Postgres.IO.Database

/-!
PostgreSQL `Lanes.App.StoreBackend` for `Lanes.App.withStore` and `Lanes.App.run`.
-/

@[expose] public section

namespace Lanes.Postgres.App

/-- Open PostgreSQL from `conninfo` / libpq environment variables, run `migrations`, verify
`schema`, run `body`, and always close the pool on exit. -/
def backend {S E : Type} [Db.Tables S]
    (schema : Db.Schema)
    (migrations : List (String × String) := [("0001_schema.sql", Db.Ddl.postgresSchemaDdl schema)])
    (source : IO (Option Postgres.Typed.Source) := pure none)
    (live : Postgres.Live.Reader.Config := {}) : Lanes.App.StoreBackend S E where
  named := fun s => Postgres.Client.named s
  naming := Postgres.Client.naming
  withOpened conninfo schema liveTables counts body := do
    let pg : Postgres.Database :=
      { pool := ← Postgres.Pool.new (← Postgres.Client.fromEnv conninfo)
        migrations, source := ← source, counts := some counts, live }
    let ps ← (pg.prepareSchema schema liveTables).block
    unless ps.isEmpty do
      Lanes.block pg.close
      return .error ps
    try return .ok (← body (pg.store S E liveTables) { listen := pg.listen })
    finally Lanes.block pg.close

end Lanes.Postgres.App
