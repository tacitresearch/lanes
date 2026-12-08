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
`schema`, run `body`, and always close the pool on exit. `pool.max` is raised, if it must be, to one
connection for each of the server's cores and one for the runner (`Typed.fitMax`). Pass `sequence := some {}` when
transactions call `DbM.freshId` to both create the sequence in the default DDL and wire its
id source. -/
def backend {S E : Type} [Db.Tables S]
    (_schema : Db.Schema)
    (migrations : Option (List (String × String)) := none)
    (sequence : Option Postgres.Sql.Sequence := none)
    (live : Postgres.Live.Reader.Config := {})
    (pool : Lanes.Pool.Config := {}) : Lanes.App.StoreBackend S E where
  serves := .database
  named := fun s => Postgres.Client.named s
  naming := Postgres.Client.naming
  withOpened conninfo schema liveTables counts cores body := do
    let seqs := match sequence with
      | some seq => [(seq.name, seq.block)]
      | none => []
    let migs := migrations.getD [("0001_schema.sql", Db.Ddl.postgresSchemaDdl schema seqs)]
    let source := sequence.map fun seq => ({ sequence := seq } : Postgres.Typed.Source)
    let max := Postgres.Typed.fitMax pool.max 1 cores
    let pg ← Postgres.Database.open
      { pool := ← Postgres.Pool.new (← Postgres.Client.fromEnv conninfo) { pool with max }
        runner_max := 1, migrations := migs, source, counts := some counts, live }
    let ps ← (pg.prepareSchema schema liveTables).block
    unless ps.isEmpty do
      Lanes.block pg.close
      return .error ps
    try return .ok (← body (pg.store S E liveTables) { listen := pg.listen })
    finally Lanes.block pg.close

end Lanes.Postgres.App
