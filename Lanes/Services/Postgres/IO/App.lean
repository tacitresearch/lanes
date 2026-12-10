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

private def migrationCreatesSeq (seq : Postgres.Sql.Sequence) (op : Db.MigrationOp) : Bool :=
  match op with
  | .createSequence name _ => name == seq.name
  | .rawSql pgSql _ _ => (pgSql.splitOn seq.name).length > 1
  | .createTable _ | .dropTable _ | .renameTable _ _ | .addColumn .. | .dropColumn _ _
  | .addIndex .. | .dropIndex .. | .transformRows .. => false

/-- Open PostgreSQL from `conninfo` / libpq environment variables, compile and run `migrations`,
verify `schema`, run `body`, and always close the pool on exit. `pool.max` is raised, if it must
be, to one connection for each of the server's cores and one for the runner (`Typed.fitMax`).
`sequence` defaults to `some {}`, wiring `DbM.freshId` automatically whenever `migrations` creates
the sequence (`MigrationOp.createSequence`). -/
@[no_expose] def backend {S E : Type} [Db.Tables S]
    (sequence : Option Postgres.Sql.Sequence := some {})
    (live : Postgres.Live.Reader.Config := {})
    (pool : Lanes.Pool.Config := {})
    (allowExtraColumns : Bool := false) : Lanes.App.StoreBackend S E where
  serves := .database
  named := fun s => Postgres.Client.named s
  naming := Postgres.Client.naming
  withOpened conninfo schema migrations liveTables counts cores body := do
    let migs := Db.Migration.postgresFiles migrations
    let hasSeq (seq : Postgres.Sql.Sequence) : Bool :=
      migrations.any fun m => m.ops.any (migrationCreatesSeq seq)
    let source := (sequence.filter hasSeq).map fun seq => ({ sequence := seq } : Postgres.Typed.Source)
    let max := Postgres.Typed.fitMax pool.max 1 cores
    let pg ← Postgres.Database.open
      { pool := ← Postgres.Pool.new (← Postgres.Client.fromEnv conninfo) { pool with max }
        runner_max := 1, migrations := migs, source, counts := some counts, live, allowExtraColumns }
    let ps ← (pg.prepareSchema schema liveTables).block
    unless ps.isEmpty do
      Lanes.block pg.close
      return .error ps
    try return .ok (← body (pg.store S E liveTables) { listen := pg.listen })
    finally Lanes.block pg.close

end Lanes.Postgres.App
