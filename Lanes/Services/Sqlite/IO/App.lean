/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes
public import Lanes.Services.Postgres
public import Lanes.Services.Sqlite.IO.Database

/-!
All-in-one binary entry point (`Lanes.App.run`) supporting `--memory`, `DATABASE_URL=sqlite:PATH`,
and PostgreSQL (`DATABASE_URL` / `PG*` / `LANES_DB_*`), deriving initial migrations and live tables
directly from the declared `Db.Schema`.
-/

@[expose] public section

namespace Lanes.App

private def fail (appName : String) (ps : List String) : IO UInt32 := do
  for p in ps do IO.eprintln s!"{appName}: {p}"
  return 1

/-- Open the selected store (`--memory`, `sqlite:PATH`, or PostgreSQL), verify/migrate `schema`,
and serve `mkRouter` on per-core event loops until signaled to stop. -/
@[no_expose] def run {S E : Type} [Db.Tables S] {Cmd : Type → Type} {Ext : Type → Type}
    (appName : String) (schema : Db.Schema)
    (mkRouter : String → Http.Router (Db.QueryM S E) Cmd Ext E)
    (handler : Db.CmdHandler S E Cmd)
    (args : List String)
    (liveTables : List String := schema.map (·.name))
    (postgresMigrations : List (String × String) := [("0001_schema.sql", Db.Ddl.postgresSchemaDdl schema)])
    (sqliteMigrations : List (String × String) := [("0001_schema.sql", Db.Ddl.sqliteSchemaDdl schema)])
    (kind : {R : Type} → Cmd R → String := fun _ => "txn")
    (defaultPort : UInt16 := 8080)
    (extraOpts : Http.EffectOptions Ext → Http.EffectOptions Ext := id) : IO UInt32 := do
  let env ← Environment.load Http.App.envReader appName
  let conninfo := (env.database.map (·.reveal)).getD ""
  let named ← Postgres.Client.named (if (Db.Choice.sqlite? conninfo).isSome then "" else conninfo)
  let counts ← Db.Counts.new
  let runStore rest store ann :=
    Http.App.runMain appName env rest store ann counts mkRouter handler.run kind defaultPort extraOpts
  match Db.Choice.of args conninfo named Postgres.Client.naming with
  | .error why => fail appName [s!"not started: {why}"]
  | .ok (.memory, rest) =>
    let mem ← Db.Memory.Database.new (counts := some counts)
    if let .error ps ← mem.declareSchema schema then return ← fail appName ps
    runStore rest (mem.store S E liveTables) { listen := mem.listen }
  | .ok (.sqlite path, rest) =>
    let sq ← Sqlite.Database.open path sqliteMigrations (counts := some counts)
    let ps ← (sq.prepareSchema schema).block
    unless ps.isEmpty do sq.close; return ← fail appName ps
    let code ← runStore rest (sq.store S E liveTables) { listen := sq.listen }
    sq.close; return code
  | .ok (.database, rest) =>
    let pg : Postgres.Database :=
      { pool := ← Postgres.Pool.new (← Postgres.Client.fromEnv conninfo)
        migrations := postgresMigrations, counts := some counts }
    let ps ← (pg.prepareSchema schema liveTables).block
    unless ps.isEmpty do Lanes.block pg.close; return ← fail appName ps
    let code ← runStore rest (pg.store S E liveTables) { listen := pg.listen }
    Lanes.block pg.close; return code

end Lanes.App
