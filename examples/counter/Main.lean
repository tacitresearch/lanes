import Counter.Web
import Lanes.Services.Postgres
import Lanes.Services.Sqlite.IO.Database

/-!
`counter [--memory] [port]`. Serves on `--memory`, `DATABASE_URL=sqlite:PATH`, or PostgreSQL
(`DATABASE_URL` / `PG*` / `LANES_DB_*`), verifying `CounterDb.schema` before listening.
-/

open Lanes Counter

def fail (ps : List String) : IO UInt32 := do
  for p in ps do IO.eprintln s!"counter: {p}"
  return 1

def main (args : List String) : IO UInt32 := do
  let env ← Environment.load Http.App.envReader "counter"
  let conninfo := (env.database.map (·.reveal)).getD ""
  let named ← Postgres.Client.named (if (Db.Choice.sqlite? conninfo).isSome then "" else conninfo)
  let counts ← Db.Counts.new
  let runStore rest store ann :=
    Http.App.runMain "counter" env rest store ann counts (fun o => Web.router o) (cmdHandler {}).run Cmd.kind
  match Db.Choice.of args conninfo named Postgres.Client.naming with
  | .error why => fail [s!"not started: {why}"]
  | .ok (.memory, rest) =>
    let mem ← Db.Memory.Database.new (counts := some counts)
    if let .error ps ← mem.declareSchema CounterDb.schema then return ← fail ps
    runStore rest (mem.store CounterDb CounterError liveTables) { listen := mem.listen }
  | .ok (.sqlite path, rest) =>
    let sq ← Sqlite.Database.open path sqliteMigrations (counts := some counts)
    let ps ← (sq.prepareSchema CounterDb.schema).block
    unless ps.isEmpty do sq.close; return ← fail ps
    let code ← runStore rest (sq.store CounterDb CounterError liveTables) { listen := sq.listen }
    sq.close; return code
  | .ok (.database, rest) =>
    let pg : Postgres.Database :=
      { pool := ← Postgres.Pool.new (← Postgres.Client.fromEnv conninfo)
        migrations := postgresMigrations, counts := some counts }
    let ps ← (pg.prepareSchema CounterDb.schema liveTables).block
    unless ps.isEmpty do Lanes.block pg.close; return ← fail ps
    let code ← runStore rest (pg.store CounterDb CounterError liveTables) { listen := pg.listen }
    Lanes.block pg.close; return code
