import Shelf.Serve
import Lanes.Services.Postgres
import Lanes.Services.Sqlite

/-!
`shelf [--memory] [port]`. Serves the file shelf on `--memory`, `DATABASE_URL=sqlite:PATH`, or
PostgreSQL (`DATABASE_URL` / `PG*`), running `migrations` and verifying `ShelfDb.schema` before
listening. It reads `setup` from the environment and from `.env`, where the environment wins:
`shelf --env-example` prints the variables, and `.env.example` is that list.
-/

open Lanes Shelf

def main (args : List String) : IO UInt32 := do
  let s ← Environment.load setup "shelf" args
  let stores := [Postgres.App.store, Sqlite.App.store]
  match (App.Args.parse args).mode with
  | .workerOnly | .cli _ => App.run { Serve.workerApp s with stores } args
  | .serve =>
    let some signIn ← Serve.signIn s args | return 1
    App.run { Serve.app s signIn with stores } args
