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
  -- The origin `App.run` serves at, which the sign-in's redirects name.
  match App.publicOrigin App.serverConfig s.env args with
  | .error why => IO.eprintln s!"shelf: {why}"; return 2
  | .ok origin =>
    let signIn ← OAuth.SignIn.start (s.signIn origin)
    App.run { Serve.app s origin signIn with stores := [Postgres.App.store, Sqlite.App.store] } args
