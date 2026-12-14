import Shop.Serve
import Lanes.Services.Postgres
import Lanes.Services.Sqlite

/-!
`shop [--memory] [port]` serves the shop; `shop --worker-only [port]` runs its charge worker and
pruner with no public route; `shop cli (status <order> | place <key> <order> <amount>)` runs one
command and exits. Each reads `Shop.setup` from the environment and `.env`, opens the store
(PostgreSQL by `DATABASE_URL` or libpq's variables, `DATABASE_URL=sqlite:PATH`, or `--memory`),
runs `Shop.migrations`, and refuses to start on a table that differs from `ShopDb.schema`.
-/

open Lanes Shop in
def main (args : List String) : IO UInt32 := do
  App.run (Serve.ofSetup (← Environment.load setup appName.val args)
    [Postgres.App.store, Sqlite.App.store]) args
