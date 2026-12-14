import Shelf.Migrations
import Shelf.Serve
import Lanes.Services.Postgres
import Lanes.Services.Sqlite

/-!
`shelf [--memory] [port]`. Serves the file shelf with OAuth/OIDC sign-in and direct-to-S3
presigned uploads, running `migrations` and verifying `ShelfDb.schema` before listening.
-/

open Lanes Shelf

def main (args : List String) : IO UInt32 := do
  let s ← Environment.load setup "shelf" args
  -- One server for `Setup.boot` and `App.run`, so the redirect URLs are for the origin served.
  let server := App.serverConfig
  let boot ← match s.boot server args with
    | .ok boot => pure boot
    | .error why => IO.eprintln s!"shelf: {why}"; return 2
  let signIn ← OAuth.SignIn.start boot.signIn
  App.run
    { name := "shelf"
      migrations
      writes := writes {}
      server
      router := fun origin => router { boot.settings with origin } boot.signIn {}
      call := performCall boot.settings signIn
      stores := [Postgres.App.store, Sqlite.App.store]
      env := some s.env }
    args
