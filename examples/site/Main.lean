import Site.Serve

/-!
`site [port]` or `site --export <dir>`. Serves with no database (`Db.Choice.none`: no `--memory`
and no `DATABASE_URL`), or writes the pages into `dir`. `site --env-example` prints the variables
it reads.
-/

open Lanes Site

def main : List String → IO UInt32
  -- An export signs nothing, so it reads no key and warns of none.
  | ["--export", dir] => Serve.exportToDir dir
  | "--export" :: _ => do
    IO.eprintln "usage: site --export <dir>"
    return 2
  | args => do
    let s ← Environment.load setup "site" args
    App.run (Serve.app s (← App.keyOrFresh "site" "SITE_COOKIE_KEY" s.cookieKey)) args
