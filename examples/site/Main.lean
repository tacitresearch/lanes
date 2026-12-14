import Site.Serve

/-! `site [port]` or `site --export <dir>`. Runs with zero database (`Db.Choice.none`, no `--memory` or `DATABASE_URL`). -/

open Lanes Site in
def main : List String → IO UInt32
  -- An export signs nothing, so it reads no key and warns of none.
  | ["--export", dir] => Serve.exportToDir dir
  | "--export" :: _ => do
    IO.eprintln "usage: site --export <dir>"
    return 2
  | args => do
    -- One reader, so that `site --env-example` lists every variable the site reads.
    let (env, key) ← Environment.load (do
      let env ← App.envReader .server
      let key ← Environment.key? "SITE_COOKIE_KEY"
        (doc := "Key of the preference cookies, at least 32 bytes of text; unset, one is made at each start.")
      return (env, key)) "site" args
    App.run (Serve.appConfig (.of (← App.keyOrFresh "site" "SITE_COOKIE_KEY" key)) (some env)) args
