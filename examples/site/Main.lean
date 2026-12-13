import Site.Serve

/-! `site [port]` or `site --export <dir>`. Runs with zero database (`Db.Choice.none`, no `--memory` or `DATABASE_URL`). -/

open Lanes Site in
def main (args : List String) : IO UInt32 := do
  let given ← Environment.load (Environment.key? "SITE_COOKIE_KEY"
    (doc := "Key of the preference cookies, at least 32 bytes of text; unset, one is made at each start.")) "site"
  let key ← match given, args with
    | some key, _ => pure key
    -- An export signs nothing.
    | none, "--export" :: _ => Hmac.Key.fresh
    | none, _ => App.keyOrFresh "site" "SITE_COOKIE_KEY" none
  Serve.run (.of key) args
