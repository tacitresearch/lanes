import Site.Serve

/-! `site [port]` or `site --export <dir>`. Runs with zero database (`Db.Choice.none`, no `--memory` or `DATABASE_URL`). -/

open Lanes Site in
def main (args : List String) : IO UInt32 := do
  let rawKey ← match ← Environment.load (Environment.secret? "SITE_COOKIE_KEY"
      (doc := "Secret key for AEAD session preference cookies (ephemeral per boot when unset).")) "site" with
    | some s => pure s.reveal.toUTF8
    | none => Random.randomBytes 32
  let keys := Auth.Keys.of (Hmac.Key.of rawKey)
  Serve.run keys args
