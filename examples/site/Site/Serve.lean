import Site.Config
import Site.Web

/-! # Serving the site

The `App.Config` the site is served with on `Db.Choice.none` (`App.Writes.unit`), and the export
of its pages to disk (`--export <dir>`). -/

namespace Site.Serve

open Lanes

/-- Write `Web.exportFiles` into `dir`, which is new or empty, so that no page of an earlier export
is left in it: `1` and nothing written when `dir` holds something or a page is not served. -/
def exportToDir (dir : System.FilePath) : IO UInt32 := do
  if ← dir.pathExists then
    let empty ← if ← dir.isDir then (·.isEmpty) <$> dir.readDir else pure false
    if !empty then
      IO.eprintln s!"site: not exported: {dir} is not an empty directory"
      return 1
  match Web.exportFiles with
  | .error why =>
    IO.eprintln s!"site: not exported: {why}"
    return 1
  | .ok files =>
    for (segs, bytes) in files do
      let path := segs.foldl (· / ·) dir
      if let some parent := path.parent then
        IO.FS.createDirAll parent
      IO.FS.writeBinFile path bytes
    return 0

/-- A key made at this start, for `app` to fall back to. When `SITE_COOKIE_KEY` is unset it says so
on stderr, since a reader's theme is then forgotten at a restart and differs between replicas. -/
def freshKey (s : Setup) : IO Hmac.Key := do
  if s.cookieKey.isNone then
    IO.eprintln "site: SITE_COOKIE_KEY is not set: using a key made at this start, so a reader's \
      theme is forgotten at a restart and differs between replicas"
  Hmac.Key.fresh

/-- The site as `App.run` serves it under `s`: its cookies sealed under `SITE_COOKIE_KEY`, or under
`fresh` when that is unset. Pure, so the tests serve what `main` serves. -/
def app (s : Setup) (fresh : Hmac.Key) : App.Config Unit Empty Db.NoCmd :=
  { name := "site", writes := App.Writes.unit, env := some s.env
    router := fun origin => Web.router { keys := .of (s.cookieKey.getD fresh), origin } }

end Site.Serve
