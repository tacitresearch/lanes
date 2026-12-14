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

/-- The site as `App.run` serves it under `s`, its cookies sealed under `key`: pure, so the tests
serve what `main` serves. -/
def app (s : Setup) (key : Hmac.Key) : App.Config Unit Empty Db.NoCmd :=
  { name := "site", writes := App.Writes.unit, env := some s.env
    router := fun origin => Web.router { keys := .of key, origin } }

end Site.Serve
