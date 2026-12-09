import Site.Web

/-! Serving `Site.Web` on `Db.Choice.none` (`App.Spec.unit`) or exporting its static pages to disk (`--export <dir>`). -/

namespace Site.Serve

open Lanes

def exportToDir (dir : System.FilePath) : IO Unit := do
  for (segs, bytes) in Web.exportFiles do
    let path := segs.foldl (· / ·) dir
    if let some parent := path.parent then
      IO.FS.createDirAll parent
    IO.FS.writeBinFile path bytes

def appConfig (keys : Auth.Keys) (env : Option App.EnvConfig := none) :
    App.Config Unit String Db.NoCmd :=
  { name := "site", spec := App.Spec.unit, router := Web.router keys, env }

def run (keys : Auth.Keys) (args : List String)
    (cfg : App.Config Unit String Db.NoCmd := appConfig keys) : IO UInt32 := do
  match args with
  | ["--export", dir] =>
    exportToDir dir
    return 0
  | "--export" :: _ =>
    IO.eprintln "usage: site --export <dir>"
    return 2
  | _ => App.run cfg args

end Site.Serve
