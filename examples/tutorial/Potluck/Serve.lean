import Potluck.Migrations
import Potluck.Web

/-! # Serving potluck

The `App.Config` that `potluck`'s `Setup` gives: pure, so the tests serve what `Main` serves.
`Main.lean` adds the database drivers and runs it. -/

namespace Potluck.Serve

open Lanes

/-- `potluck` as `App.run` serves it under `s`, with no database driver: `Main` adds them. -/
def app (s : Setup) : App.Config PotluckDb PotluckError Cmd :=
  { name := "potluck", migrations, writes := writes s.config, router := Web.router s.config
    env := some s.env }

end Potluck.Serve
