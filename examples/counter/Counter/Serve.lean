import Counter.Migrations
import Counter.Web

/-! # Serving counter

The `App.Config` that `counter`'s `Setup` gives: pure, so the tests serve what `Main` serves.
`Main.lean` adds the database drivers and runs it. -/

namespace Counter.Serve

open Lanes

/-- `counter` as `App.run` serves it under `s`, with no database driver: `Main` adds them. -/
def app (s : Setup) : App.Config CounterDb CounterError Cmd :=
  { name := "counter", migrations, writes := writes s.config, router := Web.router
    env := some s.env }

end Counter.Serve
