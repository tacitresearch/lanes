import Chat.Migrations
import Chat.Web

/-! # Serving chat

The `App.Config` that `chat`'s `Setup` gives: pure, so the tests serve what `Main` serves.
`Main.lean` adds the database drivers and runs it. -/

namespace Chat.Serve

open Lanes

/-- `chat` as `App.run` serves it under `s`, with no database driver: `Main` adds them. -/
def app (s : Setup) : App.Config ChatDb ChatError Cmd :=
  { name := "chat", migrations, writes := writes s.config, router := Web.router
    env := some s.env }

end Chat.Serve
