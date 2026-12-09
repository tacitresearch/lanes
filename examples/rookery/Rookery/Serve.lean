import Rookery.Web

/-! # Serving rookery: `Web.router` on per-core loops, its password work off them -/

namespace Rookery.Serve

open Lanes Lanes.Http Lanes.Db

def runPasswordExtIO (s : Web.Settings) {β : Type} (op : Web.PasswordExt β) : IO β := do
  let salt ← Random.randomBytes 16
  if h : salt.size = 16 then
    return Web.runPasswordExt s salt h op
  else
    return op.refused

def effectOptions (s : Web.Settings) (base : Http.ServeOptions Web.PasswordExt := {}) :
    Http.ServeOptions Web.PasswordExt :=
  { base with
    runExt := runPasswordExtIO s
    live :=
      { base.live with
        keys := if base.live.keys.isEmpty then s.keys.current :: s.keys.previous else base.live.keys
        origin := base.live.origin.orElse fun _ => some s.origin
        cookieSecure := base.live.cookieSecure || s.secure
        sessionOf := fun req =>
          (((Web.browserAuth s).authenticate req).map (·.sessionKey)).getD "" } }

end Rookery.Serve
