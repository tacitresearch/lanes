import Rookery.Web

/-! # Serving rookery: `Web.router` on per-core loops -/

namespace Rookery.Serve

open Lanes Lanes.Http Lanes.Db

def routerOptions (s : Web.Settings) (base : Http.RouterOptions := {}) :
    Http.RouterOptions :=
  { base with
    live :=
      { base.live with
        keys := if base.live.keys.isEmpty then s.keys.current :: s.keys.previous else base.live.keys
        origin := base.live.origin.orElse fun _ => some s.origin
        cookieSecure := base.live.cookieSecure || s.secure
        sessionOf := fun req =>
          (((Web.browserAuth s).authenticate req).map (·.sessionKey)).getD "" } }

end Rookery.Serve
