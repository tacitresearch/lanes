import Lanes

/-!
# Site configuration

What `site` reads once at start (`Setup`, by `setup`): the variables every Lanes binary reads
(`App.envReader`) and its own (`SITE_COOKIE_KEY`).
-/

namespace Site

open Lanes

/-- What `site` reads from its environment at start. -/
structure Setup where
  env : App.EnvConfig
  /-- The key preference cookies are sealed under; none when unset, and `Serve.app` seals under a key
  made at this start. -/
  cookieKey : Option Hmac.Key

open Environment in
/-- The reader of `Setup`: `site --env-example` prints the variables it reads. The site has no
store, so it reads no `DATABASE_URL` and no `LANES_LIVE_KEY` (`App.Uses.server`). -/
def setup : Reader Setup := do
  let env ← App.envReader .server
  let cookieKey ← key? "SITE_COOKIE_KEY"
    (doc := "Key of the preference cookies, at least 32 bytes of text; unset, one is made at each start.")
  return { env, cookieKey }

end Site
