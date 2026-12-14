# What is proved of `site`

The receipt of this application, written from its built modules by
`lake exe lanesReach --app <dir> --receipt --write`. Do not edit it: `lake exe lanesReach --app <dir>`
fails when it is not what that command writes.

Of what the application does, only what the statements of section 4 say is proved. Anything
else is at most model-checked or tested, and this file does not say which. Nor does it show the
models of outside services the theorems are about, or the IO the application gives its routes
and workers.

## 1. Writes: `App.Writes` and its commands
- No `App.Writes` is reached from `main`.
- Nothing writes to the store outside an `App.Writes`.

Commands (the top-level write transactions):
- No reached definition of the application is a write transaction.

## 2. Migrations that change rows (run at start, outside `App.Writes`)
- No reached definition changes or drops rows in a migration.

## 3. Routes
- `Site.Web.exportRouter` (`Site/Web.lean`)
  - GET `/` (`home`): anonymous
  - GET `/about` (`about`): anonymous
  - GET `/posts/:any` (`post`): anonymous
  - GET `/style.css` (`assets`): anonymous
  - Auth scheme in `Site.Web.exportRouter`: none (no request is logged in)
- `Site.Web.router` (`Site/Web.lean`)
  - GET `/` (`home`): anonymous
  - GET `/about` (`about`): anonymous
  - GET `/posts/:any` (`post`): anonymous
  - POST `/theme` (`theme`): anonymous, CSRF checked
  - GET `/style.css` (`assets`): anonymous
  - Auth scheme in `Site.Web.subRouter`: none (no request is logged in)

## 4. Gated theorems (statements, without proofs)
- `Site.Web.router_routesDisjoint`: **No two routes answer one request or share a name, and the sub-router's name is its own**: what a server checks before it starts, proved, so a route or a sub-router copied under a name already there does not build.
  ```lean
  ∀ (s : Site.Web.Settings), Lanes.Http.Router.routesDisjoint (Site.Web.router s) = true
  ```
- `Site.Web.exportRouter_routesDisjoint`: The static host's router passes the same check, so `--export` does not fail for two of its routes answering one path.
  ```lean
  Lanes.Http.Router.routesDisjoint Site.Web.exportRouter = true
  ```
- `Site.Web.router_enforces_csrf`: **Every state-changing request needs the same origin**: whatever its path, a request of a mutating method that fails `sameOrigin s.origin` is answered without running a handler.
  ```lean
  ∀ (s : Site.Web.Settings) (req : Lanes.Http.Request),
    req.method.isMutating = true →
      req.sameOrigin s.origin = false →
        Lanes.Db.Workflow.Of.isDone (Lanes.Http.Router.decide (Site.Web.router s) req) = true
  ```
- `Site.Web.home_shows`: **The home page is in the theme the reader's cookie carries**: the router mounts the home endpoint that answers each request with its page in the preferences `readPrefs` reads from it, and to a request with a cookie the site sealed for `prefs`, not yet expired, that page is the home page rendered for `prefs`, answered `200`.
  ```lean
  ∀ (s : Site.Web.Settings) {now_s exp : Nat} {req : Lanes.Http.Request}
    {prefs : Site.Web.SessionPrefs} {token : String},
    Site.Web.prefsBox.box s.keys exp prefs = some token →
      now_s < exp →
        req.cookie? (Site.Web.prefsCookieName s.secure) = some token →
          (Site.Web.subRouter s).mountEndpoint
                (Lanes.Http.Endpoint.read "home" Site.Web.Routes.home Lanes.Http.Access.anon
                  (fun r ↦
                    pure
                      (Site.Web.Here.response
                        (Site.Web.readPrefs s r.arrived_s (r.request Unit)) Site.Web.Host.server
                        Site.Web.Here.home))
                  none ⋯) ∈
              Lanes.Http.Router.endpoints (Site.Web.router s) ∧
            Site.Web.Here.response (Site.Web.readPrefs s now_s req) Site.Web.Host.server
                Site.Web.Here.home =
              Lanes.Http.Response.html (Site.Web.HomePage prefs Site.Web.Host.server).document
  ```
- `Site.Web.router_405_on_wrong_method`: **A method a path does not allow is answered `405 Method Not Allowed`**: whatever its path, a request whose path some route serves, but by none of the request's method, is answered `405` at once, without running a handler.
  ```lean
  ∀ (s : Site.Web.Settings) (req : Lanes.Http.Request),
    Lanes.Http.Router.allowedMethods (Site.Web.router s) req.path ≠ [] →
      ¬req.method ∈ Lanes.Http.Router.allowedMethods (Site.Web.router s) req.path →
        ∃ resp,
          Lanes.Http.Router.decide (Site.Web.router s) req =
              Lanes.Db.Workflow.Of.done (Lanes.Http.RouteResult.response Empty Empty resp) ∧
            resp.status = 405
  ```
- `Site.Web.theme_toggles`: **`POST /theme` switches the theme the cookie carries**: with a cookie the site sealed for `prefs`, not yet expired, and a token for the other theme that fits a cookie (`hnext`), the handler answers the redirect back to the page its form names with a cookie of the site's name, which a later request carrying it, before it expires, reads as the other theme.
  ```lean
  ∀ (s : Site.Web.Settings) {now_s exp : Nat} {req : Lanes.Http.Request}
    {prefs : Site.Web.SessionPrefs} {token next : String},
    Site.Web.prefsBox.box s.keys exp prefs = some token →
      now_s < exp →
        req.cookie? (Site.Web.prefsCookieName s.secure) = some token →
          Site.Web.prefsBox.box s.keys (now_s + Site.Web.prefsTtl_s)
                { theme := prefs.theme.toggle } =
              some next →
            ∃ c,
              Site.Web.theme s now_s req =
                  (Site.Web.Here.redirect req (Site.Web.backOf req)).setCookie c ∧
                c.name = Site.Web.prefsCookieName s.secure ∧
                  ∀ (later : Nat) (req' : Lanes.Http.Request),
                    later < now_s + Site.Web.prefsTtl_s →
                      req'.cookie? c.name = some c.value →
                        Site.Web.readPrefs s later req' = { theme := prefs.theme.toggle }
  ```

## 5. The propositions those statements name
- None.

Sections 4 and 5 print with the notation of Lean and Lanes only.

## 6. Unproved library code `main` reaches (sections of Lanes' `TRUST.md`)
- The C
- TLS
- Authenticated encryption
- The server on loops
- Serving with a store
- Live routes served
- The store in memory
- The worker of a jobs table
- A hint to wake one waiter
- What the server tells its operators
- A deadline, resolver, and connection pool on network work
- Waiting for a stop signal
- Wall clock and randomness
- Writing log lines
- Reading the environment
- The HTTP wire format
- The template macro
- Unproved runtime and PostgreSQL state-machine modules
