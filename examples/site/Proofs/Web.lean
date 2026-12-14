import Lanes.Proofs
import Site.Web

/-! The theorems of the site's routers and pages: what any request to `Web.router` is answered,
whatever its route, the page that shows the preference an encrypted cookie carries
(`Auth.Box.unbox?_box`), and the theme form that switches it. -/

namespace Site.Web

open Lanes Lanes.Http

/-- **No two routes answer one request or share a name, and the sub-router's name is its own**:
what a server checks before it starts, proved, so a route or a sub-router copied under a name
already there does not build. -/
theorem router_routesDisjoint (s : Settings) : (router s).routesDisjoint = true := rfl

/-- The static host's router passes the same check, so `--export` does not fail for two of its
routes answering one path. -/
theorem exportRouter_routesDisjoint : exportRouter.routesDisjoint = true := rfl

/-- **Every state-changing request needs the same origin**: whatever its path, a request of a
mutating method that fails `sameOrigin s.origin` is answered without running a handler. -/
theorem router_enforces_csrf (s : Settings) (req : Request)
    (hmut : req.method.isMutating = true) (hbad : req.sameOrigin s.origin = false) :
    ((router s).decide req).isDone = true := by
  -- No route is named: each endpoint a mutating method reaches checks CSRF, a fact of the
  -- sub-router computed by `rfl` (`SubRouter.mutatingChecksCsrf`), so a route added changes no proof.
  refine Router.forall_mutating_routes _ req hmut (Router.forall_mem_of fun sub hsub ep hep hm => ?_)
  simp only [List.mem_singleton] at hsub
  subst hsub
  rw [Router.normalizeReq_strict (router s) req] at hm ⊢
  exact .inr (SubRouter.csrf_of_mem_mount _ rfl hep hmut hm
    (by simp [subRouter, AuthScheme.checkCsrf, AuthScheme.extract, defaultCheckCsrf, hbad]))

/-- **A method a path does not allow is answered `405 Method Not Allowed`**: whatever its path, a
request whose path some route serves, but by none of the request's method, is answered `405` at
once, without running a handler. -/
theorem router_405_on_wrong_method (s : Settings) (req : Request)
    (hserved : (router s).allowedMethods req.path ≠ [])
    (hnot : req.method ∉ (router s).allowedMethods req.path) :
    ∃ resp, (router s).decide req = .done (.response resp) ∧ resp.status = 405 := by
  refine ⟨_, Router.methodNotAllowed_405 _ req hnot (by simpa using hserved)
    (hnotRedir := TrailingSlashPolicy.redirectTarget?_strict req)
    (hnotSubPre := Router.subPreflight?_eq_none _ req rfl), ?_⟩
  simp [router, Cors.applyOpt]

/-- A request carrying the cookie the site sealed for `prefs`, not yet expired, is read as
`prefs`. -/
theorem readPrefs_sealed (s : Settings) {now_s exp : Nat} {req : Request} {prefs : SessionPrefs}
    {token : String} (hbox : prefsBox.box s.keys exp prefs = some token) (hlive : now_s < exp)
    (hcookie : req.cookie? (prefsCookieName s.secure) = some token) :
    readPrefs s now_s req = prefs := by
  unfold readPrefs
  rw [hcookie, Option.bind_some, prefsBox.unbox?_box s.keys hlive hbox, Option.getD_some]

/-- **The home page is in the theme the reader's cookie carries**: the router mounts the home
endpoint that answers each request with its page in the preferences `readPrefs` reads from it,
and to a request with a cookie the site sealed for `prefs`, not yet expired, that page is the home
page rendered for `prefs`, answered `200`. -/
theorem home_shows (s : Settings) {now_s exp : Nat} {req : Request} {prefs : SessionPrefs}
    {token : String} (hbox : prefsBox.box s.keys exp prefs = some token) (hlive : now_s < exp)
    (hcookie : req.cookie? (prefsCookieName s.secure) = some token) :
    (subRouter s).mountEndpoint (.read "home" Routes.home .anon fun r =>
        return Here.home.response (readPrefs s r.arrived_s r.request) .server) ∈
      (router s).endpoints ∧
    Here.home.response (readPrefs s now_s req) .server = .html (HomePage prefs .server).document := by
  refine ⟨?_, ?_⟩
  · unfold router
    refine SubRouter.mountEndpoint_mem_of _ (List.mem_singleton_self _) ?_
    simp only [subRouter, pages]
    exact List.mem_cons_self ..
  · rw [readPrefs_sealed s hbox hlive hcookie]
    rfl

/-- **`POST /theme` switches the theme the cookie carries**: with a cookie the site sealed for
`prefs`, not yet expired, and a token for the other theme that fits a cookie (`hnext`), the handler
answers the redirect back to the page its form names with a cookie of the site's name, which a
later request carrying it, before it expires, reads as the other theme. -/
theorem theme_toggles (s : Settings) {now_s exp : Nat} {req : Request} {prefs : SessionPrefs}
    {token next : String} (hbox : prefsBox.box s.keys exp prefs = some token) (hlive : now_s < exp)
    (hcookie : req.cookie? (prefsCookieName s.secure) = some token)
    (hnext : prefsBox.box s.keys (now_s + prefsTtl_s) { theme := prefs.theme.toggle } = some next) :
    ∃ c : Cookie, theme s now_s req = ((backOf req).redirect req).setCookie c ∧
      c.name = prefsCookieName s.secure ∧
      ∀ later (req' : Request), later < now_s + prefsTtl_s → req'.cookie? c.name = some c.value →
        readPrefs s later req' = { theme := prefs.theme.toggle } := by
  have hset : theme s now_s req = ((backOf req).redirect req).setCookie
      { name := prefsCookieName s.secure, value := next, maxAge_s := some prefsTtl_s
        secure := s.secure } := by
    simp only [theme, readPrefs_sealed s hbox hlive hcookie, prefsCookie, hnext, Option.map_some]
  exact ⟨_, hset, rfl, fun later req' hlater h => readPrefs_sealed s hnext hlater h⟩

end Site.Web
