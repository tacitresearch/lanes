import Lanes.Proofs
import Site.Web

/-! The theorems of the site's routers and pages: what any request to `Web.router` is answered,
whatever its route, and the page that shows the preference an encrypted cookie carries
(`Auth.Box.unbox?_box`). -/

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

/-- Running `GET /` in `Loopback.ofUnit` with a preference cookie the site sealed answers `200`
and renders `HomePage` for those preferences. -/
theorem home_renders (s : Settings) (req : Request) (prefs : SessionPrefs)
    (hm : req.method = .get) (hp : req.path = []) (hq : req.query = []) (ha : req.arrived_ms = 0)
    {token : String}
    (hbox : prefsBox.box s.keys ((Loopback.ofUnit (router s)).now_ms / 1000 + prefsTtl_s)
      prefs = some token)
    (hcookie :
      let lb := Loopback.ofUnit (router s)
      (Router.prepareRequest { req with arrived_ms := lb.now_ms }).cookie? (prefsCookieName s.secure) =
        some token) :
    let lb := Loopback.ofUnit (router s)
    (lb.send req).2.status = 200 ∧
      (lb.send req).2.body = (HomePage prefs .server).document.toUTF8 := by
  dsimp only at hcookie ⊢
  let lb := Loopback.ofUnit (router s)
  let base : Request := { req with arrived_ms := lb.now_ms }
  have hbase :
      { req with arrived_ms := if req.arrived_ms == 0 then lb.now_ms else req.arrived_ms } = base := by
    simp [ha, base]
  have hget := Router.prepareRequest_get base hm
  unfold Loopback.send
  rw [show lb.router.subRoutersDistinct = true from
    Router.subRoutersDistinct_of_routesDisjoint (router_routesDisjoint s)]
  dsimp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rw [hbase]
  have hrate : (Loopback.ofUnit (C := Empty) (A := Empty) (router s)).router.rateLimit = none := rfl
  simp only [hrate, Router.prepareRequest_lowercaseHeaders]
  generalize Router.prepareRequest base = req' at hget hcookie ⊢
  rcases req' with ⟨m, p, q, hdrs, body, arr, peer, mp⟩
  dsimp only [base] at hget
  rw [hp, hq] at hget
  rcases hget with ⟨rfl, rfl, rfl, rfl⟩
  let req₀ : Request :=
    { method := .get, path := [], query := [], headers := hdrs, body, arrived_ms := lb.now_ms,
      peerAddr := peer, parsedMultipart := mp }
  have hread : readPrefs s (lb.now_ms / 1000) req₀ = prefs := by
    have hlt : lb.now_ms / 1000 < lb.now_ms / 1000 + prefsTtl_s := by unfold prefsTtl_s; omega
    unfold readPrefs
    rw [hcookie, Option.bind_some, prefsBox.unbox?_box s.keys hlt hbox, Option.getD_some]
  have heff :
      (lb.execProgram ((lb.router.route req₀).program)).2 =
        finalizeResponse ({ origin := some s.origin } : AuthScheme Unit Unit Empty)
          {}
          (({ origin := some s.origin } : AuthScheme Unit Unit Empty).context {} req₀ ())
          (.html (HomePage prefs .server).document) := by
    rw [← hread]
    rfl
  change (lb.execProgram ((lb.router.route req₀).program)).2.status = 200 ∧
    (lb.execProgram ((lb.router.route req₀).program)).2.body = (HomePage prefs .server).document.toUTF8
  rw [heff]
  exact finalizeResponse_status_body _ _ _ _

/-- A request carrying the cookie the site sealed for `prefs`, not yet expired, is read as
`prefs`. -/
theorem readPrefs_sealed (s : Settings) {now_s exp : Nat} {req : Request} {prefs : SessionPrefs}
    {token : String} (hbox : prefsBox.box s.keys exp prefs = some token) (hlive : now_s < exp)
    (hcookie : req.cookie? (prefsCookieName s.secure) = some token) :
    readPrefs s now_s req = prefs := by
  unfold readPrefs
  rw [hcookie, Option.bind_some, prefsBox.unbox?_box s.keys hlive hbox, Option.getD_some]

/-- **`POST /theme` switches the theme the cookie carries**: with a cookie the site sealed for
`prefs`, not yet expired, the handler answers the cookie of the other theme on the redirect back
to the page its form names. -/
theorem theme_toggles (s : Settings) {now_s exp : Nat} {req : Request} {prefs : SessionPrefs}
    {token : String} (hbox : prefsBox.box s.keys exp prefs = some token) (hlive : now_s < exp)
    (hcookie : req.cookie? (prefsCookieName s.secure) = some token) :
    theme s now_s req = writePrefsCookie s now_s { theme := prefs.theme.toggle }
      (((Form.run backForm req).toOption.getD .home).redirect req) := by
  simp only [theme, readPrefs_sealed s hbox hlive hcookie]

end Site.Web
