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

private theorem finalizeResponse_status_body (scheme : AuthScheme Unit Unit Empty)
    (policy : RoutePolicy) (ctx : Ctx Unit) (r : Response) :
    (finalizeResponse scheme policy ctx r).status = r.status ∧
      (finalizeResponse scheme policy ctx r).body = r.body := by
  let Pres (r' : Response) : Prop := r'.status = r.status ∧ r'.body = r.body
  have hif : ∀ {c : Bool} {a b : Response}, Pres a → Pres b → Pres (if c then a else b) := by
    intro c _ _ ha hb; cases c <;> assumption
  have hclr : ∀ (cfg : Flash.Config) {r₀ : Response}, Pres r₀ → Pres (Flash.clear cfg r₀) := by
    intro cfg r₀ h
    unfold Flash.clear Response.clearCookie Response.setCookie
    exact hif h h
  have h0 : Pres r := ⟨rfl, rfl⟩
  let r1 := if (r.header? "x-content-type-options").isNone then r.noSniff else r
  have hr1 : Pres r1 := hif h0 h0
  let r2 := if (r1.header? "referrer-policy").isNone then r1.sameOriginReferrer else r1
  have hr2 : Pres r2 := hif hr1 hr1
  let r3 := if (r2.header? "content-security-policy").isNone then r2.noFraming else r2
  have hr3 : Pres r3 := hif hr2 hr2
  have hresp :
      Pres (if policy.securityHeaders &&
          (r.header? "content-type").any (·.toLower.startsWith "text/html") then r3 else r) :=
    hif hr3 h0
  unfold finalizeResponse
  dsimp only
  cases ctx.flash <;> cases scheme.flash <;> dsimp only
  · exact hresp
  · exact hresp
  · exact hresp
  · exact hif (hclr _ hresp) hresp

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

end Site.Web
