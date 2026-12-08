import Rookery.Web
import Lanes.Proofs

/-! # Rookery's router refuses a request not logged in, or without its form token, before the database -/

namespace Rookery

open Lanes Lanes.Db Lanes.Http Lanes.Http.Effect

/-- Unauthenticated requests to any protected browser or API route (any route with
`policy.auth = .required`) return `.pure` (zero DB/crypto/ext effects). -/
theorem router_requires_auth (config : Config) (s : Web.Settings) (req : Http.Request)
    (hprot : ∀ ep ∈ (Web.router config s).endpoints, ∀ r,
      (r = (Web.router config s).normalizeReq req ∨
        (req.method = .head ∧ r = { (Web.router config s).normalizeReq req with method := .get })) →
      ep.matchesReq r = true → ep.policy.auth = .required)
    (hbrowser : (Web.browserAuth s).verify (req.arrived_ms / 1000) req = none)
    (hapi : (Web.apiAuthScheme s).verify (req.arrived_ms / 1000) req = none) :
    ((Web.router config s).decide req).isPure = true := by
  refine Router.forall_protected_routes (Web.router config s) req fun ep hmem r hr hmatch => ?_
  have hauth := hprot ep hmem r hr hmatch
  refine ⟨hauth, ?_⟩
  have hnorm : (Web.router config s).normalizeReq req = req := by
    simp [Web.router, Router.normalizeReq, Router.mount, Router.empty, TrailingSlashPolicy.normalize]
  have hbrowser' : (Web.browserAuth s).verify (r.arrived_ms / 1000) r = none := by
    rcases hr with rfl | ⟨_, rfl⟩
    · simpa [hnorm] using hbrowser
    · simpa [hnorm, Web.browserAuth, Request.cookie?, Request.cookies, Request.headerValues] using hbrowser
  have hapi' : (Web.apiAuthScheme s).verify (r.arrived_ms / 1000) r = none := by
    rcases hr with rfl | ⟨_, rfl⟩
    · simpa [hnorm] using hapi
    · simpa [hnorm, Web.apiAuthScheme, Web.bearer?, Request.header?, Request.headerValues] using hapi
  simp only [Web.router, Router.mount, Router.empty, List.nil_append, List.mem_append,
    Web.browserSubRouter, Web.apiSubRouter, SubRouter.mount, List.mem_map] at hmem
  rcases hmem with ⟨ep', _, rfl⟩ | ⟨ep', _, rfl⟩
  · simp [AuthScheme.authenticate, hbrowser']
  · simp [AuthScheme.authenticate, hapi']

/-- Every mutating browser request (any non-`/api` route, including `/signup` and `/login`)
failing CSRF returns `.pure` (zero DB/crypto/ext effects). -/
theorem router_enforces_csrf (config : Config) (s : Web.Settings) (req : Http.Request)
    (hmut : req.method.isMutating = true)
    (hnotApi : Http.Endpoint.stripPrefix ["api"] req.path = none)
    (hfail : (Web.browserAuth s).checkCsrf req ((Web.browserAuth s).authenticate req) = false) :
    ((Web.router config s).decide req).isPure = true := by
  refine Router.forall_mutating_routes (Web.router config s) req hmut fun ep hmem hmatch => ?_
  have hnorm : (Web.router config s).normalizeReq req = req := by
    simp [Web.router, Router.normalizeReq, Router.mount, Router.empty, TrailingSlashPolicy.normalize]
  rw [hnorm] at hmatch ⊢
  have hne : req.method ≠ .get := fun hg => by simp [hg, Method.isMutating] at hmut
  simp only [Web.router, Router.mount, Router.empty, List.nil_append, List.mem_append,
    Web.browserSubRouter, Web.apiSubRouter, SubRouter.mount, List.mem_map] at hmem
  rcases hmem with ⟨ep', hep', rfl⟩ | ⟨ep', _, rfl⟩
  · dsimp only at hmatch ⊢
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hep'
    rcases hep' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exfalso
      simp [Endpoint.stripPrefix, Endpoint.static, Static.serve, hne] at hmatch
    all_goals first
      | exact .inr ⟨rfl, hfail⟩
      | (exfalso; simp [Endpoint.stripPrefix, Endpoint.eff, Endpoint.effAuth, TypedRoute.match?,
          TypedRoute.withQuery, Web.Routes.home, Web.Routes.login, Web.Routes.timeline,
          Web.Routes.timelineLive, Web.Routes.profile, Web.Routes.profilePosts,
          TypedRoute.get, hne] at hmatch)
  · exfalso
    simp [hnotApi] at hmatch

end Rookery
