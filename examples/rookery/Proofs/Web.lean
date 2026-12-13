import Rookery.Web
import Lanes.Proofs

/-! # Rookery's router: auth and CSRF guards before the database, `/api` principal-to-command write authorization, and read confidentiality of the profile, timeline and `/api` reads -/

namespace Rookery

open Lanes Lanes.Db Lanes.Http

/-- Unauthenticated requests to any protected browser or API route (any route with
`auth = .required`) return `.done` (zero DB/crypto/ext effects). -/
theorem router_requires_auth (config : Config) (s : Web.Settings) (req : Http.Request)
    (hprot : ∀ ep ∈ (Web.router config s).endpoints, ∀ r,
      (r = (Web.router config s).normalizeReq req ∨
        (req.method = .head ∧ r = { (Web.router config s).normalizeReq req with method := .get })) →
      ep.matchesReq r = true → ep.auth = .required)
    (hbrowser : (Web.browserAuth s).verify (req.arrived_ms / 1000) req = none)
    (hapi : (Web.apiAuthScheme s).verify (req.arrived_ms / 1000) req = none) :
    ((Web.router config s).decide req).isDone = true := by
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
  · unfold SubRouter.mountEndpoint; dsimp only; unfold AuthScheme.verifyOk AuthScheme.extract; rw [hbrowser']; rfl
  · unfold SubRouter.mountEndpoint; dsimp only; unfold AuthScheme.verifyOk AuthScheme.extract; rw [hapi']; rfl

/-- **No route shadowing in Rookery (`Rookery.router_routesDisjoint`)**: no two endpoints across
Rookery's browser and `/api` sub-routers share a name or match the same HTTP method and URL path. -/
theorem router_routesDisjoint (config : Config) (s : Web.Settings) :
    (Web.router config s).routesDisjoint = true := rfl

/-- Rookery's router requires a logged-in user on exactly the endpoints named here: logging out,
a token, the timeline, posting, deleting, following, and their `/api` calls. -/
theorem router_protected (config : Config) (s : Web.Settings) :
    ∀ ep ∈ (Web.router config s).endpoints, ep.auth = .required ↔
      ep.name ∈ ["logout", "token", "timeline", "timeline-live", "post", "delete", "follow",
        "unfollow", "api-timeline", "api-post", "api-delete", "api-follow", "api-unfollow"] := by
  simp only [Web.router, Router.mount, Router.empty, List.nil_append, List.mem_append,
    Web.browserSubRouter, Web.apiSubRouter, SubRouter.mount, SubRouter.mountEndpoint, List.mem_map]
  rintro _ (⟨ep, hep, rfl⟩ | ⟨ep, hep, rfl⟩) <;>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hep <;>
    rcases hep with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl <;>
    simp [Endpoint.static, Endpoint.read, Endpoint.write, Access.authMode, Web.browserActionEndpoint,
      Web.apiMutationEndpoint, Web.browserPolicy]

/-- **A request not logged in, matched only by Rookery's protected endpoints, is answered before
the database or the password work**: `router_requires_auth` with its premise discharged by
`router_protected`. -/
theorem router_protected_requires_auth (config : Config) (s : Web.Settings) (req : Http.Request)
    (hmatch : ∀ ep ∈ (Web.router config s).endpoints, ∀ r,
      (r = (Web.router config s).normalizeReq req ∨
        (req.method = .head ∧ r = { (Web.router config s).normalizeReq req with method := .get })) →
      ep.matchesReq r = true →
      ep.name ∈ ["logout", "token", "timeline", "timeline-live", "post", "delete", "follow",
        "unfollow", "api-timeline", "api-post", "api-delete", "api-follow", "api-unfollow"])
    (hbrowser : (Web.browserAuth s).verify (req.arrived_ms / 1000) req = none)
    (hapi : (Web.apiAuthScheme s).verify (req.arrived_ms / 1000) req = none) :
    ((Web.router config s).decide req).isDone = true :=
  router_requires_auth config s req
    (fun ep hmem r hr hm => (router_protected config s ep hmem).mpr (hmatch ep hmem r hr hm))
    hbrowser hapi

private theorem browserAuth_authenticate_eq_extract (s : Web.Settings) (req : Http.Request) :
    (Web.browserAuth s).authenticate req = (Web.browserAuth s).extract req := by
  have hres : (Web.browserAuth s).resolve = .pure some := rfl
  unfold AuthScheme.authenticate AuthScheme.resolvePure
  rw [hres]
  cases (Web.browserAuth s).extract req with
  | none => rfl
  | some a => cases a; rfl

/-- Every mutating browser request (any non-`/api` route) failing `(Web.browserAuth s).checkCsrf` —
`Request.sameOrigin` on anonymous `/signup` and `/login` (`anonCsrf = none`), and both
`Request.sameOrigin` and per-session `Auth.checkForm` when authenticated — returns `.done`
(zero DB/crypto/ext effects). -/
theorem router_enforces_csrf (config : Config) (s : Web.Settings) (req : Http.Request)
    (hmut : req.method.isMutating = true)
    (hnotApi : Http.Endpoint.stripPrefix ["api"] req.path = none)
    (hfail : (Web.browserAuth s).checkCsrf req ((Web.browserAuth s).authenticate req) = false) :
    ((Web.router config s).decide req).isDone = true := by
  rw [browserAuth_authenticate_eq_extract] at hfail
  refine Router.forall_mutating_routes (Web.router config s) req hmut fun ep hmem hmatch => ?_
  have hnorm : (Web.router config s).normalizeReq req = req := by
    simp [Web.router, Router.normalizeReq, Router.mount, Router.empty, TrailingSlashPolicy.normalize]
  rw [hnorm] at hmatch ⊢
  have hne : req.method ≠ .get := fun hg => by simp [hg, Method.isMutating] at hmut
  simp only [Web.router, Router.mount, Router.empty, List.nil_append, List.mem_append,
    Web.browserSubRouter, Web.apiSubRouter, SubRouter.mount, SubRouter.mountEndpoint, List.mem_map] at hmem
  rcases hmem with ⟨ep', hep', rfl⟩ | ⟨ep', _, rfl⟩
  · dsimp only at hmatch ⊢
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hep'
    rcases hep' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exfalso
      simp [Endpoint.stripPrefix, Endpoint.static, Static.serve, hne] at hmatch
    all_goals exact .inr ⟨rfl, hfail⟩
  · exfalso
    simp [hnotApi] at hmatch

/-! ## Principal → command write authorization (`Rookery.api_commands_as_caller`) -/

private theorem mounted_run_commandsHold {U Env : Type}
    (sub : SubRouter RookeryDb RookeryError Cmd U Env)
    (mountKey : String)
    (ep : Endpoint RookeryDb RookeryError Cmd U Env)
    (Allowed : ∀ {β : Type}, Cmd β → Prop)
    {r : Http.Request} {eff : RouteM RookeryDb RookeryError Cmd (RouteResult RookeryDb RookeryError Cmd Empty Empty)}
    (hrun : (sub.mountEndpoint mountKey ep).run {} r = some eff)
    (hfn : ∀ rest fn ctx auth',
      Http.Endpoint.stripPrefix sub.prefixSegs r.path = some rest →
      (sub.auth.resolve.isDb = false → auth' = sub.auth.authenticate r) →
      ep.match? { r with path := rest } = some fn →
      RouteM.CommandsHold Allowed (fn sub.formatError ctx auth')) :
    RouteM.CommandsHold Allowed eff := by
  unfold SubRouter.mountEndpoint at hrun
  simp only [Option.map_eq_some_iff, Option.bind_eq_some_iff] at hrun
  obtain ⟨fn, ⟨r', ⟨rest, hstrip, rfl⟩, hm⟩, rfl⟩ := hrun
  exact RouteM.CommandsHold.mapResponse _
    (guard_commandsHold _ _ _ _ _ _ _ _ Allowed fun auth' hdb _ _ => by
      split
      · trivial
      · exact hfn rest fn _ auth' hstrip hdb hm)

private theorem apiMutationEndpoint_commandsHold (name : String)
    (route : Route Unit Unit) (op : Web.Change → Option Action)
    (hmethod : route.method ≠ .get ∧ route.method ≠ .head)
    {a : AuthenticatedAs Web.BotUser} {r' : Http.Request}
    {fn : (Http.Request → Nat → String → Http.Response) → Ctx Web.AppEnv →
      Option (AuthenticatedAs Web.BotUser) →
      RouteM RookeryDb RookeryError Cmd (RouteResult RookeryDb RookeryError Cmd Empty Empty)}
    (hm : (Web.apiMutationEndpoint name route op hmethod).match? r' = some fn)
    (fmt : Http.Request → Nat → String → Http.Response) (ctx : Ctx Web.AppEnv) :
    RouteM.CommandsHold (fun c => c.name = a.user.name) (fn fmt ctx (some a)) := by
  simp only [Web.apiMutationEndpoint, Endpoint.write, Option.map_eq_some_iff] at hm
  obtain ⟨⟨_, eb⟩, _, rfl⟩ := hm
  dsimp only [Access.resolve]
  cases eb with
  | error _ => trivial
  | ok _ =>
    cases Web.parseApiChange ctx.request op with
    | error _ => trivial
    | ok pair =>
      rcases pair with ⟨seq, act⟩
      dsimp only [Bind.bind, Pure.pure, RouteM.runCmd, Db.Workflow.Of.bind, Db.Workflow.Of.map]
      exact ⟨rfl, fun _ => trivial⟩

/-- **Principal → command write authorization on `/api` (`Rookery.api_commands_as_caller`).**
For any `/api` request `req` authenticated as `a` under `Web.apiAuthScheme s`, every database write
command `.txn c` reachable in `((Web.router config s).decide req)` acts strictly as `a.user.name`. -/
theorem api_commands_as_caller (config : Config) (s : Web.Settings) (req : Http.Request)
    (hapi : (Http.Endpoint.stripPrefix ["api"] req.path).isSome = true)
    {a : AuthenticatedAs Web.BotUser}
    (hauth : (Web.apiAuthScheme s).authenticate req = some a) :
    RouteM.CommandsHold (fun c => c.name = a.user.name) ((Web.router config s).decide req) := by
  obtain ⟨rest, hstripReq⟩ := Option.isSome_iff_exists.mp hapi
  have hpathReq : req.path = "api" :: rest := (stripPrefix_eq_some ["api"] req.path rest).mp hstripReq
  have hnorm : (Web.router config s).normalizeReq req = req := by
    simp [Web.router, Router.normalizeReq, Router.mount, Router.empty, TrailingSlashPolicy.normalize]
  have hproxy : (Web.router config s).proxy = {} := rfl
  refine Router.commands_allowed (Web.router config s) req (fun c => c.name = a.user.name)
    fun ep hmem eff hrun => ?_
  have hstep : ∀ r : Http.Request,
      r.path = "api" :: rest →
      (Web.apiAuthScheme s).authenticate r = some a →
      ep.run {} r = some eff →
      RouteM.CommandsHold (fun c => c.name = a.user.name) eff := by
    intro r hrpath hrauth hrun'
    simp only [Web.router, Router.mount, Router.empty, List.nil_append, List.mem_append,
      SubRouter.mount, List.mem_map] at hmem
    rcases hmem with ⟨ep', hep', rfl⟩ | ⟨ep', hep', rfl⟩
    · refine mounted_run_commandsHold (Web.browserSubRouter config s) _ ep' _ hrun'
        fun rest' fn ctx auth' hst _ hm => ?_
      have hrst : rest' = "api" :: rest := by
        simpa [Web.browserSubRouter, Endpoint.stripPrefix, hrpath] using hst.symm
      subst hrst
      simp only [Web.browserSubRouter, List.mem_cons, List.not_mem_nil, or_false] at hep'
      rcases hep' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact Endpoint.static_commandsHold _ _ _ hm _ ctx auth'
      · exact Endpoint.read_commandsHold _ _ _ _ _ _ _ hm _ ctx auth'
      · exact Endpoint.read_commandsHold _ _ _ _ _ _ _ hm _ ctx auth'
      · simp [Endpoint.write, Web.Routes.signUp, Route.post, Route.match?, RoutePath.exact, Path.seg] at hm
      · simp [Endpoint.write, Web.Routes.logIn, Route.post, Route.match?, RoutePath.exact, Path.seg] at hm
      · simp [Endpoint.write, Web.Routes.logOut, Route.post, Route.match?, RoutePath.exact, Path.seg] at hm
      · simp [Endpoint.write, Web.Routes.token, Route.post, Route.match?, RoutePath.exact, Path.seg] at hm
      · exact Endpoint.read_commandsHold _ _ _ _ _ _ _ hm _ ctx auth'
      · exact Endpoint.read_commandsHold _ _ _ _ _ _ _ hm _ ctx auth'
      · simp [Web.browserActionEndpoint, Endpoint.write, Web.Routes.post, Route.post, Route.match?, RoutePath.exact, Path.seg] at hm
      · simp [Web.browserActionEndpoint, Endpoint.write, Web.Routes.delete, Route.post, Route.match?, RoutePath.exact, Path.seg] at hm
      · simp [Web.browserActionEndpoint, Endpoint.write, Web.Routes.follow, Route.post, Route.match?, RoutePath.exact, Path.seg] at hm
      · simp [Web.browserActionEndpoint, Endpoint.write, Web.Routes.unfollow, Route.post, Route.match?, RoutePath.exact, Path.seg] at hm
      · exact Endpoint.read_commandsHold _ _ _ _ _ _ _ hm _ ctx auth'
      · exact Endpoint.read_commandsHold _ _ _ _ _ _ _ hm _ ctx auth'
    · refine mounted_run_commandsHold (Web.apiSubRouter config s) _ ep' _ hrun'
        fun rest' fn ctx auth' _ hdb hm => ?_
      have hauth' : auth' = some a := (hdb rfl).trans hrauth
      subst hauth'
      simp only [Web.apiSubRouter, List.mem_cons, List.not_mem_nil, or_false] at hep'
      rcases hep' with rfl | rfl | rfl | rfl | rfl | rfl
      · exact Endpoint.read_commandsHold _ _ _ _ _ _ _ hm _ ctx (some a)
      · exact apiMutationEndpoint_commandsHold _ _ _ _ hm _ ctx
      · exact apiMutationEndpoint_commandsHold _ _ _ _ hm _ ctx
      · exact apiMutationEndpoint_commandsHold _ _ _ _ hm _ ctx
      · exact apiMutationEndpoint_commandsHold _ _ _ _ hm _ ctx
      · exact Endpoint.read_commandsHold _ _ _ _ _ _ _ hm _ ctx (some a)
  rw [hnorm, hproxy] at hrun
  rcases hrun with hdirect | ⟨_, hget⟩
  · exact hstep req hpathReq hauth hdirect
  · have hauthGet : (Web.apiAuthScheme s).authenticate { req with method := .get } = some a := by
      simpa [AuthScheme.authenticate, AuthScheme.resolvePure, AuthScheme.extract, Web.apiAuthScheme,
        Web.bearer?, Request.header?, Request.headerValues] using hauth
    exact hstep { req with method := .get } hpathReq hauthGet hget

/-! ## Per-route read confidentiality

`read_confidential` is the argument for any non-live `Endpoint.read` of `Web.router`; each route's
theorem gives it the rows the route's query reads. `GET /` and `GET /timeline/live` ask a live
query, whose token carries the store's commit count, and have no theorem here. -/

private theorem char_toLower_idem (c : Char) : c.toLower.toLower = c.toLower := by
  unfold Char.toLower
  split
  · rename_i h
    split
    · rename_i h2
      exfalso
      have h1 : c.val.toNat ≥ 65 ∧ c.val.toNat ≤ 90 := h
      have hv : (c.val + ('a'.val - 'A'.val)).toNat = c.val.toNat + 32 := by
        change (c.val.toNat + 32) % 4294967296 = c.val.toNat + 32; omega
      have h2' : (c.val + ('a'.val - 'A'.val)).toNat ≤ 90 := h2.2
      omega
    · rfl
  · rfl

private theorem prepareRequest_lowercaseHeaders (r : Http.Request) :
    Router.prepareRequest (Router.lowercaseHeaders r) = Router.prepareRequest r := by
  have hstr : ∀ s : String, s.toLower.toLower = s.toLower := fun s =>
    String.ext_iff.mpr (by simp [String.toLower, String.toList_map, Function.comp_def, char_toLower_idem])
  have hlow : Router.lowercaseHeaders (Router.lowercaseHeaders r) = Router.lowercaseHeaders r := by
    simp [Router.lowercaseHeaders, Function.comp_def, hstr]
  unfold Router.prepareRequest
  rw [hlow]

private theorem router_subPreflight_none (config : Config) (s : Web.Settings) (r : Http.Request) :
    (Web.router config s).subPreflight? r = none := by
  unfold Router.subPreflight?
  rw [List.findSome?_eq_none_iff]
  intro ep hmem
  simp only [Web.router, Router.mount, Router.empty, List.nil_append, List.mem_append,
    Web.browserSubRouter, Web.apiSubRouter, SubRouter.mount, SubRouter.mountEndpoint, List.mem_map] at hmem
  rcases hmem with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> simp

private theorem router_endpoint_rateLimit_none (config : Config) (s : Web.Settings)
    {ep : MountedEndpoint RookeryDb RookeryError Cmd}
    (hmem : ep ∈ (Web.router config s).endpoints) : ep.rateLimit = none := by
  simp only [Web.router, Router.mount, Router.empty, List.nil_append, List.mem_append,
    Web.browserSubRouter, Web.apiSubRouter, SubRouter.mount, SubRouter.mountEndpoint, List.mem_map] at hmem
  rcases hmem with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl

private theorem send_eq_execProgram (config : Config) (s : Web.Settings)
    (lb : Loopback RookeryDb RookeryError Cmd) (req : Http.Request)
    (hrouter : lb.router = Web.router config s) :
    let baseReq : Http.Request :=
      { req with arrived_ms := if req.arrived_ms == 0 then lb.now_ms else req.arrived_ms }
    (lb.send req).2 = (lb.execProgram ((Web.router config s).decide (Router.prepareRequest baseReq))).2 := by
  cases lb
  dsimp only at hrouter
  subst hrouter
  intro baseReq
  have hrl : (Web.router config s).rateLimit = none := rfl
  have hcors : (Web.router config s).cors = none := rfl
  have hts : ∀ r, ((Web.router config s).trailingSlash).redirectTarget? r = none := fun _ => rfl
  unfold Loopback.send Router.decide Router.route Loopback.checkSubRateLimit
  dsimp only [baseReq]
  rw [hrl]
  dsimp only
  rw [prepareRequest_lowercaseHeaders, hcors, hts, router_subPreflight_none config s]
  dsimp only [Option.bind, Option.map]
  cases hf : (Web.router config s).findEndpoint _ with
  | none => rfl
  | some pair =>
    rcases pair with ⟨ep, eff⟩
    have hmem := (Router.findEndpoint_mem (Web.router config s) _ hf).1
    dsimp only [Option.map]
    rw [router_endpoint_rateLimit_none config s hmem]

private theorem read_mapResponse_bind_answer
    (maxChunks : Nat)
    (f g : Http.Response → Http.Response) :
    ∀ p : ReadRouteM RookeryDb RookeryError Http.Response,
      (RouteM.mapResponse g
        (RouteM.mapResponse f
          ((p.map RouteResult.response).mapCmd (fun c => nomatch c : ∀ {β}, Db.NoCmd β → Cmd β)))).bind
        (RouteResult.answer maxChunks) =
      (p.map (fun r => g (f r))).mapCmd (fun c => nomatch c)
  | .done _ => rfl
  | .query q k => by
    unfold RouteM.mapResponse
    dsimp only [Db.Workflow.Of.map, Db.Workflow.Of.mapCmd, Db.Workflow.Of.bind]
    exact congrArg (Db.Workflow.Of.query q) (funext fun o => read_mapResponse_bind_answer maxChunks f g (k o))
  | .watch q k => by
    unfold RouteM.mapResponse
    dsimp only [Db.Workflow.Of.map, Db.Workflow.Of.mapCmd, Db.Workflow.Of.bind]
    exact congrArg (Db.Workflow.Of.watch q) (funext fun o => read_mapResponse_bind_answer maxChunks f g (k o))
  | .txn c _ => nomatch c
  | .call c _ _ => nomatch c
  | .offload op k => by
    unfold RouteM.mapResponse
    dsimp only [Db.Workflow.Of.map, Db.Workflow.Of.mapCmd, Db.Workflow.Of.bind]
    exact congrArg (Db.Workflow.Of.offload op) (funext fun b => read_mapResponse_bind_answer maxChunks f g (k b))

/-- The request as `Web.router` is asked to decide it when a `Loopback` at `now_ms` is sent `req`:
stamped with the time it arrived, its headers lowercased and a multipart body parsed. -/
def arriving (now_ms : Nat) (req : Http.Request) : Http.Request :=
  Router.prepareRequest { req with arrived_ms := if req.arrived_ms == 0 then now_ms else req.arrived_ms }

/-- On a request that changes nothing, under a scheme that resolves without the database, the
guard either answers itself or finalizes the handler run as whoever the request authenticates as. -/
private theorem guard_read_shape {U Cred Env : Type}
    (scheme : AuthScheme RookeryDb U RookeryError Cred) (authMode : AuthMode) (policy : RoutePolicy)
    (authz : U → Bool) (formatErr : Http.Request → Nat → String → Http.Response) (ctx : Ctx Env)
    (extracted : Option (AuthenticatedAs Cred))
    (run : Option (AuthenticatedAs U) →
      RouteM RookeryDb RookeryError Cmd (RouteResult RookeryDb RookeryError Cmd Empty Empty))
    (hpure : scheme.resolve.isDb = false) (hget : ctx.request.method.isMutating = false) :
    (∃ resp, Http.guard scheme authMode policy authz formatErr ctx extracted run = .done (.response resp)) ∨
    (∃ auth, (∀ u, auth = some u → scheme.resolvePure extracted = some u) ∧
      Http.guard scheme authMode policy authz formatErr ctx extracted run =
        RouteM.mapResponse (finalizeResponse scheme policy ctx) (run auth)) := by
  have hcheck : (∃ resp, Http.guard.checkAuth scheme authMode policy authz formatErr ctx extracted run =
        .done (.response resp)) ∨
      (∃ auth, (∀ u, auth = some u → scheme.resolvePure extracted = some u) ∧
        Http.guard.checkAuth scheme authMode policy authz formatErr ctx extracted run =
          RouteM.mapResponse (finalizeResponse scheme policy ctx) (run auth)) := by
    unfold Http.guard.checkAuth AuthScheme.resolvePure
    cases hr : scheme.resolve with
    | db _ => simp [hr, AuthResolver.isDb] at hpure
    | pure toUser =>
      simp only [hget, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      split
      · exact .inl ⟨_, rfl⟩
      · cases extracted.bind (·.narrow toUser) with
        | none => exact .inr ⟨none, fun _ h => h, rfl⟩
        | some u =>
          dsimp only
          by_cases hz : authz u.user = true
          · exact .inr ⟨some u, fun _ h => h, by rw [hz]; rfl⟩
          · exact .inl ⟨_, by rw [Bool.not_eq_true] at hz; rw [hz]; rfl⟩
  unfold Http.guard
  split
  · split
    · exact .inl ⟨_, rfl⟩
    · exact hcheck
  · exact hcheck

/-- The handler of a read route, once the guard lets it run, answers alike on two `Loopback`s when
it asks no live query and its queries have the same outcomes on both. -/
private theorem read_run_congr {U Env β : Type} {access : Access U}
    (lb₁ lb₂ : Loopback RookeryDb RookeryError Cmd)
    (hnow : lb₁.now_ms = lb₂.now_ms) (hrng : lb₁.rngCounter = lb₂.rngCounter)
    (hcall : lb₁.nextCall = lb₂.nextCall) (hrunCall : lb₁.runCall = lb₂.runCall)
    (hmint : lb₁.mint = lb₂.mint)
    (g f : Http.Response → Http.Response) (fmt : Http.Request → Nat → String → Http.Response)
    (ctx : Ctx Env) (auth : Option (AuthenticatedAs U)) (parsed : Except String β)
    (h : β → access.Cap → ReadRouteM RookeryDb RookeryError Http.Response)
    (hh : ∀ b cap, access.resolve auth = .ok cap →
      Loopback.NoWatch (h b cap) ∧
      Loopback.ReadQueriesAgree lb₁.now_ms (fun m q => lb₁.runQuery m lb₁.db q)
        (fun m q => lb₂.runQuery m lb₂.db q) lb₁.rngCounter (h b cap)) :
    (lb₁.execProgram (RouteM.mapResponse g (RouteM.mapResponse f
      (match access.resolve auth, parsed with
        | .ok cap, .ok b => ((h b cap).map RouteEnd.toResult).mapCmd (fun c => nomatch c)
        | .ok _, .error msg => .done (.response (fmt ctx.request 400 msg))
        | .error (st, msg), _ => .done (.response (fmt ctx.request st msg)))))).2 =
    (lb₂.execProgram (RouteM.mapResponse g (RouteM.mapResponse f
      (match access.resolve auth, parsed with
        | .ok cap, .ok b => ((h b cap).map RouteEnd.toResult).mapCmd (fun c => nomatch c)
        | .ok _, .error msg => .done (.response (fmt ctx.request 400 msg))
        | .error (st, msg), _ => .done (.response (fmt ctx.request st msg)))))).2 := by
  cases hres : access.resolve auth with
  | error e =>
    simp [Loopback.execProgram, RouteM.mapResponse, Db.Workflow.Of.map, Db.Workflow.Of.bind,
      RouteResult.mapResponse, RouteResult.answer]
  | ok cap =>
    cases parsed with
    | error msg =>
      simp [Loopback.execProgram, RouteM.mapResponse, Db.Workflow.Of.map, Db.Workflow.Of.bind,
        RouteResult.mapResponse, RouteResult.answer]
    | ok b =>
      obtain ⟨hnw, hag⟩ := hh b cap hres
      change (lb₁.execProgram (RouteM.mapResponse g (RouteM.mapResponse f
          (((h b cap).map RouteResult.response).mapCmd fun c => nomatch c)))).2 =
        (lb₂.execProgram (RouteM.mapResponse g (RouteM.mapResponse f
          (((h b cap).map RouteResult.response).mapCmd fun c => nomatch c)))).2
      unfold Loopback.execProgram
      rw [read_mapResponse_bind_answer, read_mapResponse_bind_answer]
      exact Loopback.runProgram_read_congr lb₁ lb₂ hnow hrng hcall hrunCall hmint ((h b cap).map _)
        (Loopback.NoWatch.map _ hnw) (Loopback.ReadQueriesAgree.map _ hag)

/-- **Read confidentiality of a non-live read route.** Two `Loopback` states serving
`Web.router config s` at the same `now_ms`, `rngCounter`, `nextCall`, `runCall` and `mint` answer a
`GET` of the route alike, whatever else differs, when for whoever the request authenticates as the
handler asks no live query and each query it asks has the same outcome on both databases. -/
private theorem read_confidential (config : Config) (s : Web.Settings) {U Env Cred α β : Type}
    (sub : SubRouter RookeryDb RookeryError Cmd U Env Empty Empty Cred) (mountKey name : String)
    (route : Route α β) (access : Access U) (policy : Option RoutePolicy)
    (handle : α → β → Ctx Env → access.Cap → ReadRouteM RookeryDb RookeryError Http.Response)
    (hmethodOk : route.method = .get ∨ route.method = .head)
    (lb₁ lb₂ : Loopback RookeryDb RookeryError Cmd) (a : α) (req : Http.Request)
    (hmem : sub.mountEndpoint mountKey (.read name route access policy handle hmethodOk) ∈
      (Web.router config s).endpoints)
    (hpure : sub.auth.resolve.isDb = false)
    (hget : route.method = .get) (hmethod : req.method = route.method)
    (hpath : req.path = (sub.under route).path.print a)
    (hrouter₁ : lb₁.router = Web.router config s) (hrouter₂ : lb₂.router = Web.router config s)
    (hnow : lb₁.now_ms = lb₂.now_ms) (hrng : lb₁.rngCounter = lb₂.rngCounter)
    (hcall : lb₁.nextCall = lb₂.nextCall) (hrunCall : lb₁.runCall = lb₂.runCall)
    (hmint : lb₁.mint = lb₂.mint)
    (hhandle : ∀ (auth : Option (AuthenticatedAs U)) (b : β) (cap : access.Cap),
      (∀ u, auth = some u → sub.auth.authenticate (arriving lb₁.now_ms req) = some u) →
      access.resolve auth = .ok cap →
      Loopback.NoWatch (handle a b (sub.auth.context {} (arriving lb₁.now_ms req) sub.env) cap) ∧
      Loopback.ReadQueriesAgree lb₁.now_ms (fun m q => lb₁.runQuery m lb₁.db q)
        (fun m q => lb₂.runQuery m lb₂.db q) lb₁.rngCounter
        (handle a b (sub.auth.context {} (arriving lb₁.now_ms req) sub.env) cap)) :
    (lb₁.send req).2 = (lb₂.send req).2 := by
  have hsend₁ := send_eq_execProgram config s lb₁ req hrouter₁
  have hsend₂ := send_eq_execProgram config s lb₂ req hrouter₂
  dsimp only at hsend₁ hsend₂
  rw [← hnow] at hsend₂
  rw [hsend₁, hsend₂]
  change (lb₁.execProgram ((Web.router config s).decide (arriving lb₁.now_ms req))).2 =
    (lb₂.execProgram ((Web.router config s).decide (arriving lb₁.now_ms req))).2
  obtain ⟨hpm, hpp, -, -⟩ := Router.prepareRequest_get
    { req with arrived_ms := if req.arrived_ms == 0 then lb₁.now_ms else req.arrived_ms } (hmethod.trans hget)
  change (arriving lb₁.now_ms req).method = _ at hpm
  change (arriving lb₁.now_ms req).path = _ at hpp
  generalize arriving lb₁.now_ms req = preq at hhandle hpm hpp ⊢
  have hdecide := (Web.router config s).decide_read_link sub mountKey name route access policy handle
    hmethodOk a preq (router_routesDisjoint config s) hmem (hpm.trans hget.symm) (hpp.trans hpath)
  rw [hdecide, show (Web.router config s).cors = none from rfl,
    show (Web.router config s).proxy = {} from rfl]
  dsimp only
  have hmut : ((sub.auth.context {} preq sub.env).request.method.isMutating) = false := by
    rw [show (sub.auth.context {} preq sub.env).request.method = .get from hpm]; rfl
  obtain ⟨resp, hg⟩ | ⟨auth, hauth, hg⟩ := guard_read_shape sub.auth access.authMode
    ((policy.or sub.defaultPolicy).getD {}) access.authz sub.formatError
    (sub.auth.context {} preq sub.env) (sub.auth.extract preq) _ hpure hmut
  · rw [hg]
    simp [Loopback.execProgram, RouteM.mapResponse, Db.Workflow.Of.map, Db.Workflow.Of.bind,
      RouteResult.mapResponse, RouteResult.answer]
  · rw [hg]
    exact read_run_congr lb₁ lb₂ hnow hrng hcall hrunCall hmint _ _ _ _ _ _ _
      fun b cap => hhandle auth b cap hauth

private theorem tableMap_filter_and {K V : Type} (m : TableMap K V) (p q : V → Bool) :
    m.filter (fun v => p v && q v) = (m.filter p).filter q := by
  unfold TableMap.filter
  induction m.entries with
  | nil => rfl
  | cons kv rest ih =>
    cases hp : p kv.2 <;> cases hq : q kv.2 <;> simp [hp, hq, ih]

private theorem postsOf_runQuery_congr (config : Config) (name : String)
    (cursor? : Option TimelineCursor) (m : Moment) {db₁ db₂ : RookeryDb}
    (hposts : db₁.posts.filter (·.author == name) = db₂.posts.filter (·.author == name)) :
    (postsOf config name cursor?).runQuery m db₁ = (postsOf config name cursor?).runQuery m db₂ := by
  let keyset? := cursor?.map fun c =>
    KeysetCursor.of2 posts.col.posted_s c.posted_s posts.col.id c.id .desc
  change Except.ok (db₁.posts.scanKeyset (·.author == name) postOrder.before keyset?
      (fun c v => c.eval v) config.timelineMax) =
    Except.ok (db₂.posts.scanKeyset (·.author == name) postOrder.before keyset?
      (fun c v => c.eval v) config.timelineMax)
  refine congrArg Except.ok (TableMap.scanKeyset_eq_of_filter_eq _ _ _ _ ?_)
  rw [tableMap_filter_and, tableMap_filter_and, hposts]

private theorem profileQuery_runQuery_congr (config : Config) (name : String)
    (cursor? : Option TimelineCursor) (m : Moment) {db₁ db₂ : RookeryDb}
    (hmem : db₁.members.get name = db₂.members.get name)
    (hposts : db₁.posts.filter (·.author == name) = db₂.posts.filter (·.author == name)) :
    (profileQuery config name cursor?).runQuery m db₁ =
      (profileQuery config name cursor?).runQuery m db₂ := by
  unfold profileQuery
  rw [DbM.both_runQuery, DbM.both_runQuery,
    TableRef.get_congr RookeryDb.membersRef name m hmem,
    postsOf_runQuery_congr config name cursor? m hposts]

/-- **Per-route read confidentiality on `GET /u/<slug>` (`Rookery.profile_confidential`).**
Across any two `Loopback` states serving `Web.router config s` at the same `now_ms`, `rngCounter`,
`nextCall`, `runCall`, and `mint` — even when `commits`, `nextId`, `sessions`, `failures`,
`apiKeys`, `follows`, `windows`, and every other account's `members` and `posts` differ arbitrarily —
if `lb₁.db` and `lb₂.db` agree on `slug`'s member row and `slug`'s posts, `Loopback.send` produces
the exact same `Http.Response`. -/
theorem profile_confidential (config : Config) (s : Web.Settings)
    (lb₁ lb₂ : Loopback RookeryDb RookeryError Cmd)
    (slug : Slug) (req : Http.Request)
    (hmethod : req.method = Web.Routes.profile.method := by rfl)
    (hpath : req.path = Web.Routes.profile.path.print slug := by rfl)
    (hrouter₁ : lb₁.router = Web.router config s := by rfl)
    (hrouter₂ : lb₂.router = Web.router config s := by rfl)
    (hnow : lb₁.now_ms = lb₂.now_ms := by rfl)
    (hrng : lb₁.rngCounter = lb₂.rngCounter := by rfl)
    (hcall : lb₁.nextCall = lb₂.nextCall := by rfl)
    (hrunCall : lb₁.runCall = lb₂.runCall := by rfl)
    (hmint : lb₁.mint = lb₂.mint := by rfl)
    (hq₁ : ∀ {β : Type} (m : Moment) (q : QueryM RookeryDb RookeryError β),
      lb₁.runQuery m lb₁.db q =
        match q.runQuery m lb₁.db with | .ok a => .ok a | .error e => .aborted e := by intros; rfl)
    (hq₂ : ∀ {β : Type} (m : Moment) (q : QueryM RookeryDb RookeryError β),
      lb₂.runQuery m lb₂.db q =
        match q.runQuery m lb₂.db with | .ok a => .ok a | .error e => .aborted e := by intros; rfl)
    (hmember : ∀ name : Name, Name.ofString? slug.text = some name →
      lb₁.db.members.get name.val = lb₂.db.members.get name.val)
    (hposts : ∀ name : Name, Name.ofString? slug.text = some name →
      lb₁.db.posts.filter (·.author == name.val) = lb₂.db.posts.filter (·.author == name.val)) :
    (lb₁.send req).2 = (lb₂.send req).2 := by
  have hmem : (Web.browserSubRouter config s).mountEndpoint "0:/"
      (.read "profile" Web.Routes.profile .optional (some (Web.browserPolicy s)) Web.profileHandle) ∈
      (Web.router config s).endpoints :=
    List.mem_append_left _ (List.mem_append_right _
      (List.mem_map_of_mem (by simp [Web.browserSubRouter])))
  refine read_confidential config s _ _ _ _ _ _ _ _ lb₁ lb₂ slug req hmem rfl rfl hmethod hpath
    hrouter₁ hrouter₂ hnow hrng hcall hrunCall hmint fun _ cursor? _ _ _ => ?_
  dsimp only [Web.profileHandle, AuthScheme.context, Web.browserSubRouter]
  cases hn : Name.ofString? slug.text with
  | none => exact ⟨trivial, trivial⟩
  | some name =>
    refine ⟨fun o => by cases o <;> trivial, ?_, ?_⟩
    · dsimp only
      rw [hq₁, hq₂,
        profileQuery_runQuery_congr config name.val cursor? _ (hmember name hn) (hposts name hn)]
    · dsimp only [RouteM.withQuery]
      cases lb₁.runQuery { now_ms := lb₁.now_ms, seed := UInt64.ofNat lb₁.rngCounter } lb₁.db
        (profileQuery config name.val cursor?) <;> trivial

/-! ## Read confidentiality of the timeline, the `/api` reads and a profile's posts -/

/-- What a timeline read by `n` may see, the same in both databases: the follow rows of `n`'s, and
the posts of `n` and of the accounts those rows name. Each is compared as `profile_confidential`
compares a profile's posts, as the list `TableMap.filter` gives in stored order. That asks more
than the answer depends on: the scan orders by time, number and then primary key, so two databases
holding the same such posts in another stored order answer alike, which is not proved here. -/
structure SameTimeline (n : String) (db₁ db₂ : RookeryDb) : Prop where
  follows : db₁.follows.filter (·.follower == n) = db₂.follows.filter (·.follower == n)
  posts : ∀ authors : List String,
    (∀ a ∈ authors, a = n ∨ ∃ f ∈ db₁.follows.filter (·.follower == n), f.followee = a) →
    db₁.posts.filter (fun p => authors.contains p.author) =
      db₂.posts.filter (fun p => authors.contains p.author)

private theorem timelineQuery_runQuery_congr (config : Config) (n : String)
    (cursor? : Option TimelineCursor) (m : Moment) {db₁ db₂ : RookeryDb} (h : SameTimeline n db₁ db₂) :
    (timelineQuery config n cursor?).runQuery m db₁ = (timelineQuery config n cursor?).runQuery m db₂ := by
  unfold timelineQuery
  refine DbM.bind_runQuery_congr ?_ fun following hf => ?_
  · exact congrArg Except.ok
      (TableMap.scanInOrder_eq_of_filter_eq (p := fun f : Follow => f.follower == n) _ _ h.follows)
  · have hfollowing : db₁.follows.scanInOrder (fun f : Follow => f.follower == n)
        (OrderBy.pk (t := RookeryDb.followsCodec)).before maxFollowed = following := Except.ok.inj hf
    have hposts := h.posts (n :: following.map (·.followee)) fun a ha => by
      rcases List.mem_cons.mp ha with rfl | ha
      · exact .inl rfl
      · obtain ⟨f, hfm, rfl⟩ := List.mem_map.mp ha
        exact .inr ⟨f, List.mem_mergeSort.mp (List.mem_of_mem_take (hfollowing ▸ hfm)), rfl⟩
    let keyset? := cursor?.map fun c =>
      KeysetCursor.of2 posts.col.posted_s c.posted_s posts.col.id c.id .desc
    change Except.ok (db₁.posts.scanKeyset (fun p => (n :: following.map (·.followee)).contains p.author)
        postOrder.before keyset? (fun c v => c.eval v) config.timelineMax) =
      Except.ok (db₂.posts.scanKeyset (fun p => (n :: following.map (·.followee)).contains p.author)
        postOrder.before keyset? (fun c v => c.eval v) config.timelineMax)
    refine congrArg Except.ok (TableMap.scanKeyset_eq_of_filter_eq _ _ _ _ ?_)
    rw [tableMap_filter_and, tableMap_filter_and, hposts]

private theorem watchTimelineQuery_runQuery_congr (config : Config) (at_s : Int64) (n : String)
    (sid : Int64) (cursor? : Option TimelineCursor) (m : Moment) {db₁ db₂ : RookeryDb}
    (hsession : db₁.sessions.get sid = db₂.sessions.get sid) (h : SameTimeline n db₁ db₂) :
    (watchTimelineQuery config at_s n sid cursor?).runQuery m db₁ =
      (watchTimelineQuery config at_s n sid cursor?).runQuery m db₂ := by
  unfold watchTimelineQuery
  refine DbM.bind_runQuery_congr ?_ fun holder _ => ?_
  · unfold Auth.Rows.Sessions.holder
    exact DbM.bind_runQuery_congr (TableRef.get_congr RookeryDb.sessionsRef sid m hsession) fun r _ => by
      cases r <;> rfl
  · split
    · exact DbM.bind_runQuery_congr (timelineQuery_runQuery_congr config n cursor? m h) fun _ _ => rfl
    · rfl

private theorem apiTimelineQuery_runQuery_congr (config : Config) (n : String) (token : Int64)
    (cursor? : Option TimelineCursor) (m : Moment) {db₁ db₂ : RookeryDb}
    (hmember : db₁.members.get n = db₂.members.get n) (h : SameTimeline n db₁ db₂) :
    (apiTimelineQuery config n token cursor?).runQuery m db₁ =
      (apiTimelineQuery config n token cursor?).runQuery m db₂ := by
  unfold apiTimelineQuery
  refine DbM.bind_runQuery_congr ?_ fun r _ => ?_
  · unfold bearerQuery
    exact DbM.bind_runQuery_congr (TableRef.get_congr RookeryDb.membersRef n m hmember) fun _ _ => rfl
  · cases r with
    | none => rfl
    | some _ => exact timelineQuery_runQuery_congr config n cursor? m h

/-- **Read confidentiality on `GET /timeline` (`Rookery.timeline_confidential`).** Across any two
`Loopback` states serving `Web.router config s` at the same `now_ms`, `rngCounter`, `nextCall`,
`runCall` and `mint`, whatever else differs — `members`, `windows`, `failures`, `apiKeys`, every
other session, every other account's follow rows and the posts of accounts the reader does not
follow — `Loopback.send` produces the exact same `Http.Response` if, for whoever the request's
session cookie authenticates as (`arriving`), the databases agree on that session's row and on the
reader's timeline (`SameTimeline`). A request that authenticates as nobody is answered alike with
no hypothesis on the databases. -/
theorem timeline_confidential (config : Config) (s : Web.Settings)
    (lb₁ lb₂ : Loopback RookeryDb RookeryError Cmd) (req : Http.Request)
    (hmethod : req.method = Web.Routes.timeline.method := by rfl)
    (hpath : req.path = Web.Routes.timeline.path.print () := by rfl)
    (hrouter₁ : lb₁.router = Web.router config s := by rfl)
    (hrouter₂ : lb₂.router = Web.router config s := by rfl)
    (hnow : lb₁.now_ms = lb₂.now_ms := by rfl)
    (hrng : lb₁.rngCounter = lb₂.rngCounter := by rfl)
    (hcall : lb₁.nextCall = lb₂.nextCall := by rfl)
    (hrunCall : lb₁.runCall = lb₂.runCall := by rfl)
    (hmint : lb₁.mint = lb₂.mint := by rfl)
    (hq₁ : ∀ {β : Type} (m : Moment) (q : QueryM RookeryDb RookeryError β),
      lb₁.runQuery m lb₁.db q =
        match q.runQuery m lb₁.db with | .ok a => .ok a | .error e => .aborted e := by intros; rfl)
    (hq₂ : ∀ {β : Type} (m : Moment) (q : QueryM RookeryDb RookeryError β),
      lb₂.runQuery m lb₂.db q =
        match q.runQuery m lb₂.db with | .ok a => .ok a | .error e => .aborted e := by intros; rfl)
    (hsee : ∀ me : AuthenticatedAs Web.BrowserUser,
      (Web.browserAuth s).authenticate (arriving lb₁.now_ms req) = some me →
      lb₁.db.sessions.get me.user.session = lb₂.db.sessions.get me.user.session ∧
        SameTimeline me.user.name.val lb₁.db lb₂.db) :
    (lb₁.send req).2 = (lb₂.send req).2 := by
  have hmem : (Web.browserSubRouter config s).mountEndpoint "0:/"
      (.read "timeline" Web.Routes.timeline .required (some (Web.browserPolicy s)) fun () cursor? ctx me =>
        RouteM.withQuery
          (watchTimelineQuery ctx.env.config ctx.now_s me.user.name.val me.user.session cursor?)
          fun res => return Web.renderTimelineFragment ctx.env.settings (Web.viewer me) res) ∈
      (Web.router config s).endpoints :=
    List.mem_append_left _ (List.mem_append_right _
      (List.mem_map_of_mem (by simp [Web.browserSubRouter])))
  refine read_confidential config s _ _ _ _ _ _ _ _ lb₁ lb₂ () req hmem rfl rfl hmethod hpath
    hrouter₁ hrouter₂ hnow hrng hcall hrunCall hmint fun auth cursor? me hauth hres => ?_
  cases auth with
  | none => cases hres
  | some me' =>
    cases hres
    obtain ⟨hsession, hsame⟩ := hsee me (hauth me rfl)
    dsimp only [AuthScheme.context, Web.browserSubRouter]
    refine ⟨fun o => by cases o <;> trivial, ?_, ?_⟩
    · dsimp only
      rw [hq₁, hq₂, watchTimelineQuery_runQuery_congr config _ _ _ cursor? _ hsession hsame]
    · dsimp only [RouteM.withQuery]
      cases lb₁.runQuery { now_ms := lb₁.now_ms, seed := UInt64.ofNat lb₁.rngCounter } lb₁.db
        (watchTimelineQuery config _ me.user.name.val me.user.session cursor?) <;> trivial

/-- **Read confidentiality on `GET /api/timeline` (`Rookery.api_timeline_confidential`).** As
`timeline_confidential`, for a bot: the two responses are the same if, for whoever the request's
bearer token authenticates as (`arriving`), the databases agree on that member's row, which holds
the token's generation, and on the bot's timeline (`SameTimeline`). -/
theorem api_timeline_confidential (config : Config) (s : Web.Settings)
    (lb₁ lb₂ : Loopback RookeryDb RookeryError Cmd) (req : Http.Request)
    (hmethod : req.method = Web.Routes.apiTimeline.method := by rfl)
    (hpath : req.path = ((Web.apiSubRouter config s).under Web.Routes.apiTimeline).path.print () := by rfl)
    (hrouter₁ : lb₁.router = Web.router config s := by rfl)
    (hrouter₂ : lb₂.router = Web.router config s := by rfl)
    (hnow : lb₁.now_ms = lb₂.now_ms := by rfl)
    (hrng : lb₁.rngCounter = lb₂.rngCounter := by rfl)
    (hcall : lb₁.nextCall = lb₂.nextCall := by rfl)
    (hrunCall : lb₁.runCall = lb₂.runCall := by rfl)
    (hmint : lb₁.mint = lb₂.mint := by rfl)
    (hq₁ : ∀ {β : Type} (m : Moment) (q : QueryM RookeryDb RookeryError β),
      lb₁.runQuery m lb₁.db q =
        match q.runQuery m lb₁.db with | .ok a => .ok a | .error e => .aborted e := by intros; rfl)
    (hq₂ : ∀ {β : Type} (m : Moment) (q : QueryM RookeryDb RookeryError β),
      lb₂.runQuery m lb₂.db q =
        match q.runQuery m lb₂.db with | .ok a => .ok a | .error e => .aborted e := by intros; rfl)
    (hsee : ∀ me : AuthenticatedAs Web.BotUser,
      (Web.apiAuthScheme s).authenticate (arriving lb₁.now_ms req) = some me →
      lb₁.db.members.get me.user.name.val = lb₂.db.members.get me.user.name.val ∧
        SameTimeline me.user.name.val lb₁.db lb₂.db) :
    (lb₁.send req).2 = (lb₂.send req).2 := by
  have hmem : ∃ key, (Web.apiSubRouter config s).mountEndpoint key
      (.read "api-timeline" Web.Routes.apiTimeline .required none fun () cursor? ctx me => do
        let out ← RouteM.runQuery
          (apiTimelineQuery ctx.env.config me.user.name.val me.user.generation cursor?)
        return Web.onApiOutcome Web.feedJson out) ∈ (Web.router config s).endpoints :=
    ⟨_, List.mem_append_right _ (List.mem_map_of_mem (List.mem_iff_getElem?.mpr ⟨0, rfl⟩))⟩
  obtain ⟨key, hmem⟩ := hmem
  refine read_confidential config s _ _ _ _ _ _ _ _ lb₁ lb₂ () req hmem rfl rfl hmethod hpath
    hrouter₁ hrouter₂ hnow hrng hcall hrunCall hmint fun auth cursor? me hauth hres => ?_
  cases auth with
  | none => cases hres
  | some me' =>
    cases hres
    obtain ⟨hmember, hsame⟩ := hsee me (hauth me rfl)
    dsimp only [AuthScheme.context, Web.apiSubRouter]
    refine ⟨fun _ => trivial, ?_, trivial⟩
    dsimp only
    rw [hq₁, hq₂, apiTimelineQuery_runQuery_congr config _ _ cursor? _ hmember hsame]

/-- **Read confidentiality on `GET /api/u/<slug>` (`Rookery.api_profile_confidential`).** As
`profile_confidential`, for the JSON API: if the two databases agree on `slug`'s member row and
`slug`'s posts, `Loopback.send` produces the exact same `Http.Response`, whatever else differs. -/
theorem api_profile_confidential (config : Config) (s : Web.Settings)
    (lb₁ lb₂ : Loopback RookeryDb RookeryError Cmd)
    (slug : Slug) (req : Http.Request)
    (hmethod : req.method = Web.Routes.apiProfile.method := by rfl)
    (hpath : req.path = ((Web.apiSubRouter config s).under Web.Routes.apiProfile).path.print slug := by rfl)
    (hrouter₁ : lb₁.router = Web.router config s := by rfl)
    (hrouter₂ : lb₂.router = Web.router config s := by rfl)
    (hnow : lb₁.now_ms = lb₂.now_ms := by rfl)
    (hrng : lb₁.rngCounter = lb₂.rngCounter := by rfl)
    (hcall : lb₁.nextCall = lb₂.nextCall := by rfl)
    (hrunCall : lb₁.runCall = lb₂.runCall := by rfl)
    (hmint : lb₁.mint = lb₂.mint := by rfl)
    (hq₁ : ∀ {β : Type} (m : Moment) (q : QueryM RookeryDb RookeryError β),
      lb₁.runQuery m lb₁.db q =
        match q.runQuery m lb₁.db with | .ok a => .ok a | .error e => .aborted e := by intros; rfl)
    (hq₂ : ∀ {β : Type} (m : Moment) (q : QueryM RookeryDb RookeryError β),
      lb₂.runQuery m lb₂.db q =
        match q.runQuery m lb₂.db with | .ok a => .ok a | .error e => .aborted e := by intros; rfl)
    (hmember : ∀ name : Name, Name.ofString? slug.text = some name →
      lb₁.db.members.get name.val = lb₂.db.members.get name.val)
    (hposts : ∀ name : Name, Name.ofString? slug.text = some name →
      lb₁.db.posts.filter (·.author == name.val) = lb₂.db.posts.filter (·.author == name.val)) :
    (lb₁.send req).2 = (lb₂.send req).2 := by
  have hmem : ∃ key, (Web.apiSubRouter config s).mountEndpoint key
      (.read "api-profile" Web.Routes.apiProfile .anon none fun whom cursor? ctx () => do
        match Name.ofString? whom.text with
        | none => return Web.jsonError "no such account" 404
        | some name =>
          let out ← RouteM.runQuery (profileQuery ctx.env.config name.val cursor?)
          return Web.onApiOutcome (fun (_, posts) => Web.feedJson posts) out) ∈
      (Web.router config s).endpoints :=
    ⟨_, List.mem_append_right _ (List.mem_map_of_mem (List.mem_iff_getElem?.mpr ⟨5, rfl⟩))⟩
  obtain ⟨key, hmem⟩ := hmem
  refine read_confidential config s _ _ _ _ _ _ _ _ lb₁ lb₂ slug req hmem rfl rfl hmethod hpath
    hrouter₁ hrouter₂ hnow hrng hcall hrunCall hmint fun _ cursor? _ _ _ => ?_
  dsimp only [AuthScheme.context, Web.apiSubRouter]
  cases hn : Name.ofString? slug.text with
  | none => exact ⟨trivial, trivial⟩
  | some name =>
    refine ⟨fun _ => trivial, ?_, trivial⟩
    dsimp only
    rw [hq₁, hq₂,
      profileQuery_runQuery_congr config name.val cursor? _ (hmember name hn) (hposts name hn)]

open scoped Lanes.Html in
/-- **Read confidentiality on `GET /u/<slug>/posts` (`Rookery.profile_posts_confidential`).** The
fragment of `slug`'s posts depends on those posts alone: if the two databases agree on them,
`Loopback.send` produces the exact same `Http.Response`, whatever else differs. -/
theorem profile_posts_confidential (config : Config) (s : Web.Settings)
    (lb₁ lb₂ : Loopback RookeryDb RookeryError Cmd)
    (slug : Slug) (req : Http.Request)
    (hmethod : req.method = Web.Routes.profilePosts.method := by rfl)
    (hpath : req.path = Web.Routes.profilePosts.path.print slug := by rfl)
    (hrouter₁ : lb₁.router = Web.router config s := by rfl)
    (hrouter₂ : lb₂.router = Web.router config s := by rfl)
    (hnow : lb₁.now_ms = lb₂.now_ms := by rfl)
    (hrng : lb₁.rngCounter = lb₂.rngCounter := by rfl)
    (hcall : lb₁.nextCall = lb₂.nextCall := by rfl)
    (hrunCall : lb₁.runCall = lb₂.runCall := by rfl)
    (hmint : lb₁.mint = lb₂.mint := by rfl)
    (hq₁ : ∀ {β : Type} (m : Moment) (q : QueryM RookeryDb RookeryError β),
      lb₁.runQuery m lb₁.db q =
        match q.runQuery m lb₁.db with | .ok a => .ok a | .error e => .aborted e := by intros; rfl)
    (hq₂ : ∀ {β : Type} (m : Moment) (q : QueryM RookeryDb RookeryError β),
      lb₂.runQuery m lb₂.db q =
        match q.runQuery m lb₂.db with | .ok a => .ok a | .error e => .aborted e := by intros; rfl)
    (hposts : ∀ name : Name, Name.ofString? slug.text = some name →
      lb₁.db.posts.filter (·.author == name.val) = lb₂.db.posts.filter (·.author == name.val)) :
    (lb₁.send req).2 = (lb₂.send req).2 := by
  have hmem : (Web.browserSubRouter config s).mountEndpoint "0:/"
      (.read "profile-posts" Web.Routes.profilePosts .anon (some (Web.browserPolicy s))
        fun whom cursor? ctx () => do
          match Name.ofString? whom.text with
          | none => return Web.fragment <p>"No such account."</p>
          | some name =>
            RouteM.withQuery (postsOf ctx.env.config name.val cursor?) fun
              | .ok posts => return Web.fragment (Web.Feed posts)
              | .error _ => return Web.unavailable) ∈
      (Web.router config s).endpoints :=
    List.mem_append_left _ (List.mem_append_right _
      (List.mem_map_of_mem (List.mem_iff_getElem?.mpr ⟨14, rfl⟩)))
  refine read_confidential config s _ _ _ _ _ _ _ _ lb₁ lb₂ slug req hmem rfl rfl hmethod hpath
    hrouter₁ hrouter₂ hnow hrng hcall hrunCall hmint fun _ cursor? _ _ _ => ?_
  dsimp only [AuthScheme.context, Web.browserSubRouter]
  cases hn : Name.ofString? slug.text with
  | none => exact ⟨trivial, trivial⟩
  | some name =>
    refine ⟨fun o => by cases o <;> trivial, ?_, ?_⟩
    · dsimp only
      rw [hq₁, hq₂, postsOf_runQuery_congr config name.val cursor? _ (hposts name hn)]
    · dsimp only [RouteM.withQuery]
      cases lb₁.runQuery { now_ms := lb₁.now_ms, seed := UInt64.ofNat lb₁.rngCounter } lb₁.db
        (postsOf config name.val cursor?) <;> trivial

end Rookery
