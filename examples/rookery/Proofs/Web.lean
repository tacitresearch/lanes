import Rookery.Web
import Lanes.Proofs

/-! # Rookery's router: auth and CSRF guards before the database, `/api` principal-to-command write authorization, and `/u/<slug>` read confidentiality -/

namespace Rookery

open Lanes Lanes.Db Lanes.Http

/-- Unauthenticated requests to any protected browser or API route (any route with
`policy.auth = .required`) return `.pure` (zero DB/crypto/ext effects). -/
theorem router_requires_auth (config : Config) (s : Web.Settings) (req : Http.Request)
    (hprot : ∀ ep ∈ (Web.router config s).endpoints, ∀ r,
      (r = (Web.router config s).normalizeReq req ∨
        (req.method = .head ∧ r = { (Web.router config s).normalizeReq req with method := .get })) →
      ep.matchesReq r = true → ep.policy.auth = .required)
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
  · simp [AuthScheme.authenticate, hbrowser']
  · simp [AuthScheme.authenticate, hapi']

/-- Rookery's router requires a logged-in user on exactly the endpoints named here: logging out,
a token, the timeline, posting, deleting, following, and their `/api` calls. -/
theorem router_protected (config : Config) (s : Web.Settings) :
    ∀ ep ∈ (Web.router config s).endpoints, ep.policy.auth = .required ↔
      ep.name ∈ ["logout", "token", "timeline", "timeline-live", "post", "delete", "follow",
        "unfollow", "api-timeline", "api-post", "api-delete", "api-follow", "api-unfollow"] := by
  simp only [Web.router, Router.mount, Router.empty, List.nil_append, List.mem_append,
    Web.browserSubRouter, Web.apiSubRouter, SubRouter.mount, List.mem_map]
  rintro _ (⟨ep, hep, rfl⟩ | ⟨ep, hep, rfl⟩) <;>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hep <;>
    rcases hep with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl <;>
    simp [Endpoint.static, Endpoint.read, Endpoint.write, Access.authMode, Web.browserActionEndpoint,
      Web.apiMutationEndpoint, Web.browserPolicy, RoutePolicy.api]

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

/-- Every mutating browser request (any non-`/api` route) failing `(Web.browserAuth s).checkCsrf` —
`Request.sameOrigin` on anonymous `/signup` and `/login` (`anonCsrf = none`), and both
`Request.sameOrigin` and per-session `Auth.checkForm` when authenticated — returns `.done`
(zero DB/crypto/ext effects). -/
theorem router_enforces_csrf (config : Config) (s : Web.Settings) (req : Http.Request)
    (hmut : req.method.isMutating = true)
    (hnotApi : Http.Endpoint.stripPrefix ["api"] req.path = none)
    (hfail : (Web.browserAuth s).checkCsrf req ((Web.browserAuth s).authenticate req) = false) :
    ((Web.router config s).decide req).isDone = true := by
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
    all_goals exact .inr ⟨rfl, hfail⟩
  · exfalso
    simp [hnotApi] at hmatch

/-! ## Principal → command write authorization (`Rookery.api_commands_as_caller`) -/

private theorem mounted_run_commandsHold {U Env : Type}
    (sub : SubRouter RookeryDb Cmd U RookeryError Env)
    (ep : Endpoint RookeryDb Cmd U RookeryError Env)
    (Allowed : ∀ {β : Type}, Cmd β → Prop)
    {r : Http.Request} {eff : RouteProgram RookeryDb Cmd RookeryError RouteResult}
    (hrun :
      (((Http.Endpoint.stripPrefix sub.prefixSegs r.path).map fun rest => { r with path := rest }).bind
        ep.match?).map
        (fun fn =>
          let ctx := sub.auth.context {} r sub.env
          let auth := sub.auth.authenticate r
          (guard sub.auth ep.policy ep.authz sub.formatError ctx auth (fn ctx)).mapResponse
            (fun resp => Cors.applyOpt sub.cors r (sub.middleware r resp))) = some eff)
    (hfn : ∀ rest fn ctx auth',
      Http.Endpoint.stripPrefix sub.prefixSegs r.path = some rest →
      (sub.auth.checkDb = none → auth' = sub.auth.authenticate r) →
      ep.match? { r with path := rest } = some fn →
      RouteProgram.CommandsHold Allowed (fn ctx auth')) :
    RouteProgram.CommandsHold Allowed eff := by
  simp only [Option.map_eq_some_iff, Option.bind_eq_some_iff] at hrun
  obtain ⟨fn, ⟨r', ⟨rest, hstrip, rfl⟩, hm⟩, rfl⟩ := hrun
  exact RouteProgram.CommandsHold.mapResponse _
    (guard_commandsHold _ _ _ _ _ _ _ Allowed fun auth' hdb _ _ =>
      hfn rest fn _ auth' hstrip hdb hm)

private theorem apiMutationEndpoint_commandsHold (policy : RoutePolicy) (name : String)
    (route : TypedRoute Unit Unit) (op : Web.Change → Option Action)
    (hmethod : route.method ≠ .get ∧ route.method ≠ .head)
    {a : AuthenticatedAs Web.BotUser} {r' : Http.Request}
    {fn : Ctx Web.AppEnv → Option (AuthenticatedAs Web.BotUser) →
      RouteProgram RookeryDb Cmd RookeryError RouteResult}
    (hm : (Web.apiMutationEndpoint policy name route op hmethod).match? r' = some fn)
    (ctx : Ctx Web.AppEnv) :
    RouteProgram.CommandsHold (fun c => c.name = a.user.name) (fn ctx (some a)) := by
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
      dsimp only [Bind.bind, Pure.pure, RouteProgram.runTxn, Db.Program.Of.bind, Db.Program.Of.map]
      exact ⟨rfl, fun _ => trivial⟩

/-- **Principal → command write authorization on `/api` (`Rookery.api_commands_as_caller`).**
For any `/api` request `req` authenticated as `a` under `Web.apiAuthScheme s`, every database write
command `.txn c` reachable in `((Web.router config s).decide req)` acts strictly as `a.user.name`. -/
theorem api_commands_as_caller (config : Config) (s : Web.Settings) (req : Http.Request)
    (hapi : (Http.Endpoint.stripPrefix ["api"] req.path).isSome = true)
    {a : AuthenticatedAs Web.BotUser}
    (hauth : (Web.apiAuthScheme s).authenticate req = some a) :
    RouteProgram.CommandsHold (fun c => c.name = a.user.name) ((Web.router config s).decide req) := by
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
      RouteProgram.CommandsHold (fun c => c.name = a.user.name) eff := by
    intro r hrpath hrauth hrun'
    simp only [Web.router, Router.mount, Router.empty, List.nil_append, List.mem_append,
      SubRouter.mount, List.mem_map] at hmem
    rcases hmem with ⟨ep', hep', rfl⟩ | ⟨ep', hep', rfl⟩
    · refine mounted_run_commandsHold (Web.browserSubRouter config s) ep' _ hrun'
        fun rest' fn ctx auth' hst _ hm => ?_
      have hrst : rest' = "api" :: rest := by
        simpa [Web.browserSubRouter, Endpoint.stripPrefix, hrpath] using hst.symm
      subst hrst
      simp only [Web.browserSubRouter, List.mem_cons, List.not_mem_nil, or_false] at hep'
      rcases hep' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact Endpoint.static_commandsHold _ _ _ hm ctx auth'
      · exact Endpoint.read_commandsHold _ _ _ _ _ _ _ hm ctx auth'
      · exact Endpoint.read_commandsHold _ _ _ _ _ _ _ hm ctx auth'
      · simp [Endpoint.write, Web.Routes.signUp, TypedRoute.post, TypedRoute.match?, RoutePath.exact, Path.seg] at hm
      · simp [Endpoint.write, Web.Routes.logIn, TypedRoute.post, TypedRoute.match?, RoutePath.exact, Path.seg] at hm
      · simp [Endpoint.write, Web.Routes.logOut, TypedRoute.post, TypedRoute.match?, RoutePath.exact, Path.seg] at hm
      · simp [Endpoint.write, Web.Routes.token, TypedRoute.post, TypedRoute.match?, RoutePath.exact, Path.seg] at hm
      · exact Endpoint.read_commandsHold _ _ _ _ _ _ _ hm ctx auth'
      · exact Endpoint.read_commandsHold _ _ _ _ _ _ _ hm ctx auth'
      · simp [Web.browserActionEndpoint, Endpoint.write, Web.Routes.post, TypedRoute.post, TypedRoute.match?, RoutePath.exact, Path.seg] at hm
      · simp [Web.browserActionEndpoint, Endpoint.write, Web.Routes.delete, TypedRoute.post, TypedRoute.match?, RoutePath.exact, Path.seg] at hm
      · simp [Web.browserActionEndpoint, Endpoint.write, Web.Routes.follow, TypedRoute.post, TypedRoute.match?, RoutePath.exact, Path.seg] at hm
      · simp [Web.browserActionEndpoint, Endpoint.write, Web.Routes.unfollow, TypedRoute.post, TypedRoute.match?, RoutePath.exact, Path.seg] at hm
      · exact Endpoint.read_commandsHold _ _ _ _ _ _ _ hm ctx auth'
      · exact Endpoint.read_commandsHold _ _ _ _ _ _ _ hm ctx auth'
    · refine mounted_run_commandsHold (Web.apiSubRouter config s) ep' _ hrun'
        fun rest' fn ctx auth' _ hdb hm => ?_
      have hauth' : auth' = some a := (hdb rfl).trans hrauth
      subst hauth'
      simp only [Web.apiSubRouter, List.mem_cons, List.not_mem_nil, or_false] at hep'
      rcases hep' with rfl | rfl | rfl | rfl | rfl | rfl
      · exact Endpoint.read_commandsHold _ _ _ _ _ _ _ hm ctx (some a)
      · exact apiMutationEndpoint_commandsHold _ _ _ _ _ hm ctx
      · exact apiMutationEndpoint_commandsHold _ _ _ _ _ hm ctx
      · exact apiMutationEndpoint_commandsHold _ _ _ _ _ hm ctx
      · exact apiMutationEndpoint_commandsHold _ _ _ _ _ hm ctx
      · exact Endpoint.read_commandsHold _ _ _ _ _ _ _ hm ctx (some a)
  rw [hnorm, hproxy] at hrun
  rcases hrun with hdirect | ⟨_, hget⟩
  · exact hstep req hpathReq hauth hdirect
  · have hauthGet : (Web.apiAuthScheme s).authenticate { req with method := .get } = some a := by
      simpa [AuthScheme.authenticate, Web.apiAuthScheme, Web.bearer?, Request.header?,
        Request.headerValues] using hauth
    exact hstep { req with method := .get } hpathReq hauthGet hget

/-! ## Per-route read confidentiality (`Rookery.profile_confidential`) -/

private theorem parseMultipart_method_path (r : Http.Request) :
    r.parseMultipart.method = r.method ∧ r.parseMultipart.path = r.path := by
  unfold Http.Request.parseMultipart
  cases hp : r.parsedMultipart with
  | some _ => exact ⟨rfl, rfl⟩
  | none =>
    dsimp only
    cases hb : r.boundary? with
    | none => exact ⟨rfl, rfl⟩
    | some b =>
      dsimp only
      cases hm : Multipart.parse {} b r.body with
      | ok _ => exact ⟨rfl, rfl⟩
      | error _ => exact ⟨rfl, rfl⟩

private theorem prepareRequest_get {r : Http.Request} (hm : r.method = .get) :
    (Router.prepareRequest r).method = .get ∧ (Router.prepareRequest r).path = r.path := by
  unfold Router.prepareRequest
  dsimp only
  let r₁ : Http.Request := { r with headers := r.headers.map fun (k, v) => (k.toLower, v) }
  have ⟨hm₂, hp₂⟩ := parseMultipart_method_path r₁
  have hm₂' : r₁.parseMultipart.method = .get := hm₂.trans hm
  refine ⟨?_, hp₂⟩
  rw [Form.overrideMethod_nonPost (by rw [hm₂']; decide)]
  exact hm₂'

private theorem router_subPreflight_none (config : Config) (s : Web.Settings) (r : Http.Request) :
    (Web.router config s).subPreflight? r = none := by
  unfold Router.subPreflight?
  rw [List.findSome?_eq_none_iff]
  intro ep hmem
  simp only [Web.router, Router.mount, Router.empty, List.nil_append, List.mem_append,
    Web.browserSubRouter, Web.apiSubRouter, SubRouter.mount, List.mem_map] at hmem
  rcases hmem with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> simp

private theorem router_endpoint_rateLimit_none (config : Config) (s : Web.Settings)
    {ep : MountedEndpoint RookeryDb Cmd RookeryError}
    (hmem : ep ∈ (Web.router config s).endpoints) : ep.rateLimit = none := by
  simp only [Web.router, Router.mount, Router.empty, List.nil_append, List.mem_append,
    Web.browserSubRouter, Web.apiSubRouter, SubRouter.mount, List.mem_map] at hmem
  rcases hmem with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl

private theorem send_eq_execEff (config : Config) (s : Web.Settings)
    (lb : Loopback RookeryDb Cmd RookeryError) (req : Http.Request)
    (hrouter : lb.router = Web.router config s) :
    let baseReq : Http.Request :=
      { req with arrived_ms := if req.arrived_ms == 0 then lb.now_ms else req.arrived_ms }
    (lb.send req).2 = (lb.execEff ((Web.router config s).decide (Router.prepareRequest baseReq))).2 := by
  cases lb
  dsimp only at hrouter
  subst hrouter
  intro baseReq
  have hrl : (Web.router config s).rateLimit = none := rfl
  have hcors : (Web.router config s).cors = none := rfl
  have hts : ∀ r, ((Web.router config s).trailingSlash).redirectTarget? r = none := fun _ => rfl
  unfold Loopback.send Router.decide Router.route Loopback.checkSubRateLimit
  dsimp only [baseReq]
  rw [hrl, hcors, hts, router_subPreflight_none config s]
  dsimp only [Option.bind, Option.map]
  cases hf : (Web.router config s).findEndpoint _ with
  | none => rfl
  | some pair =>
    rcases pair with ⟨ep, eff⟩
    have hmem := (Router.findEndpoint_mem (Web.router config s) _ hf).1
    dsimp only [Option.map]
    rw [router_endpoint_rateLimit_none config s hmem]

private theorem assets_serve_u (r : Http.Request) (seg : String) (hp : r.path = ["u", seg]) :
    Static.serve Web.assets r = none := by
  have hstyle : ∀ ct cc, (Static.Asset.ofText ["style.css"] Web.style ct cc).path = ["style.css"] :=
    fun _ _ => rfl
  unfold Static.serve Web.assets
  split
  · rfl
  · simp [List.find?, hstyle, hp]

private theorem read_mapResponse_bind_answer
    (maxChunks : Nat)
    (f g : Http.Response → Http.Response) :
    ∀ p : ReadProgram RookeryDb RookeryError Http.Response,
      (RouteProgram.mapResponse g
        (RouteProgram.mapResponse f
          ((p.map RouteResult.response).mapCmd (fun c => nomatch c : ∀ {β}, Db.NoCmd β → Cmd β)))).bind
        (RouteResult.answer maxChunks) =
      (p.map (fun r => g (f r))).mapCmd (fun c => nomatch c)
  | .done _ => rfl
  | .query q k => by
    unfold RouteProgram.mapResponse
    dsimp only [Db.Program.Of.map, Db.Program.Of.mapCmd, Db.Program.Of.bind]
    exact congrArg (Db.Program.Of.query q) (funext fun o => read_mapResponse_bind_answer maxChunks f g (k o))
  | .watch q k => by
    unfold RouteProgram.mapResponse
    dsimp only [Db.Program.Of.map, Db.Program.Of.mapCmd, Db.Program.Of.bind]
    exact congrArg (Db.Program.Of.watch q) (funext fun o => read_mapResponse_bind_answer maxChunks f g (k o))
  | .txn c _ => nomatch c
  | .call c _ _ => nomatch c
  | .offload op k => by
    unfold RouteProgram.mapResponse
    dsimp only [Db.Program.Of.map, Db.Program.Of.mapCmd, Db.Program.Of.bind]
    exact congrArg (Db.Program.Of.offload op) (funext fun b => read_mapResponse_bind_answer maxChunks f g (k b))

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
    (lb₁ lb₂ : Loopback RookeryDb Cmd RookeryError)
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
  let baseReq : Http.Request :=
    { req with arrived_ms := if req.arrived_ms == 0 then lb₁.now_ms else req.arrived_ms }
  let preq : Http.Request := Router.prepareRequest baseReq
  have hsend₁ := send_eq_execEff config s lb₁ req hrouter₁
  have hsend₂ := send_eq_execEff config s lb₂ req hrouter₂
  dsimp only at hsend₁ hsend₂
  rw [← hnow] at hsend₂
  rw [hsend₁, hsend₂]
  change (lb₁.execEff ((Web.router config s).decide preq)).2 =
    (lb₂.execEff ((Web.router config s).decide preq)).2
  have ⟨hpm, hpp⟩ := prepareRequest_get (r := baseReq) hmethod
  have hpp' : preq.path = ["u", slug.text] := hpp.trans hpath
  have hmatchProfile : Web.Routes.profile.match? preq =
      some (slug, Web.Routes.cursorQuery.parse preq.query) :=
    Web.Routes.profile.match?_link slug preq hpm hpp'
  have hsubNone : (Web.router config s).subPreflight? preq = none :=
    router_subPreflight_none config s preq
  have hassetsNone : Static.serve Web.assets preq = none :=
    assets_serve_u preq slug.text hpp'
  have hmHome : Web.Routes.home.match? preq = none := by
    simp [Web.Routes.home, TypedRoute.withQuery, TypedRoute.get, TypedRoute.match?, RoutePath.exact, Path.root, hpp']
  have hmLoginPg : Web.Routes.login.match? preq = none := by
    simp [Web.Routes.login, TypedRoute.get, TypedRoute.match?, RoutePath.exact, Path.seg, hpp']
  have hmSignUp : Web.Routes.signUp.match? preq = none := by
    simp [Web.Routes.signUp, TypedRoute.post, TypedRoute.match?, show preq.method = .get from hpm]
  have hmLogIn : Web.Routes.logIn.match? preq = none := by
    simp [Web.Routes.logIn, TypedRoute.post, TypedRoute.match?, show preq.method = .get from hpm]
  have hmLogOut : Web.Routes.logOut.match? preq = none := by
    simp [Web.Routes.logOut, TypedRoute.post, TypedRoute.match?, show preq.method = .get from hpm]
  have hmToken : Web.Routes.token.match? preq = none := by
    simp [Web.Routes.token, TypedRoute.post, TypedRoute.match?, show preq.method = .get from hpm]
  have hmTimeline : Web.Routes.timeline.match? preq = none := by
    simp [Web.Routes.timeline, TypedRoute.withQuery, TypedRoute.get, TypedRoute.match?, RoutePath.exact, Path.seg, hpp']
  have hmTimelineLive : Web.Routes.timelineLive.match? preq = none := by
    simp [Web.Routes.timelineLive, TypedRoute.withQuery, TypedRoute.get, TypedRoute.match?, RoutePath.exact, Path.pre, hpp']
  have hmPost : Web.Routes.post.match? preq = none := by
    simp [Web.Routes.post, TypedRoute.post, TypedRoute.match?, show preq.method = .get from hpm]
  have hmDelete : Web.Routes.delete.match? preq = none := by
    simp [Web.Routes.delete, TypedRoute.post, TypedRoute.match?, show preq.method = .get from hpm]
  have hmFollow : Web.Routes.follow.match? preq = none := by
    simp [Web.Routes.follow, TypedRoute.post, TypedRoute.match?, show preq.method = .get from hpm]
  have hmUnfollow : Web.Routes.unfollow.match? preq = none := by
    simp [Web.Routes.unfollow, TypedRoute.post, TypedRoute.match?, show preq.method = .get from hpm]
  have hnormPreq : (Web.router config s).normalizeReq preq = preq := by cases preq; rfl
  have hcors : (Web.router config s).cors = none := rfl
  have hredir : (Web.router config s).trailingSlash.redirectTarget? preq = none := rfl
  let scheme := Web.browserAuth s
  let pol : RoutePolicy := { Web.browserPolicy s with auth := .any }
  let env : Web.AppEnv := { config, settings := s }
  let ctx := scheme.context {} preq env
  let runFn : Option (AuthenticatedAs Web.BrowserUser) →
      RouteProgram RookeryDb Cmd RookeryError RouteResult := fun _ =>
    match Web.Routes.cursorQuery.parse preq.query with
    | .ok cursor? =>
      (((match Name.ofString? slug.text with
        | none => pure (Web.page (Web.ProfilePage slug []) 404)
        | some name =>
          RouteProgram.withQuery (profileQuery ctx.env.config name.val cursor?) fun
            | .ok (_, ps) => pure (Web.page (Web.ProfilePage slug ps))
            | .error _ => pure Web.unavailable : ReadProgram RookeryDb RookeryError Http.Response).map
          RouteResult.response).mapCmd fun c => nomatch c)
    | .error msg => .done (.response (Http.formatError ctx.request 400 msg))
  have hdecide : (Web.router config s).decide preq =
      RouteProgram.mapResponse (fun resp => Cors.applyOpt none preq resp)
        (Http.guard scheme pol (fun _ => true) (fun r st msg => Http.formatError r st msg) ctx
          (scheme.authenticate preq) runFn) := by
    simp only [Router.decide, Router.route, hcors, hredir, hsubNone, Option.bind_none,
      Router.findEndpoint, hnormPreq]
    simp only [Web.router, Router.mount, Router.empty, List.nil_append,
      Web.browserSubRouter, Web.browserActionEndpoint, SubRouter.mount,
      Endpoint.static, Endpoint.read, Endpoint.write, Endpoint.stripPrefix,
      List.map, List.cons_append, List.findSome?, Option.map, Option.bind,
      hassetsNone, hmHome, hmLoginPg, hmSignUp, hmLogIn, hmLogOut, hmToken,
      hmTimeline, hmTimelineLive, hmPost, hmDelete, hmFollow, hmUnfollow,
      hmatchProfile, Access.authMode, Access.authz, Access.resolve, RouteEnd.toResult]
    congr 2
    funext _
    dsimp only [runFn]
    cases Web.Routes.cursorQuery.parse preq.query <;> rfl
  rw [hdecide]
  have hmax : pol.maxBodyBytes = some s.maxBody_bytes := rfl
  unfold Http.guard
  rw [hmax]
  dsimp only
  by_cases hbig : s.maxBody_bytes < ctx.request.body.size
  · simp [hbig, Loopback.execEff, RouteProgram.mapResponse,
      Db.Program.Of.map, Db.Program.Of.bind, RouteResult.mapResponse, RouteResult.answer]
  · simp only [hbig, ↓reduceIte]
    have hmutFalse : ctx.request.method.isMutating = false := by
      have : ctx.request.method = .get := hpm
      simp [this, Method.isMutating]
    have hcheckDb : scheme.checkDb = none := rfl
    have hguardEq :
        Http.guard.checkAuth scheme pol (fun _ => true) (fun r st msg => Http.formatError r st msg) ctx
          (scheme.authenticate preq) runFn =
        RouteProgram.mapResponse (finalizeResponse scheme pol ctx) (runFn none) := by
      unfold Http.guard.checkAuth
      rw [hcheckDb]
      cases scheme.authenticate preq <;> simp [hmutFalse, Http.guard.finalize, runFn, RouteProgram.Of.mapResponse]
    rw [hguardEq]
    dsimp only [runFn]
    cases Web.Routes.cursorQuery.parse preq.query with
    | error msg =>
      simp [Loopback.execEff, RouteProgram.mapResponse,
        Db.Program.Of.map, Db.Program.Of.bind, RouteResult.mapResponse, RouteResult.answer]
    | ok cursor? =>
      let p : ReadProgram RookeryDb RookeryError Http.Response :=
        match Name.ofString? slug.text with
        | none => pure (Web.page (Web.ProfilePage slug []) 404)
        | some name =>
          RouteProgram.withQuery (profileQuery config name.val cursor?) fun
            | .ok (_, ps) => pure (Web.page (Web.ProfilePage slug ps))
            | .error _ => pure Web.unavailable
      change (lb₁.execEff (RouteProgram.mapResponse (fun resp => Cors.applyOpt none preq resp)
          (RouteProgram.mapResponse (finalizeResponse scheme pol ctx)
            ((p.map RouteResult.response).mapCmd fun c => nomatch c)))).2 =
        (lb₂.execEff (RouteProgram.mapResponse (fun resp => Cors.applyOpt none preq resp)
          (RouteProgram.mapResponse (finalizeResponse scheme pol ctx)
            ((p.map RouteResult.response).mapCmd fun c => nomatch c)))).2
      unfold Loopback.execEff
      rw [read_mapResponse_bind_answer, read_mapResponse_bind_answer]
      refine Loopback.runProgram_read_congr lb₁ lb₂ hnow hrng hcall hrunCall hmint
        (p.map _) (Loopback.NoWatch.map _ ?_) (Loopback.ReadQueriesAgree.map _ ?_)
      · dsimp only [p]
        cases Name.ofString? slug.text with
        | none => trivial
        | some name =>
          intro o; cases o <;> trivial
      · dsimp only [p]
        cases hn : Name.ofString? slug.text with
        | none => trivial
        | some name =>
          refine ⟨?_, ?_⟩
          · dsimp only
            rw [hq₁, hq₂,
              profileQuery_runQuery_congr config name.val cursor? _ (hmember name hn) (hposts name hn)]
          · dsimp only [RouteProgram.withQuery]
            cases lb₁.runQuery { now_ms := lb₁.now_ms, seed := UInt64.ofNat lb₁.rngCounter } lb₁.db
              (profileQuery config name.val cursor?) <;> trivial

end Rookery
