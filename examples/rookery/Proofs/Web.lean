import Rookery.Web
import Lanes.Proofs

/-! # Rookery's router: auth and CSRF guards before the database, `/api` principal-to-command write authorization, and read confidentiality of the profile, timeline and `/api` reads -/

namespace Rookery

open Lanes Lanes.Db Lanes.Http

/-- Rookery's endpoints, sub-router by sub-router: what holds of each mounted endpoint of the
browser's and of the API's holds of each endpoint of `Web.router`. -/
private theorem forall_endpoint (config : Config) (s : Web.Settings)
    {P : MountedEndpoint RookeryDb RookeryError Cmd → Prop}
    (hbrowser : ∀ e ∈ (Web.browserSubRouter config s).endpoints,
      P ((Web.browserSubRouter config s).mountEndpoint e))
    (hapi : ∀ e ∈ (Web.apiSubRouter config s).endpoints,
      P ((Web.apiSubRouter config s).mountEndpoint e)) :
    ∀ ep ∈ (Web.router config s).endpoints, P ep :=
  Router.forall_mem_of fun sub hsub ep hep => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hsub
    rcases hsub with rfl | rfl <;>
      obtain ⟨e, he, rfl⟩ := (SubRouter.mem_mount _ ep).mp hep
    · exact hbrowser e he
    · exact hapi e he

/-- Unauthenticated requests to any protected browser or API route (any route with
`auth = .required`) return `.done` (zero DB/crypto/ext effects). -/
theorem router_requires_auth (config : Config) (s : Web.Settings) (req : Http.Request)
    (hprot : ∀ ep ∈ (Web.router config s).endpoints, ∀ r,
      (r = (Web.router config s).normalizeReq req ∨
        (req.method = .head ∧ r = { (Web.router config s).normalizeReq req with method := .get })) →
      ep.matchesReq r = true → ep.auth = .required)
    (hbrowser : (Web.browserAuth config s).verify (req.arrived_ms / 1000) req = none)
    (hapi : (Web.apiAuthScheme s).verify (req.arrived_ms / 1000) req = none) :
    ((Web.router config s).decide req).isDone = true := by
  refine Router.forall_protected_routes (Web.router config s) req fun ep hmem r hr hmatch =>
    ⟨hprot ep hmem r hr hmatch, ?_⟩
  rw [Router.normalizeReq_strict (Web.router config s) req] at hr
  have hr' : r = req ∨ r = { req with method := .get } := hr.imp_right And.right
  revert hmatch
  refine forall_endpoint config s (P := fun ep => ep.matchesReq r = true → ep.verifyOk r = false)
    (fun e _ _ => ?_) (fun e _ _ => ?_) ep hmem <;>
    rw [SubRouter.verifyOk_mountEndpoint] <;>
    rcases hr' with rfl | rfl <;>
    first
    | exact AuthScheme.verifyOk_of_verify_none _ hbrowser
    | exact AuthScheme.verifyOk_of_verify_none _ hapi

/-- **No route shadowing in Rookery (`Rookery.router_routesDisjoint`)**: no two endpoints across
Rookery's browser and `/api` sub-routers share a name or match the same HTTP method and URL path. -/
theorem router_routesDisjoint (config : Config) (s : Web.Settings) :
    (Web.router config s).routesDisjoint = true := rfl

/-- The routes of `Web.router` that require a logged-in user, by name: logging out, a token, the
timeline, posting, deleting, following, unfollowing, and their `/api` calls. -/
def protectedRoutes : List String :=
  ["logout", "token", "timeline", "post", "delete", "follow", "unfollow",
    "api-timeline", "api-post", "api-delete", "api-follow", "api-unfollow"]

/-- Rookery's router requires a logged-in user on exactly the endpoints `protectedRoutes` names:
a check computed from the router (`Router.auth_required_iff`), so adding or reordering a route
changes no proof. -/
theorem router_protected (config : Config) (s : Web.Settings) :
    ∀ ep ∈ (Web.router config s).endpoints, ep.auth = .required ↔ ep.name ∈ protectedRoutes :=
  Router.auth_required_iff _ _ rfl

/-- **A request not logged in, matched only by Rookery's protected endpoints, is answered before
the database or the password work**: `router_requires_auth` with its premise discharged by
`router_protected`. -/
theorem router_protected_requires_auth (config : Config) (s : Web.Settings) (req : Http.Request)
    (hmatch : ∀ ep ∈ (Web.router config s).endpoints, ∀ r,
      (r = (Web.router config s).normalizeReq req ∨
        (req.method = .head ∧ r = { (Web.router config s).normalizeReq req with method := .get })) →
      ep.matchesReq r = true → ep.name ∈ protectedRoutes)
    (hbrowser : (Web.browserAuth config s).verify (req.arrived_ms / 1000) req = none)
    (hapi : (Web.apiAuthScheme s).verify (req.arrived_ms / 1000) req = none) :
    ((Web.router config s).decide req).isDone = true :=
  router_requires_auth config s req
    (fun ep hmem r hr hm => (router_protected config s ep hmem).mpr (hmatch ep hmem r hr hm))
    hbrowser hapi

/-- Every mutating browser request (any non-`/api` route) failing `(Web.browserAuth config s).checkCsrf`
on the credential its cookie carries (`AuthScheme.extract`), before the session's row is read —
`Request.sameOrigin` on anonymous `/signup` and `/login` (`anonCsrf = none`), and both
`Request.sameOrigin` and per-session `Auth.checkForm` when authenticated — returns `.done`
(zero DB/crypto/ext effects). -/
theorem router_enforces_csrf (config : Config) (s : Web.Settings) (req : Http.Request)
    (hmut : req.method.isMutating = true)
    (hnotApi : Http.Endpoint.stripPrefix ["api"] req.path = none)
    (hfail : (Web.browserAuth config s).checkCsrf req ((Web.browserAuth config s).extract req) = false) :
    ((Web.router config s).decide req).isDone = true := by
  refine Router.forall_mutating_routes (Web.router config s) req hmut
    (forall_endpoint config s (fun e he hm => ?_) fun e _ hm => ?_) <;>
    rw [Router.normalizeReq_strict (Web.router config s) req] at hm ⊢
  · exact .inr (SubRouter.csrf_of_mem_mount _ rfl ((SubRouter.mem_mount _ _).mpr ⟨e, he, rfl⟩)
      hmut hm hfail)
  · have hpre := SubRouter.stripPrefix_of_matchesReq _ hm
    simp [Web.apiSubRouter, hnotApi] at hpre

/-! ## Principal → command write authorization (`Rookery.api_commands_as_caller`) -/

private theorem apiChange_commandsHold (op : Web.Change → Option Action)
    (r : Web.BotIn Unit Unit .required) :
    RouteM.CommandsHold (fun c => c.name = r.me.user.name) (HandlerM.run (Web.apiChange op r)) := by
  unfold Web.apiChange
  cases Web.parseApiChange r.request op with
  | error _ => exact HandlerM.commandsHold_pure _
  | ok pair =>
    rcases pair with ⟨seq, act⟩
    exact HandlerM.commandsHold_bind (HandlerM.commandsHold_cmd rfl) fun r => by
      cases r <;> exact HandlerM.commandsHold_pure _

/-- Each `/api` handler run as the bot `a` issues commands as `a` alone: a read issues none, and
each change names the caller (`apiChange_commandsHold`). -/
private theorem api_handlers_as_caller (config : Config) (s : Web.Settings)
    (a : AuthenticatedAs Web.BotUser) :
    ∀ e ∈ (Web.apiSubRouter config s).endpoints, ∀ (r : Http.Request) fn ctx,
      e.match? r = some fn →
      RouteM.CommandsHold (fun c => c.name = a.user.name)
        (fn (Web.apiSubRouter config s).formatError ctx (some a)) := by
  simp only [Web.apiSubRouter, List.forall_mem_cons, List.not_mem_nil, false_implies,
    implies_true, and_true]
  and_intros <;> intro r fn ctx hm
  all_goals first
    | exact Endpoint.read_commandsHold _ _ _ _ _ _ _ hm _ _ _
    | exact Endpoint.write_commandsHold _ _ _ _ _ _ _ hm _ ctx (some a) fun _ _ _ hres => by
        cases hres; exact apiChange_commandsHold _ { toCtx := ctx, captures := _, params := _, me := a }

/-- **Principal → command write authorization on `/api` (`Rookery.api_commands_as_caller`).**
For any `/api` request `req` authenticated as `a` under `Web.apiAuthScheme s`, every database write
command `.txn c` reachable in `((Web.router config s).decide req)`, past every answer a store may
give a read (`RouteM.Answers`), acts strictly as `a.user.name`. -/
theorem api_commands_as_caller (config : Config) (s : Web.Settings) (req : Http.Request)
    (hapi : (Http.Endpoint.stripPrefix ["api"] req.path).isSome = true)
    {a : AuthenticatedAs Web.BotUser}
    (hauth : (Web.apiAuthScheme s).authenticate req = some a) :
    RouteM.CommandsHold (fun c => c.name = a.user.name) ((Web.router config s).decide req) := by
  refine Router.commands_allowed (Web.router config s) req _ fun ep hmem eff hrun => ?_
  rw [Router.normalizeReq_strict (Web.router config s) req] at hrun
  obtain ⟨r, hrpath, hrauth, hrun⟩ : ∃ r : Http.Request, r.path = req.path ∧
      (Web.apiAuthScheme s).authenticate r = some a ∧
      ep.run (Web.router config s).proxy r = some eff := by
    rcases hrun with h | ⟨_, h⟩
    · exact ⟨req, rfl, hauth, h⟩
    · exact ⟨{ req with method := .get }, rfl, (AuthScheme.authenticate_congr _ rfl).trans hauth, h⟩
  have hunder := PathPat.accepts_prefixWild (pre := ["api"]) (hrpath ▸ hapi)
  revert hrun
  refine forall_endpoint config s (P := fun ep => ep.run _ r = some eff → _)
    (fun e he hrun => ?_) (fun e he hrun => ?_) ep hmem
  · -- No browser route lives under `/api`: a fact of the routes' patterns, computed.
    have hout : ((Web.browserSubRouter config s).mount.endpoints.all
        (·.pathPattern.disjoint (.prefixWild [.lit "api"]))) = true := rfl
    have hm : ((Web.browserSubRouter config s).mountEndpoint e).matchesReq r = true := by
      rw [← MountedEndpoint.run_some_iff _ (Web.router config s).proxy, hrun]; rfl
    rw [MountedEndpoint.matchesReq_eq_false_of_disjoint (List.all_eq_true.mp hout _
      ((SubRouter.mem_mount _ _).mpr ⟨e, he, rfl⟩)) hunder] at hm
    cases hm
  · refine SubRouter.mountEndpoint_commandsHold _ e _ hrun fun _ fn ctx auth' _ hdb _ hm => ?_
    rw [(hdb rfl).trans hrauth]
    exact api_handlers_as_caller config s a e he _ fn ctx hm

/-! ## Per-route read confidentiality

Each route's theorem gives `Loopback.read_confidential` the rows the route's query reads, and, on
the browser's routes that read a credential, the row of the session the request's cookie names,
which the scheme reads before the route (`Web.sessionUserQuery`). The two stores may fail or not answer a read, by one
rule of the moment, the query and its outcome (`Loopback.FaultsBy`). `GET /` asks a live query,
whose token carries the store's commit count, and has no theorem here. -/

/-- The browser's scheme reads the row of the cookie's session alone. -/
private theorem sessionUserQuery_runQuery_congr (config : Config) (c : Web.SessionCred) (m : Moment)
    {db₁ db₂ : RookeryDb} (h : db₁.sessions.get c.user.session = db₂.sessions.get c.user.session) :
    (Web.sessionUserQuery config c).runQuery m db₁ = (Web.sessionUserQuery config c).runQuery m db₂ := by
  unfold Web.sessionUserQuery
  rw [DbM.runQuery_map, DbM.runQuery_map,
    Auth.Rows.Sessions.holder_runQuery_congr _ RookeryDb.sessionsRef _ _ m (by simpa using h)]

/-- The browser's scheme lets in only the member and session the cookie names, and only while
that session's row is open, live at the request's time and the member's. -/
private theorem sessionUserQuery_ok (config : Config) (c : Web.SessionCred) {m : Moment}
    {db : RookeryDb} {u : Web.BrowserUser}
    (h : (Web.sessionUserQuery config c).runQuery m db = .ok (some u)) :
    u = c.user ∧ ∃ r, db.sessions.get c.user.session = some r ∧ r.user = c.user.name.val ∧
      Auth.Rows.Sessions.SessionRow.live config.sessions r (max c.at_s r.used_s) = true := by
  unfold Web.sessionUserQuery Auth.Rows.Sessions.holder at h
  rw [DbM.runQuery_map, DbM.runQuery_bind, TableRef.get_runQuery] at h
  dsimp only at h
  have hp : ∀ x : Option String,
      (pure x : DbM .read RookeryDb RookeryError (Option String)).runQuery m db = .ok x :=
    fun _ => rfl
  cases hr : db.sessions.get c.user.session with
  | none => simp [hr, hp, Except.map] at h
  | some r =>
    by_cases hlive : Auth.Rows.Sessions.SessionRow.live config.sessions r (max c.at_s r.used_s) = true
    · by_cases hu : r.user = c.user.name.val
      · simp [hr, hlive, hu, hp, Except.map] at h
        exact ⟨h.symm, r, rfl, hu, hlive⟩
      · simp [hr, hlive, hu, hp, Except.map] at h
    · simp [hr, hlive, hp, Except.map] at h

private theorem browserAuth_resolve (config : Config) (s : Web.Settings) :
    (Web.browserAuth config s).resolve = .db fun c _ => Web.sessionUserQuery config c := rfl

/-- Two stores that fault by one rule answer the browser's scheme alike on a request when their
databases agree on the row of the session its cookie names. -/
private theorem browser_scheme_alike (config : Config) (s : Web.Settings)
    {lb₁ lb₂ : Loopback RookeryDb RookeryError Cmd} {rule : Loopback.FaultRule RookeryDb RookeryError}
    (faults₁ : lb₁.FaultsBy rule) (faults₂ : lb₂.FaultsBy rule) (req : Http.Request)
    (hsession : ∀ raw : AuthenticatedAs Web.SessionCred, (Web.browserAuth config s).extract req = some raw →
      lb₁.db.sessions.get raw.user.user.session = lb₂.db.sessions.get raw.user.user.session) :
    ∀ q raw, (Web.browserAuth config s).resolve = .db q → (Web.browserAuth config s).extract req = some raw →
      lb₁.runQuery lb₁.moment lb₁.db (q raw.user raw.source) =
        lb₂.runQuery lb₁.moment lb₂.db (q raw.user raw.source) := by
  intro q raw hq hraw
  rw [browserAuth_resolve, AuthResolver.db.injEq] at hq
  subst hq
  exact faults₁.runQuery_eq faults₂ _ _ (sessionUserQuery_runQuery_congr config _ _ (hsession raw hraw))

/-- The time a browser's credential reads its session at is when the request arrived. -/
private theorem browser_extract_at (config : Config) (s : Web.Settings) {req : Http.Request}
    {raw : AuthenticatedAs Web.SessionCred} (h : (Web.browserAuth config s).extract req = some raw) :
    raw.user.at_s = Int64.ofNat (req.arrived_ms / 1000) := by
  unfold AuthScheme.extract at h
  simp only [Web.browserAuth, Option.map_eq_some_iff] at h
  obtain ⟨v, hv, rfl⟩ := h
  obtain ⟨⟨sid, name⟩, _, rfl⟩ := hv
  rfl

/-- **A session logged out lets no one in (`Rookery.browser_session_open`).** Whoever the
browser's scheme lets in on any route, by a store that may fail or not answer a read
(`Loopback.FaultsBy`), is the member and the session the request's cookie names, read at the time
the request arrived, and that session's row is stored, the member's, and live at that time: a session logged out,
closed at the limit, or expired lets no cookie in, on the routes that need a log-in and on those
that only show more to one (`GET /u/<slug>`, `GET /login`). -/
theorem browser_session_open (config : Config) (s : Web.Settings)
    {lb : Loopback RookeryDb RookeryError Cmd} {rule : Loopback.FaultRule RookeryDb RookeryError}
    (faults : lb.FaultsBy rule) (req : Http.Request) {me : AuthenticatedAs Web.BrowserUser}
    (h : (Web.browserAuth config s).admittedBy (fun q => lb.runQuery lb.moment lb.db q) req =
      some me) :
    ∃ raw, (Web.browserAuth config s).extract req = some raw ∧ me.user = raw.user.user ∧
      raw.user.at_s = Int64.ofNat (req.arrived_ms / 1000) ∧
      ∃ r, lb.db.sessions.get me.user.session = some r ∧ r.user = me.user.name.val ∧
        Auth.Rows.Sessions.SessionRow.live config.sessions r (max raw.user.at_s r.used_s) = true := by
  simp only [AuthScheme.admittedBy, browserAuth_resolve] at h
  obtain ⟨raw, hraw, hres⟩ := Option.bind_eq_some_iff.mp h
  refine ⟨raw, hraw, ?_⟩
  unfold AuthenticatedAs.resolved at hres
  split at hres
  · rename_i u hok
    cases hres
    obtain ⟨rfl, hopen⟩ := sessionUserQuery_ok config raw.user (faults.ok hok)
    exact ⟨rfl, browser_extract_at config s hraw, hopen⟩
  · cases hres

/-- Whoever the browser's scheme lets in is the member and the session the request's cookie
names. -/
private theorem browser_admits (config : Config) (s : Web.Settings)
    {lb : Loopback RookeryDb RookeryError Cmd} {rule : Loopback.FaultRule RookeryDb RookeryError}
    (faults : lb.FaultsBy rule) (req : Http.Request) {me : AuthenticatedAs Web.BrowserUser}
    (h : (Web.browserAuth config s).admittedBy (fun q => lb.runQuery lb.moment lb.db q) req =
      some me) :
    ∃ raw, (Web.browserAuth config s).extract req = some raw ∧ me.user = raw.user.user :=
  let ⟨raw, hraw, huser, _, _⟩ := browser_session_open config s faults req h
  ⟨raw, hraw, huser⟩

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
  rw [TableMap.filter_and, TableMap.filter_and, hposts]

/-- A profile reads of `name`'s member row only whether it is there, and `name`'s posts. -/
private theorem profileQuery_runQuery_congr (config : Config) (name : String)
    (cursor? : Option TimelineCursor) (m : Moment) {db₁ db₂ : RookeryDb}
    (haccount : db₁.members.contains name = db₂.members.contains name)
    (hposts : db₁.posts.filter (·.author == name) = db₂.posts.filter (·.author == name)) :
    (profileQuery config name cursor?).runQuery m db₁ =
      (profileQuery config name cursor?).runQuery m db₂ := by
  unfold profileQuery
  rw [DbM.both_runQuery, DbM.both_runQuery, postsOf_runQuery_congr config name cursor? m hposts]
  simp [haccount]

private theorem followsQuery_runQuery_congr (viewer : Option String) (n : String) (m : Moment)
    {db₁ db₂ : RookeryDb} (h : ∀ v, viewer = some v → db₁.follows.get (v, n) = db₂.follows.get (v, n)) :
    (followsQuery viewer n).runQuery m db₁ = (followsQuery viewer n).runQuery m db₂ := by
  cases viewer with
  | none => rfl
  | some v =>
    unfold followsQuery
    exact DbM.bind_runQuery_congr (TableRef.get_congr RookeryDb.followsRef (v, n) m (h v rfl))
      fun _ _ => rfl

/-- **Per-route read confidentiality on `GET /u/<slug>` (`Rookery.profile_confidential`).**
Across any two `Loopback` states serving `Web.router config s` at the same `now_ms`, `rngCounter`,
`nextCall`, `runCall`, and `mint`, whose stores may fail or not answer a read by one rule
(`Loopback.FaultsBy`) — even when `commits`, `nextId`, every account's `members` row but whether it is there (its hash,
token and API counter included), `failures`, `apiKeys`, `windows`, every other account's posts,
every other session, and every follow row but the viewer's of `slug` differ arbitrarily — if
`lb₁.db` and `lb₂.db` agree on whether `slug` has an account (`members.contains`, the one thing of
its row a profile reads), on `slug`'s posts and, for the member and session the request's cookie
names (`AuthScheme.extract`), on that session's row and whether the member follows `slug`,
`Loopback.send` produces the exact same `Http.Response`. -/
theorem profile_confidential (config : Config) (s : Web.Settings)
    (lb₁ lb₂ : Loopback RookeryDb RookeryError Cmd)
    (slug : Slug) (req : Http.Request)
    (hmethod : req.method = Web.Routes.profile.method := by rfl)
    (hpath : req.path = Web.Routes.profile.path.print slug := by rfl)
    (alike : Loopback.Alike (Web.router config s) lb₁ lb₂ := by constructor <;> rfl)
    (rule : Loopback.FaultRule RookeryDb RookeryError := Loopback.neverFaults)
    (faults₁ : lb₁.FaultsBy rule := by intro _ _ _; rfl)
    (faults₂ : lb₂.FaultsBy rule := by intro _ _ _; rfl)
    (haccount : ∀ name : Name, Name.ofString? slug.text = some name →
      lb₁.db.members.contains name.val = lb₂.db.members.contains name.val)
    (hposts : ∀ name : Name, Name.ofString? slug.text = some name →
      lb₁.db.posts.filter (·.author == name.val) = lb₂.db.posts.filter (·.author == name.val))
    (hviewer : ∀ raw : AuthenticatedAs Web.SessionCred,
      (Web.browserAuth config s).extract (Loopback.arriving lb₁.now_ms req) = some raw →
      lb₁.db.sessions.get raw.user.user.session = lb₂.db.sessions.get raw.user.user.session ∧
      ∀ name : Name, Name.ofString? slug.text = some name →
        lb₁.db.follows.get (raw.user.user.name.val, name.val) =
          lb₂.db.follows.get (raw.user.user.name.val, name.val)) :
    (lb₁.send req).2 = (lb₂.send req).2 := by
  have hmem : (Web.browserSubRouter config s).mountEndpoint
      (.read "profile" Web.Routes.profile .optional Web.profileHandle) ∈
      (Web.router config s).endpoints :=
    SubRouter.mountEndpoint_mem_of _ (by simp) (by simp [Web.browserSubRouter])
  refine Loopback.read_confidential alike hmem slug req hmethod hpath
    (fun auth cursor? _ hauth hres => ?_)
    (hscheme := fun q raw _ => browser_scheme_alike config s faults₁ faults₂ _ (fun raw h => (hviewer raw h).1) q raw)
  cases hres
  dsimp only [Web.profileHandle, AuthScheme.context_env, Web.browserSubRouter]
  cases hn : Name.ofString? slug.text with
  | none => exact ⟨trivial, trivial⟩
  | some name =>
    refine ⟨Loopback.NoWatch.handlerBind (Loopback.NoWatch.handlerQuery _) fun r => by
        rcases r with _ | ⟨⟨_ | _, _⟩, _⟩ <;> first | trivial | (simp only [Web.orAnswer, Web.answerAbort]; split <;> trivial),
      Loopback.ReadQueriesAgree.handlerBind (Loopback.ReadQueriesAgree.handlerQuery _ ?_) fun r _ => by
        rcases r with _ | ⟨⟨_ | _, _⟩, _⟩ <;> first | trivial | (simp only [Web.orAnswer, Web.answerAbort]; split <;> trivial)⟩
    refine faults₁.runQuery_eq faults₂ _ _ ?_
    rw [DbM.both_runQuery, DbM.both_runQuery,
      profileQuery_runQuery_congr config name.val cursor? _ (haccount name hn) (hposts name hn),
      followsQuery_runQuery_congr _ _ _ fun v hv => ?_]
    obtain ⟨me, hme, rfl⟩ := Option.map_eq_some_iff.mp hv
    obtain ⟨raw, hraw, huser⟩ := browser_admits config s faults₁ _ (hauth me hme)
    rw [huser]
    exact (hviewer raw hraw).2 name hn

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
    rw [TableMap.filter_and, TableMap.filter_and, hposts]

private theorem watchTimelineQuery_runQuery_congr (config : Config) (at_s : Int64) (n : String)
    (sid : Int64) (cursor? : Option TimelineCursor) (m : Moment) {db₁ db₂ : RookeryDb}
    (hsession : db₁.sessions.get sid = db₂.sessions.get sid) (h : SameTimeline n db₁ db₂) :
    (watchTimelineQuery config at_s n sid cursor?).runQuery m db₁ =
      (watchTimelineQuery config at_s n sid cursor?).runQuery m db₂ := by
  unfold watchTimelineQuery
  refine DbM.bind_runQuery_congr ?_ fun holder _ => ?_
  · exact Auth.Rows.Sessions.holder_runQuery_congr _ RookeryDb.sessionsRef sid _ m hsession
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
`runCall` and `mint`, whose stores may fail or not answer a read by one rule
(`Loopback.FaultsBy`), whatever else differs — `members`, `windows`, `failures`, `apiKeys`, every
other session, every other account's follow rows and the posts of accounts the reader does not
follow — `Loopback.send` produces the exact same `Http.Response` if, for the member and session the
request's cookie names (`AuthScheme.extract`), the databases agree on that session's row and on
the reader's timeline (`SameTimeline`). A request whose cookie names no one is answered alike with
no hypothesis on the databases. -/
theorem timeline_confidential (config : Config) (s : Web.Settings)
    (lb₁ lb₂ : Loopback RookeryDb RookeryError Cmd) (req : Http.Request)
    (hmethod : req.method = Web.Routes.timeline.method := by rfl)
    (hpath : req.path = Web.Routes.timeline.path.print () := by rfl)
    (alike : Loopback.Alike (Web.router config s) lb₁ lb₂ := by constructor <;> rfl)
    (rule : Loopback.FaultRule RookeryDb RookeryError := Loopback.neverFaults)
    (faults₁ : lb₁.FaultsBy rule := by intro _ _ _; rfl)
    (faults₂ : lb₂.FaultsBy rule := by intro _ _ _; rfl)
    (hsee : ∀ raw : AuthenticatedAs Web.SessionCred,
      (Web.browserAuth config s).extract (Loopback.arriving lb₁.now_ms req) = some raw →
      lb₁.db.sessions.get raw.user.user.session = lb₂.db.sessions.get raw.user.user.session ∧
        SameTimeline raw.user.user.name.val lb₁.db lb₂.db) :
    (lb₁.send req).2 = (lb₂.send req).2 := by
  have hmem : (Web.browserSubRouter config s).mountEndpoint
      (.read "timeline" Web.Routes.timeline .required Web.timelineHandle) ∈
      (Web.router config s).endpoints :=
    SubRouter.mountEndpoint_mem_of _ (by simp) (by simp [Web.browserSubRouter])
  refine Loopback.read_confidential alike hmem () req hmethod hpath
    (fun auth cursor? me hauth hres => ?_)
    (hscheme := fun q raw _ => browser_scheme_alike config s faults₁ faults₂ _ (fun raw h => (hsee raw h).1) q raw)
  cases auth with
  | none => cases hres
  | some me' =>
    cases hres
    obtain ⟨raw, hraw, huser⟩ := browser_admits config s faults₁ _ (hauth me rfl)
    obtain ⟨hsession, hsame⟩ := hsee raw hraw
    dsimp only [Web.timelineHandle, AuthScheme.context_env, Web.browserSubRouter]
    refine ⟨Loopback.NoWatch.handlerBind (Loopback.NoWatch.handlerQuery _) fun r => by
        cases r <;> first | trivial | (simp only [Web.orAnswer, Web.answerAbort]; split <;> trivial),
      Loopback.ReadQueriesAgree.handlerBind (Loopback.ReadQueriesAgree.handlerQuery _ ?_)
        fun r _ => by cases r <;> first | trivial | (simp only [Web.orAnswer, Web.answerAbort]; split <;> trivial)⟩
    rw [huser]
    exact faults₁.runQuery_eq faults₂ _ _
      (watchTimelineQuery_runQuery_congr config _ _ _ cursor? _ hsession hsame)

/-- **Read confidentiality on `GET /api/timeline` (`Rookery.api_timeline_confidential`).** As
`timeline_confidential`, for a bot: the two responses are the same if, for whoever the request's
bearer token authenticates as (`Loopback.arriving`), the databases agree on that member's row, which holds
the token's generation, and on the bot's timeline (`SameTimeline`). -/
theorem api_timeline_confidential (config : Config) (s : Web.Settings)
    (lb₁ lb₂ : Loopback RookeryDb RookeryError Cmd) (req : Http.Request)
    (hmethod : req.method = Web.Routes.apiTimeline.method := by rfl)
    (hpath : req.path = ((Web.apiSubRouter config s).under Web.Routes.apiTimeline).path.print () := by rfl)
    (alike : Loopback.Alike (Web.router config s) lb₁ lb₂ := by constructor <;> rfl)
    (rule : Loopback.FaultRule RookeryDb RookeryError := Loopback.neverFaults)
    (faults₁ : lb₁.FaultsBy rule := by intro _ _ _; rfl)
    (faults₂ : lb₂.FaultsBy rule := by intro _ _ _; rfl)
    (hsee : ∀ me : AuthenticatedAs Web.BotUser,
      (Web.apiAuthScheme s).authenticate (Loopback.arriving lb₁.now_ms req) = some me →
      lb₁.db.members.get me.user.name.val = lb₂.db.members.get me.user.name.val ∧
        SameTimeline me.user.name.val lb₁.db lb₂.db) :
    (lb₁.send req).2 = (lb₂.send req).2 := by
  have hmem : (Web.apiSubRouter config s).mountEndpoint
      (.read "api-timeline" Web.Routes.apiTimeline .required Web.apiTimelineHandle) ∈
      (Web.router config s).endpoints :=
    SubRouter.mountEndpoint_mem_of _ (by simp) (by simp [Web.apiSubRouter])
  refine Loopback.read_confidential alike hmem () req hmethod hpath fun auth cursor? me hauth hres => ?_
  cases auth with
  | none => cases hres
  | some me' =>
    cases hres
    obtain ⟨hmember, hsame⟩ := hsee me (hauth me rfl)
    dsimp only [Web.apiTimelineHandle, AuthScheme.context_env, Web.apiSubRouter]
    refine ⟨Loopback.NoWatch.handlerBind (Loopback.NoWatch.handlerQuery _) fun r => by
        cases r <;> first | trivial | (simp only [Web.orAnswer, Web.answerAbort]; split <;> trivial),
      Loopback.ReadQueriesAgree.handlerBind (Loopback.ReadQueriesAgree.handlerQuery _ ?_) fun r _ => by
        cases r <;> first | trivial | (simp only [Web.orAnswer, Web.answerAbort]; split <;> trivial)⟩
    exact faults₁.runQuery_eq faults₂ _ _
      (apiTimelineQuery_runQuery_congr config _ _ cursor? _ hmember hsame)

/-- **Read confidentiality on `GET /api/u/<slug>` (`Rookery.api_profile_confidential`).** As
`profile_confidential`, for the JSON API: if the two databases agree on whether `slug` has an
account and on `slug`'s posts,
`Loopback.send` produces the exact same `Http.Response`, whatever else differs, every `members`
row included. -/
theorem api_profile_confidential (config : Config) (s : Web.Settings)
    (lb₁ lb₂ : Loopback RookeryDb RookeryError Cmd)
    (slug : Slug) (req : Http.Request)
    (hmethod : req.method = Web.Routes.apiProfile.method := by rfl)
    (hpath : req.path = ((Web.apiSubRouter config s).under Web.Routes.apiProfile).path.print slug := by rfl)
    (alike : Loopback.Alike (Web.router config s) lb₁ lb₂ := by constructor <;> rfl)
    (rule : Loopback.FaultRule RookeryDb RookeryError := Loopback.neverFaults)
    (faults₁ : lb₁.FaultsBy rule := by intro _ _ _; rfl)
    (faults₂ : lb₂.FaultsBy rule := by intro _ _ _; rfl)
    (haccount : ∀ name : Name, Name.ofString? slug.text = some name →
      lb₁.db.members.contains name.val = lb₂.db.members.contains name.val)
    (hposts : ∀ name : Name, Name.ofString? slug.text = some name →
      lb₁.db.posts.filter (·.author == name.val) = lb₂.db.posts.filter (·.author == name.val)) :
    (lb₁.send req).2 = (lb₂.send req).2 := by
  have hmem : (Web.apiSubRouter config s).mountEndpoint
      (.read "api-profile" Web.Routes.apiProfile .anon Web.apiProfileHandle) ∈
      (Web.router config s).endpoints :=
    SubRouter.mountEndpoint_mem_of _ (by simp) (by simp [Web.apiSubRouter])
  refine Loopback.read_confidential alike hmem slug req hmethod hpath fun _ cursor? _ _ _ => ?_
  dsimp only [Web.apiProfileHandle, AuthScheme.context_env, Web.apiSubRouter]
  cases hn : Name.ofString? slug.text with
  | none => exact ⟨trivial, trivial⟩
  | some name =>
    refine ⟨Loopback.NoWatch.handlerBind (Loopback.NoWatch.handlerQuery _) fun r => by
        rcases r with _ | ⟨_ | _, _⟩ <;> trivial,
      Loopback.ReadQueriesAgree.handlerBind (Loopback.ReadQueriesAgree.handlerQuery _ ?_) fun r _ => by
        rcases r with _ | ⟨_ | _, _⟩ <;> trivial⟩
    exact faults₁.runQuery_eq faults₂ _ _
      (profileQuery_runQuery_congr config name.val cursor? _ (haccount name hn) (hposts name hn))

/-- **Read confidentiality on `GET /u/<slug>/posts` (`Rookery.profile_posts_confidential`).** The
fragment of `slug`'s posts depends on those posts alone — the route reads no credential, so the
browser's scheme reads no session for it: if the two databases agree on them, `Loopback.send`
produces the exact same `Http.Response`, whatever else differs, their stores faulting by one rule
(`Loopback.FaultsBy`). -/
theorem profile_posts_confidential (config : Config) (s : Web.Settings)
    (lb₁ lb₂ : Loopback RookeryDb RookeryError Cmd)
    (slug : Slug) (req : Http.Request)
    (hmethod : req.method = Web.Routes.profilePosts.method := by rfl)
    (hpath : req.path = Web.Routes.profilePosts.path.print slug := by rfl)
    (alike : Loopback.Alike (Web.router config s) lb₁ lb₂ := by constructor <;> rfl)
    (rule : Loopback.FaultRule RookeryDb RookeryError := Loopback.neverFaults)
    (faults₁ : lb₁.FaultsBy rule := by intro _ _ _; rfl)
    (faults₂ : lb₂.FaultsBy rule := by intro _ _ _; rfl)
    (hposts : ∀ name : Name, Name.ofString? slug.text = some name →
      lb₁.db.posts.filter (·.author == name.val) = lb₂.db.posts.filter (·.author == name.val)) :
    (lb₁.send req).2 = (lb₂.send req).2 := by
  have hmem : (Web.browserSubRouter config s).mountEndpoint
      (.read "profile-posts" Web.Routes.profilePosts .anon Web.profilePostsHandle) ∈
      (Web.router config s).endpoints :=
    SubRouter.mountEndpoint_mem_of _ (by simp) (by simp [Web.browserSubRouter])
  refine Loopback.read_confidential alike hmem slug req hmethod hpath
    (fun _ cursor? _ _ _ => ?_) (hscheme := fun _ _ h => absurd rfl h)
  dsimp only [Web.profilePostsHandle, AuthScheme.context_env, Web.browserSubRouter]
  cases hn : Name.ofString? slug.text with
  | none => exact ⟨trivial, trivial⟩
  | some name =>
    refine ⟨Loopback.NoWatch.handlerBind (Loopback.NoWatch.handlerQuery _) fun r => by
        cases r <;> first | trivial | (simp only [Web.orAnswer, Web.answerAbort]; split <;> trivial),
      Loopback.ReadQueriesAgree.handlerBind (Loopback.ReadQueriesAgree.handlerQuery _ ?_) fun r _ => by
        cases r <;> first | trivial | (simp only [Web.orAnswer, Web.answerAbort]; split <;> trivial)⟩
    exact faults₁.runQuery_eq faults₂ _ _ (postsOf_runQuery_congr config name.val cursor? _ (hposts name hn))

end Rookery
