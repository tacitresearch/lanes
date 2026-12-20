import Rookery.Web
import Lanes.Proofs

/-! # Rookery's router: its guards before the database (a session, a token, CSRF), the API
commanding as its caller alone, and what each read reads.

No theorem here counts the endpoints: each is about what every endpoint of a sub-router, or every
route, declares, or names the one endpoint it is about. A page or a form added to a sub-router
needs no proof changed. -/

namespace Rookery.Web

open Lanes Lanes.Db Lanes.Http

/-- Rookery's endpoints, sub-router by sub-router: what holds of each mounted endpoint of the
browser's and of the API's holds of each endpoint of `Web.router`. -/
private theorem forall_endpoint (s : Web.Settings)
    {P : MountedEndpoint RookeryDb RookeryError Cmd → Prop}
    (hbrowser : ∀ e ∈ (Web.browserSubRouter s).endpoints,
      P ((Web.browserSubRouter s).mountEndpoint e))
    (hapi : ∀ e ∈ (Web.apiSubRouter s).endpoints,
      P ((Web.apiSubRouter s).mountEndpoint e)) :
    ∀ ep ∈ (Web.router s).endpoints, P ep :=
  Router.forall_mem_of fun sub hsub ep hep => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hsub
    repeat' rcases hsub with rfl | hsub
    all_goals
      obtain ⟨e, he, rfl⟩ := (SubRouter.mem_mount _ ep).mp hep
      first | exact hbrowser e he | exact hapi e he

/-- Unauthenticated requests to any protected browser or API route (any route with
`auth = .required`) return `.done` (zero DB/crypto/ext effects). -/
theorem router_requires_auth (s : Web.Settings) (req : Http.Request)
    (hprot : ∀ ep ∈ (Web.router s).endpoints, ∀ r,
      (r = (Web.router s).normalizeReq req ∨
        (req.method = .head ∧ r = { (Web.router s).normalizeReq req with method := .get })) →
      ep.matchesReq r = true → ep.auth = .required)
    (hbrowser : (Web.browserAuth s).verify (req.arrived_ms / 1000) req = none)
    (hapi : (Web.apiAuth s).verify (req.arrived_ms / 1000) req = none) :
    ((Web.router s).decide req).isDone = true := by
  refine Router.forall_protected_routes (Web.router s) req fun ep hmem r hr hmatch =>
    ⟨hprot ep hmem r hr hmatch, ?_⟩
  rw [Router.normalizeReq_strict (Web.router s) req] at hr
  have hr' : r = req ∨ r = { req with method := .get } := hr.imp_right And.right
  revert hmatch
  refine forall_endpoint s (P := fun ep => ep.matchesReq r = true → ep.verifyOk r = false)
    (fun e _ _ => ?_) (fun e _ _ => ?_) ep hmem <;>
    rw [SubRouter.verifyOk_mountEndpoint] <;>
    rcases hr' with rfl | rfl <;>
    first
    | exact AuthScheme.verifyOk_of_verify_none _ hbrowser
    | exact AuthScheme.verifyOk_of_verify_none _ hapi

/-- **No route shadowing in Rookery (`Rookery.Web.router_routesDisjoint`)**: no two endpoints across
Rookery's browser and `/api` sub-routers share a name or match the same HTTP method and URL path. -/
theorem router_routesDisjoint (s : Web.Settings) :
    (Web.router s).routesDisjoint = true := rfl

/-- The browser's scheme reads its credentials only from the session cookie. -/
private theorem browserAuth_cookie (s : Web.Settings) (now_s : Nat) (req : Http.Request)
    (v : Auth.Verified Web.SessionCred) (h : (Web.browserAuth s).verify now_s req = some v) :
    v.source.isCookie = true :=
  Auth.cookieScheme_viaCookie h

/-- **Every state-changing form needs its origin and its session's token
(`Rookery.Web.router_enforces_csrf`).** A request of a mutating method to any of the browser's routes
(none under `/api`) is answered before the database, the password work or any outside call when
it is not of the page's origin (`Request.sameOrigin`), or when its cookie names a session and the
form token it supplies is not that session's (`Auth.checkForm`), or it supplies none. No route is
named: each endpoint a mutating method reaches checks CSRF, a fact of the sub-router computed by
`rfl` (`SubRouter.mutatingChecksCsrf`). -/
theorem router_enforces_csrf (s : Web.Settings) (req : Http.Request)
    (hmut : req.method.isMutating = true)
    (hnotApi : Http.Endpoint.stripPrefix Web.Routes.apiPrefix req.path = none)
    (hbad : req.sameOrigin s.origin = false ∨
      ∃ raw key, (Web.browserAuth s).extract req = some raw ∧ raw.source = .cookie key ∧
        ∀ tok, (Web.browserAuth s).csrf.supplied? req = some tok →
          Auth.checkForm s.keys key tok = false) :
    ((Web.router s).decide req).isDone = true := by
  have hfail : (Web.browserAuth s).checkCsrf req ((Web.browserAuth s).extract req) = false := by
    rcases hbad with hbad | ⟨raw, key, hraw, hsrc, htok⟩
    · exact AuthScheme.checkCsrf_cross_origin _ req rfl rfl hbad
        (AuthScheme.extract_viaCookie _ req (browserAuth_cookie s))
    · rw [hraw]
      exact AuthScheme.checkCsrf_cookie_token _ req rfl rfl hsrc htok
  exact Router.enforces_csrf_of_subrouters req hmut fun sub hsub ep hep hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hsub
    rcases hsub with rfl | rfl
    · exact SubRouter.csrf_of_mem_mount _ rfl hep hmut hm hfail
    · obtain ⟨e, _, rfl⟩ := (SubRouter.mem_mount _ ep).mp hep
      have hpre := SubRouter.stripPrefix_of_matchesReq _ hm
      simp [Web.apiSubRouter, hnotApi] at hpre

/-! ## Principal → command write authorization (`Rookery.Web.api_commands_as_token`) -/

/-- The API's scheme lets in, for a token, only the member the token names, and only while the
token is that member's current one. -/
theorem botUserQuery_ok (c : Web.BotClaim) {m : Moment} {db : RookeryDb} {u : Web.BotUser}
    (h : (Web.botUserQuery c).runQuery m db = .ok (some u)) :
    u = { name := c.name, generation := c.generation } ∧
      ∃ mem, db.members.get c.name = some mem ∧ mem.token = some c.generation := by
  unfold Web.botUserQuery bearerQuery at h
  rw [DbM.runQuery_map, DbM.runQuery_bind, TableRef.get_runQuery] at h
  have hp : ∀ x : Option Member,
      (pure x : DbM .read RookeryDb Empty (Option Member)).runQuery m db = .ok x := fun _ => rfl
  cases hm : db.members.get c.name with
  | none => simp [hm, hp, Except.map, RookeryDb.membersRef_getMap] at h
  | some mem =>
    by_cases hok : mem.token = some c.generation
    · simp [hm, hok, hp, Except.map, RookeryDb.membersRef_getMap] at h
      exact ⟨h.symm, mem, rfl, hok⟩
    · simp [hm, hp, Except.map, RookeryDb.membersRef_getMap, Option.filter, hok] at h

private theorem apiChange_commandsHold {β : Type} [FromJson β]
    (change : β → Seq × Action) (r : Web.BotIn Unit Unit .required)
    {Allowed : ∀ {γ : Type}, Cmd γ → Prop}
    (hown : ∀ at_s seq act, Allowed ⟨r.me.user.name, .api at_s r.me.user.generation seq act⟩) :
    RouteM.CommandsHold Allowed (HandlerM.run (Web.apiChange change r)) := by
  unfold Web.apiChange
  rcases r.request.decodeJson (α := β) with _ | body
  · exact HandlerM.commandsHold_pure _
  · refine HandlerM.commandsHold_bind (HandlerM.commandsHold_cmd (hown _ _ _)) fun o => ?_
    cases Web.Said.outcome Web.Said.api o <;> simp only [Web.Said.json] <;>
      first | exact HandlerM.commandsHold_pure _ | exact HandlerM.commandsHold_fail _

/-- The token generation a command carries: an API change's, which its transaction checks is
still the member's current token; none for a command from a browser. Each command is named, with
no default, so one added later is classified when it is written. -/
def _root_.Rookery.Op.token? {β : Type} : Op β → Option Generation
  | .api _ token _ _ => some token
  | .signUp .. | .logIn .. | .logOut .. | .newToken .. | .web .. => none

/-- The API's query answers, on every state, only the bot its token names: its member and its
generation. It builds the user from the token's claim, so no premise that the store is keyed. -/
private theorem apiAuth_names (c : Web.BotClaim) (_src : Auth.Source) (m : Moment) (db : RookeryDb)
    (u : Web.BotUser)
    (h : ((Web.botUserQuery c).mapError (Empty.elim (C := RookeryError))).runQuery m db = .ok (some u)) :
    u = { name := c.name, generation := c.generation } := by
  rw [DbM.runQuery_mapError] at h
  cases hq : (Web.botUserQuery c).runQuery m db with
  | error e => exact e.elim
  | ok v =>
    rw [hq] at h
    cases h
    exact (botUserQuery_ok c hq).1

/-- **A bot commands as its token alone (`Rookery.Web.api_commands_as_token`).** Every command an
endpoint of `Web.router`'s API sub-router runs, as the router mounts it behind its scheme and past
every answer a store may give a read, names the member the request's token names, never one named
in its body, and carries the token's generation, which the command's transaction checks is still
the member's current token (`apiTxn`). No browser endpoint is under `/api`
(`router_routesDisjoint`), so these are the endpoints a request to `/api` reaches. -/
theorem api_commands_as_token (s : Web.Settings) (cfg : TrustedProxyConfig) (req : Http.Request) :
    ∀ ep ∈ (Web.router s).endpoints, ep.subRouter = (Web.apiSubRouter s).name →
      ∀ eff, ep.run cfg req = some eff →
        RouteM.CommandsHold (fun c => ∃ raw, (Web.apiAuth s).extract req = some raw ∧
          c.name = raw.user.name ∧ ∀ g, c.op.token? = some g → g = raw.user.generation) eff := by
  refine forall_endpoint s (fun e _ hsub => ?_) fun e he _ eff hrun => ?_
  · simp [Web.browserSubRouter, Web.apiSubRouter] at hsub
  refine SubRouter.mountEndpoint_commandsHold _ e _ hrun fun _ fn ctx auth' _ _ hres hm => ?_
  simp only [Web.apiSubRouter, List.mem_cons, List.not_mem_nil, or_false] at he
  repeat' rcases he with rfl | he
  all_goals first
    | exact Endpoint.read_commandsHold _ _ _ _ _ _ _ hm _ _ _
    | refine Endpoint.write_commandsHold _ _ _ _ _ _ _ hm _ ctx auth' fun _ _ cap hcap => ?_
      have hauth : auth' = some cap := by
        cases auth' with
        | none => cases hcap
        | some a => exact (Access.resolve_required _ cap).mp hcap
      obtain ⟨raw, hex, hu⟩ := (hres _ cap rfl hauth).names apiAuth_names
      first
        | exact apiChange_commandsHold _ { toCtx := ctx, captures := _, params := _, me := cap }
            fun _ _ _ => ⟨raw, hex, by simp [hu], by simp [Op.token?, hu]⟩
        -- Any other write commands as the token's member, naming no generation.
        | repeat (first
            | exact HandlerM.commandsHold_pure _
            | exact HandlerM.commandsHold_cmd ⟨raw, hex, by simp [hu], by simp [Op.token?]⟩
            | apply HandlerM.commandsHold_bind
            | intro _)

/-- **A replaced token lets no one in (`Rookery.Web.api_admits_token_member`).** Whoever the API's
scheme lets in on any route, by a store that may fail or not answer a read (`Loopback.FaultsBy`),
is the member and generation the request's token names, and that generation is the member's
current token: a token made before the newest lets no bot in. -/
theorem api_admits_token_member (s : Web.Settings)
    {lb : Loopback RookeryDb RookeryError Cmd} {rule : Loopback.FaultRule RookeryDb RookeryError}
    (faults : lb.FaultsBy rule) (req : Http.Request) {me : AuthenticatedAs Web.BotUser}
    (h : (Web.apiAuth s).admittedBy (fun q => lb.runQuery lb.moment lb.db q) req = some me) :
    ∃ raw, (Web.apiAuth s).extract req = some raw ∧
      me.user = { name := raw.user.name, generation := raw.user.generation } ∧
      ∃ mem, lb.db.members.get raw.user.name = some mem ∧ mem.token = some raw.user.generation := by
  rw [AuthScheme.admittedBy_db rfl] at h
  obtain ⟨raw, hraw, hres⟩ := Option.bind_eq_some_iff.mp h
  refine ⟨raw, hraw, ?_⟩
  obtain ⟨u, hok, rfl⟩ := (AuthenticatedAs.resolved_eq_some _ _ _).mp hres
  · have := faults.ok hok
    rw [DbM.liftM_mapError, DbM.runQuery_mapError] at this
    cases hq : (Web.botUserQuery raw.user).runQuery lb.moment lb.db with
    | error e => exact e.elim
    | ok v =>
      rw [hq] at this
      cases this
      exact botUserQuery_ok raw.user hq

/-! ## Per-route read confidentiality

Each route's theorem gives `Loopback.read_confidential` the rows the route's query reads, and, on
the browser's routes that read a credential, the row of the session the request's cookie names,
which the scheme reads before the route (`Web.sessionUserQuery`). The two stores may fail or not answer a read, by one
rule of the moment, the query and its outcome (`Loopback.FaultsBy`). `GET /` asks a live query,
whose token carries the store's commit count, and is covered by `home_confidential` via
`Loopback.liveRead_confidential`. -/

/-- The browser's scheme reads the row of the cookie's session alone. -/
private theorem sessionUserQuery_runQuery_congr (config : Config) (c : Web.SessionCred) (m : Moment)
    {db₁ db₂ : RookeryDb} (h : db₁.sessions.get c.user.session.val = db₂.sessions.get c.user.session.val) :
    (Web.sessionUserQuery config c).runQuery m db₁ = (Web.sessionUserQuery config c).runQuery m db₂ := by
  simp only [Web.sessionUserQuery, Auth.Rows.Sessions.Bound.holder, Config.sessionTable]
  rw [DbM.runQuery_map, DbM.runQuery_map,
    Auth.Rows.Sessions.holder_runQuery_congr _ RookeryDb.sessionsRef _ _ m (by simpa using h)]

/-- The browser's scheme lets in only the member and session the cookie names, and only while
that session's row is open, live at the request's time and the member's. -/
private theorem sessionUserQuery_ok (config : Config) (c : Web.SessionCred) {m : Moment}
    {db : RookeryDb} {u : Web.BrowserUser}
    (h : (Web.sessionUserQuery config c).runQuery m db = .ok (some u)) :
    u = c.user ∧ ∃ r, db.sessions.get c.user.session.val = some r ∧ r.user = c.user.name.val ∧
      Auth.Rows.Sessions.SessionRow.live config.sessions r (max c.at_s r.used_s) = true := by
  simp only [Web.sessionUserQuery, Auth.Rows.Sessions.Bound.holder, Config.sessionTable] at h
  rw [DbM.runQuery_map, Auth.Rows.Sessions.holder_runQuery] at h
  cases hr : db.sessions.get c.user.session.val with
  | none => simp [hr, Except.map] at h
  | some r =>
    by_cases hlive : Auth.Rows.Sessions.SessionRow.live config.sessions r (max c.at_s r.used_s) = true
    · by_cases hu : r.user = c.user.name.val
      · simp [hr, hlive, hu, Except.map] at h
        exact ⟨h.symm, r, rfl, hu, hlive⟩
      · simp [hr, hlive, hu, Except.map] at h
    · simp [hr, hlive, Except.map] at h

private theorem browserAuth_resolve (s : Web.Settings) :
    (Web.browserAuth s).resolve =
      .db fun c _ => (Web.sessionUserQuery s.config c).mapError nofun := rfl

/-- Two stores that fault by one rule answer the browser's scheme alike on a request when their
databases agree on the row of the session its cookie names. -/
private theorem browser_scheme_alike (s : Web.Settings)
    {lb₁ lb₂ : Loopback RookeryDb RookeryError Cmd} {rule : Loopback.FaultRule RookeryDb RookeryError}
    (faults₁ : lb₁.FaultsBy rule) (faults₂ : lb₂.FaultsBy rule) (req : Http.Request)
    (hsession : ∀ raw : AuthenticatedAs Web.SessionCred, (Web.browserAuth s).extract req = some raw →
      lb₁.db.sessions.get raw.user.user.session.val = lb₂.db.sessions.get raw.user.user.session.val) :
    ∀ q raw, (Web.browserAuth s).resolve = .db q → (Web.browserAuth s).extract req = some raw →
      lb₁.runQuery lb₁.moment lb₁.db (q raw.user raw.source) =
        lb₂.runQuery lb₁.moment lb₂.db (q raw.user raw.source) := by
  intro q raw hq hraw
  rw [browserAuth_resolve, AuthResolver.db.injEq] at hq
  subst hq
  refine faults₁.runQuery_eq faults₂ _ _ ?_
  rw [DbM.runQuery_mapError, DbM.runQuery_mapError,
    sessionUserQuery_runQuery_congr s.config _ _ (hsession raw hraw)]

/-- The time a browser's credential reads its session at is when the request arrived. -/
private theorem browser_extract_at (s : Web.Settings) {req : Http.Request}
    {raw : AuthenticatedAs Web.SessionCred} (h : (Web.browserAuth s).extract req = some raw) :
    raw.user.at_s = Int64.ofNat (req.arrived_ms / 1000) := by
  obtain ⟨v, hv, hu, -⟩ := AuthScheme.extract_eq_some _ _ h
  simp only [Web.browserAuth, Auth.cookieScheme_verify, Option.map_eq_some_iff] at hv
  obtain ⟨c, _, rfl⟩ := hv
  rw [hu]

/-- **A session logged out lets no one in (`Rookery.Web.browser_session_open`).** Whoever the
browser's scheme lets in on any route, by a store that may fail or not answer a read
(`Loopback.FaultsBy`), is the member and the session the request's cookie names, read at the time
the request arrived, and that session's row is stored, the member's, and live at that time: a session logged out,
closed at the limit, or expired lets no cookie in, on the routes that need a log-in and on those
that only show more to one (`GET /u/<name>`, `GET /login`). -/
theorem browser_session_open (s : Web.Settings)
    {lb : Loopback RookeryDb RookeryError Cmd} {rule : Loopback.FaultRule RookeryDb RookeryError}
    (faults : lb.FaultsBy rule) (req : Http.Request) {me : AuthenticatedAs Web.BrowserUser}
    (h : (Web.browserAuth s).admittedBy (fun q => lb.runQuery lb.moment lb.db q) req =
      some me) :
    ∃ raw, (Web.browserAuth s).extract req = some raw ∧ me.user = raw.user.user ∧
      raw.user.at_s = Int64.ofNat (req.arrived_ms / 1000) ∧
      ∃ r, lb.db.sessions.get me.user.session.val = some r ∧ r.user = me.user.name.val ∧
        Auth.Rows.Sessions.SessionRow.live s.config.sessions r (max raw.user.at_s r.used_s) = true := by
  rw [AuthScheme.admittedBy_db (browserAuth_resolve s)] at h
  obtain ⟨raw, hraw, hres⟩ := Option.bind_eq_some_iff.mp h
  refine ⟨raw, hraw, ?_⟩
  obtain ⟨u, hok, rfl⟩ := (AuthenticatedAs.resolved_eq_some _ _ _).mp hres
  · have hq := faults.ok hok
    rw [DbM.runQuery_mapError] at hq
    cases hq' : (Web.sessionUserQuery s.config raw.user).runQuery lb.moment lb.db with
    | error e => exact e.elim
    | ok v =>
      rw [hq'] at hq
      cases hq
      obtain ⟨rfl, hopen⟩ := sessionUserQuery_ok s.config raw.user hq'
      exact ⟨rfl, browser_extract_at s hraw, hopen⟩

/-- Whoever the browser's scheme lets in is the member and the session the request's cookie
names. -/
private theorem browser_admits (s : Web.Settings)
    {lb : Loopback RookeryDb RookeryError Cmd} {rule : Loopback.FaultRule RookeryDb RookeryError}
    (faults : lb.FaultsBy rule) (req : Http.Request) {me : AuthenticatedAs Web.BrowserUser}
    (h : (Web.browserAuth s).admittedBy (fun q => lb.runQuery lb.moment lb.db q) req =
      some me) :
    ∃ raw, (Web.browserAuth s).extract req = some raw ∧ me.user = raw.user.user :=
  let ⟨raw, hraw, huser, _, _⟩ := browser_session_open s faults req h
  ⟨raw, hraw, huser⟩

/-! ## Browser cookie-session principal → command authorization (`Rookery.Web.browser_commands_as_session_member`) -/

/-- The session a command carries: a browser session command's (`logOut`, `newToken`, `web`),
which its transaction checks is still open for the member (`Auth.Rows.Sessions.holder`); none for
entry (`signUp`, `logIn`) or API (`api`) commands. Each command is named, with no default, so one
added later is classified when it is written. -/
def _root_.Rookery.Op.session? {β : Type} : Op β → Option SessionId
  | .logOut _ session | .newToken _ session | .web _ session _ => some session
  | .signUp .. | .logIn .. | .api .. => none

private theorem sessionAuth_names (config : Config) (c : Web.SessionCred) (_src : Auth.Source)
    (m : Moment) (db : RookeryDb) (u : Web.BrowserUser)
    (h : ((Web.sessionUserQuery config c).mapError (E' := RookeryError) nofun).runQuery m db =
      .ok (some u)) :
    u = c.user := by
  rw [DbM.runQuery_mapError] at h
  cases hq : (Web.sessionUserQuery config c).runQuery m db with
  | error e => exact e.elim
  | ok v =>
    rw [hq] at h
    cases h
    exact (sessionUserQuery_ok config c hq).1

private theorem refusedHome_commandsHold (r : Web.BrowserIn Unit Unit .required)
    (refused : Form.Data) (status : Nat) (notice : Option String)
    {Allowed : ∀ {γ : Type}, Cmd γ → Prop} :
    RouteM.CommandsHold Allowed (HandlerM.run (Web.refusedHome r refused status notice)) :=
  HandlerM.commandsHold_bind (HandlerM.commandsHold_total _) fun _ =>
    HandlerM.commandsHold_pure _

private theorem refusedOnHome_commandsHold (r : Web.BrowserIn Unit Unit .required)
    (why : Web.Refusal) {Allowed : ∀ {γ : Type}, Cmd γ → Prop} :
    RouteM.CommandsHold Allowed (HandlerM.run (Web.refusedOnHome r why)) :=
  refusedHome_commandsHold r _ _ _

private theorem refusedAction_commandsHold (r : Web.BrowserIn Unit Unit .required)
    (op : Action) (why : Web.Refusal) {Allowed : ∀ {γ : Type}, Cmd γ → Prop} :
    RouteM.CommandsHold Allowed (HandlerM.run (Web.refusedAction r op why)) := by
  unfold Web.refusedAction
  cases op.next with
  | home => exact refusedOnHome_commandsHold r why
  | profile whom =>
    refine HandlerM.commandsHold_bind (HandlerM.commandsHold_total _) fun res => ?_
    rcases res with ⟨_ | _, _⟩
    · exact refusedOnHome_commandsHold r why
    · exact HandlerM.commandsHold_pure _

private theorem saidBrowse_commandsHold {α : Type} (r : Ctx Web.Settings)
    (refused : Web.Refusal → HandlerM RookeryDb RookeryError Cmd Http.Response)
    (done : α → String → HandlerM RookeryDb RookeryError Cmd Http.Response)
    (said : Web.Said α) {Allowed : ∀ {γ : Type}, Cmd γ → Prop}
    (href : ∀ why, RouteM.CommandsHold Allowed (HandlerM.run (refused why)))
    (hdone : ∀ a text, RouteM.CommandsHold Allowed (HandlerM.run (done a text))) :
    RouteM.CommandsHold Allowed (HandlerM.run (said.browse r refused done)) := by
  cases said with
  | done a _ text => exact hdone a text
  | refused why => exact href why
  | loggedOut => exact HandlerM.commandsHold_pure _
  | retry => exact HandlerM.commandsHold_fail _

private theorem act_commandsHold (form : Form.Parser Action)
    (r : Web.BrowserIn Unit Unit .required) {Allowed : ∀ {γ : Type}, Cmd γ → Prop}
    (hown : ∀ at_s op, Allowed ⟨r.me.user.name, .web at_s r.me.user.session op⟩) :
    RouteM.CommandsHold Allowed (HandlerM.run (Web.act form r)) := by
  unfold Web.act
  cases Form.run form r.request with
  | error data => exact refusedHome_commandsHold r data 422 none
  | ok op =>
    refine HandlerM.commandsHold_bind (HandlerM.commandsHold_cmd (hown _ op)) fun o => ?_
    exact saidBrowse_commandsHold _ _ _ _
      (fun why => refusedAction_commandsHold r op why)
      (fun _ _ => HandlerM.commandsHold_pure _)

private theorem logOut_commandsHold (r : Web.BrowserIn Unit Unit .required)
    {Allowed : ∀ {γ : Type}, Cmd γ → Prop}
    (hown : ∀ at_s, Allowed ⟨r.me.user.name, .logOut at_s r.me.user.session⟩) :
    RouteM.CommandsHold Allowed (HandlerM.run (Web.logOut r)) := by
  unfold Web.logOut
  refine HandlerM.commandsHold_bind (HandlerM.commandsHold_cmd (hown _)) fun o => ?_
  exact saidBrowse_commandsHold _ _ _ _
    (fun why => refusedOnHome_commandsHold r why)
    (fun _ _ => HandlerM.commandsHold_pure _)

private theorem newToken_commandsHold (r : Web.BrowserIn Unit Unit .required)
    {Allowed : ∀ {γ : Type}, Cmd γ → Prop}
    (hown : ∀ at_s, Allowed ⟨r.me.user.name, .newToken at_s r.me.user.session⟩) :
    RouteM.CommandsHold Allowed (HandlerM.run (Web.newToken r)) := by
  unfold Web.newToken
  refine HandlerM.commandsHold_bind (HandlerM.commandsHold_cmd (hown _)) fun o => ?_
  refine saidBrowse_commandsHold _ _ _ _ (fun why => refusedOnHome_commandsHold r why)
    fun gen _ => ?_
  dsimp only
  split
  · split <;> exact HandlerM.commandsHold_pure _
  · exact HandlerM.commandsHold_fail _

/-- **A browser commands as its cookie's session alone (`Rookery.Web.browser_commands_as_session_member`).**
For any request outside `/api`, `/signup`, and `/login` — covering all browser cookie-session form
mutations (`POST /post`, `POST /delete`, `POST /follow`, `POST /unfollow`, `POST /logout`,
`POST /token`) as well as all read and static routes — every command `(Web.router s).decide req`
can reach, past every answer a store may give a read, names the member extracted from the request's
session cookie (`browserAuth.extract`, never one named in the form body) and carries that cookie's
session id (`Op.session?`). -/
theorem browser_commands_as_session_member (s : Web.Settings) (req : Http.Request)
    (hnotApi : Http.Endpoint.stripPrefix Web.Routes.apiPrefix req.path = none)
    (hnotSignUp : req.path ≠ Web.Routes.signUp.path.print ())
    (hnotLogIn : req.path ≠ Web.Routes.logIn.path.print ()) :
    RouteM.CommandsHold (fun c => ∃ raw, (Web.browserAuth s).extract req = some raw ∧
      c.name = raw.user.user.name ∧ c.op.session? = some raw.user.user.session)
      ((Web.router s).decide req) := by
  refine Router.commands_allowed (Web.router s) req _
    (forall_endpoint s (fun e he eff hrun => ?_) (fun e _ eff hrun => ?_))
  · rw [Router.normalizeReq_strict (Web.router s) req] at hrun
    have hstep : ∀ r, (r = req ∨ r = { req with method := .get }) →
        ((Web.browserSubRouter s).mountEndpoint e).run (Web.router s).proxy r = some eff →
        RouteM.CommandsHold (fun c => ∃ raw, (Web.browserAuth s).extract req = some raw ∧
          c.name = raw.user.user.name ∧ c.op.session? = some raw.user.user.session) eff := by
      intro r hr hrun'
      have hmat : ((Web.browserSubRouter s).mountEndpoint e).matchesReq r = true := by
        rw [← ((Web.browserSubRouter s).mountEndpoint e).run_some_iff (Web.router s).proxy r, hrun']; rfl
      have hfit := ((Web.browserSubRouter s).mountEndpoint e).fitsPattern r hmat
      simp only [Web.browserSubRouter, List.mem_cons, List.not_mem_nil, or_false] at he
      repeat' rcases he with rfl | he
      all_goals
        refine SubRouter.mountEndpoint_commandsHold _ _ _ hrun' fun _ fn ctx auth' _ _ hres hm => ?_
        first
          | exact Endpoint.static_commandsHold _ _ _ hm _ _ _
          | exact Endpoint.read_commandsHold _ _ _ _ _ _ _ hm _ _ _
          | (have hpath : r.path = req.path := by rcases hr with rfl | rfl <;> rfl
             have hacc := hfit.2
             rw [hpath] at hacc
             exact absurd ((PathPat.accepts_exact_lit ["signup"] req.path).mp hacc) hnotSignUp)
          | (have hpath : r.path = req.path := by rcases hr with rfl | rfl <;> rfl
             have hacc := hfit.2
             rw [hpath] at hacc
             exact absurd ((PathPat.accepts_exact_lit ["login"] req.path).mp hacc) hnotLogIn)
          | (have hreq : r = req := by
               rcases hr with rfl | rfl
               · rfl
               · cases hfit.1
             subst hreq
             refine Endpoint.write_commandsHold _ _ _ _ _ _ _ hm _ ctx auth' fun _ _ cap hcap => ?_
             have hauth : auth' = some cap := by
               cases auth' with
               | none => cases hcap
               | some a => exact (Access.resolve_required _ cap).mp hcap
             obtain ⟨raw, hex, hu⟩ :=
               (hres _ cap (browserAuth_resolve s) hauth).names
                 (Names := fun c u => u = c.user) (sessionAuth_names s.config)
             first
               | exact act_commandsHold _ { toCtx := ctx, captures := _, params := _, me := cap }
                   fun _ _ => ⟨raw, hex, by simp [hu], by simp [Op.session?, hu]⟩
               | exact logOut_commandsHold { toCtx := ctx, captures := _, params := _, me := cap }
                   fun _ => ⟨raw, hex, by simp [hu], by simp [Op.session?, hu]⟩
               | exact newToken_commandsHold { toCtx := ctx, captures := _, params := _, me := cap }
                   fun _ => ⟨raw, hex, by simp [hu], by simp [Op.session?, hu]⟩
               -- A new write may issue a command directly as the authenticated session.
               | repeat (first
                   | exact HandlerM.commandsHold_pure _
                   | exact HandlerM.commandsHold_cmd ⟨raw, hex, by simp [hu], by simp [Op.session?, hu]⟩
                   | apply HandlerM.commandsHold_bind
                   | intro _))
    rcases hrun with hd | ⟨_, hg⟩
    · exact hstep req (.inl rfl) hd
    · exact hstep { req with method := .get } (.inr rfl) hg
  · rw [Router.normalizeReq_strict (Web.router s) req] at hrun
    have hcontra : ∀ r, (r = req ∨ r = { req with method := .get }) →
        ((Web.apiSubRouter s).mountEndpoint e).run (Web.router s).proxy r = some eff → False := by
      intro r hr hrun'
      have hm : ((Web.apiSubRouter s).mountEndpoint e).matchesReq r = true := by
        rw [← ((Web.apiSubRouter s).mountEndpoint e).run_some_iff (Web.router s).proxy r, hrun']; rfl
      have hpre := SubRouter.stripPrefix_of_matchesReq _ hm
      rcases hr with rfl | rfl <;> simp [Web.apiSubRouter, hnotApi] at hpre
    rcases hrun with hd | ⟨_, hg⟩
    · exact False.elim (hcontra req (.inl rfl) hd)
    · exact False.elim (hcontra { req with method := .get } (.inr rfl) hg)

private theorem postsOf_runQuery_congr (config : Config) (name : Name)
    (cursor? : Option TimelineCursor) (m : Moment) {db₁ db₂ : RookeryDb}
    (hposts : db₁.posts.filter (·.author == name) = db₂.posts.filter (·.author == name)) :
    (postsOf config name cursor?).runQuery m db₁ = (postsOf config name cursor?).runQuery m db₂ := by
  let keyset? := postOrder.cursorOfPage (.ofAfter? cursor?)
  change Except.ok (db₁.posts.scanKeyset (·.author == name) postOrder.toOrderBy.before keyset?
      (fun c v => c.eval v) config.timelineMax) =
    Except.ok (db₂.posts.scanKeyset (·.author == name) postOrder.toOrderBy.before keyset?
      (fun c v => c.eval v) config.timelineMax)
  refine congrArg Except.ok (TableMap.scanKeyset_eq_of_filter_eq _ _ _ _ ?_)
  rw [TableMap.filter_and, TableMap.filter_and, hposts]

/-- A profile reads of `name`'s member row only whether it is there, and `name`'s posts. -/
private theorem profileQuery_runQuery_congr (config : Config) (name : Name)
    (cursor? : Option TimelineCursor) (m : Moment) {db₁ db₂ : RookeryDb}
    (haccount : db₁.members.contains name = db₂.members.contains name)
    (hposts : db₁.posts.filter (·.author == name) = db₂.posts.filter (·.author == name)) :
    (profileQuery config name cursor?).runQuery m db₁ =
      (profileQuery config name cursor?).runQuery m db₂ := by
  unfold profileQuery
  rw [DbM.runQuery_map, DbM.runQuery_map, DbM.both_runQuery, DbM.both_runQuery,
    postsOf_runQuery_congr config name cursor? m hposts]
  simp [haccount]

private theorem followsQuery_runQuery_congr (viewer : Option Name) (n : Name) (m : Moment)
    {db₁ db₂ : RookeryDb} (h : ∀ v, viewer = some v → db₁.follows.get (v, n) = db₂.follows.get (v, n)) :
    (followsQuery viewer n).runQuery m db₁ = (followsQuery viewer n).runQuery m db₂ := by
  cases viewer with
  | none => rfl
  | some v =>
    unfold followsQuery
    exact TableRef.get_congr RookeryDb.followsRef (v, n) m (h v rfl)

/-- **Per-route read confidentiality on `GET /u/<name>` (`Rookery.Web.profile_confidential`).**
Across any two `Loopback` states serving `Web.router s` at the same `now_ms`, `rngCounter`,
`nextCall`, `outside`, and `mint`, whose stores may fail or not answer a read by one rule
(`Loopback.FaultsBy`) — even when `commits`, `nextId`, every account's `members` row but whether it is there (its hash,
token and API counter included), `failures`, `apiKeys`, `windows`, every other account's posts,
every other session, and every follow row but the viewer's of `whom` differ arbitrarily — if
`lb₁.db` and `lb₂.db` agree on whether `whom` has an account (`members.contains`, the one thing of
its row a profile reads), on `whom`'s posts and, for the member and session the request's cookie
names (`AuthScheme.extract`), on that session's row and whether the member follows `whom`,
`Loopback.send` produces the exact same `Http.Response`. -/
theorem profile_confidential (s : Web.Settings)
    (lb₁ lb₂ : Loopback RookeryDb RookeryError Cmd)
    (whom : Name) (req : Http.Request)
    (hmethod : req.method = Web.Routes.profile.method := by rfl)
    (hpath : req.path = Web.Routes.profile.path.print whom := by rfl)
    (alike : Loopback.Alike (Web.router s) lb₁ lb₂ := by constructor <;> rfl)
    (rule : Loopback.FaultRule RookeryDb RookeryError := Loopback.neverFaults)
    (faults₁ : lb₁.FaultsBy rule := by intro _ _ _; rfl)
    (faults₂ : lb₂.FaultsBy rule := by intro _ _ _; rfl)
    (haccount : lb₁.db.members.contains whom = lb₂.db.members.contains whom)
    (hposts : lb₁.db.posts.filter (·.author == whom) = lb₂.db.posts.filter (·.author == whom))
    (hviewer : ∀ raw : AuthenticatedAs Web.SessionCred,
      (Web.browserAuth s).extract (Loopback.arriving lb₁.now_ms req) = some raw →
      lb₁.db.sessions.get raw.user.user.session.val = lb₂.db.sessions.get raw.user.user.session.val ∧
        lb₁.db.follows.get (raw.user.user.name, whom) = lb₂.db.follows.get (raw.user.user.name, whom)) :
    (lb₁.send req).2 = (lb₂.send req).2 := by
  have hmem : (Web.browserSubRouter s).mountEndpoint
      (.read "profile" Web.Routes.profile .optional Web.profile) ∈
      (Web.router s).endpoints :=
    SubRouter.mountEndpoint_mem_of _ (by simp) (by simp [Web.browserSubRouter])
  refine Loopback.read_confidential alike hmem whom req hmethod hpath
    (fun auth cursor? _ hauth hres => ?_)
    (hscheme := fun q raw _ => browser_scheme_alike s faults₁ faults₂ _ (fun raw h => (hviewer raw h).1) q raw)
  cases hres
  dsimp only [Web.profile, AuthScheme.context_env, Web.browserSubRouter]
  refine ⟨Loopback.NoWatch.handlerBind (Loopback.NoWatch.handlerTotal _) fun r => by
      rcases r with ⟨⟨_ | _, _⟩, _⟩ <;> trivial,
    Loopback.ReadQueriesAgree.handlerBind (Loopback.ReadQueriesAgree.handlerTotal _ ?_) fun r _ => by
      rcases r with ⟨⟨_ | _, _⟩, _⟩ <;> trivial⟩
  refine faults₁.runQuery_eq faults₂ _ _ ?_
  rw [DbM.runQuery_mapError, DbM.runQuery_mapError, DbM.both_runQuery, DbM.both_runQuery,
    profileQuery_runQuery_congr s.config whom cursor? _ haccount hposts,
    followsQuery_runQuery_congr _ _ _ fun v hv => ?_]
  obtain ⟨me, hme, rfl⟩ := Option.map_eq_some_iff.mp hv
  obtain ⟨raw, hraw, huser⟩ := browser_admits s faults₁ _ (hauth me hme)
  rw [huser]
  exact (hviewer raw hraw).2

/-! ## Read confidentiality of the timeline, the `/api` reads and a profile's posts -/

/-- What a timeline read by `n` may see, the same in both databases: the follow rows of `n`'s, and
the posts of `n` and of the accounts those rows name. Each is compared as `profile_confidential`
compares a profile's posts, as the list `TableMap.filter` gives in stored order. That asks more
than the answer depends on: the scan orders by time, number and then primary key, so two databases
holding the same such posts in another stored order answer alike, which is not proved here. -/
structure SameTimeline (n : Name) (db₁ db₂ : RookeryDb) : Prop where
  follows : db₁.follows.filter (·.follower == n) = db₂.follows.filter (·.follower == n)
  posts : ∀ authors : List Name,
    (∀ a ∈ authors, a = n ∨ ∃ f ∈ db₁.follows.filter (·.follower == n), f.followee = a) →
    db₁.posts.filter (fun p => authors.contains p.author) =
      db₂.posts.filter (fun p => authors.contains p.author)

private theorem timelineQuery_runQuery_congr (config : Config) (n : Name)
    (cursor? : Option TimelineCursor) (m : Moment) {db₁ db₂ : RookeryDb} (h : SameTimeline n db₁ db₂) :
    (timelineQuery config n cursor?).runQuery m db₁ = (timelineQuery config n cursor?).runQuery m db₂ := by
  unfold timelineQuery
  let authors (db : RookeryDb) : List Name := n :: (db.follows.filter (·.follower == n)).map (·.followee)
  have heval : ∀ (db : RookeryDb) (p : Post),
      ((QueryFilter.ofWhere (t := RookeryDb.postsRef) (posts.col.author.eq n)).or
        (QueryFilter.inSubquery posts.col.author RookeryDb.followsRef follows.col.followee
          (follows.col.follower.eq n))).eval db p = (authors db).contains p.author := by
    intro db p
    apply Bool.eq_iff_iff.mpr
    rw [List.contains_iff_mem]
    change ((p.author == n || db.follows.existsWhere fun iv =>
        (iv.follower == n) && (p.author == iv.followee)) = true) ↔ p.author ∈ authors db
    simp only [Bool.or_eq_true, TableMap.existsWhere_iff, Bool.and_eq_true, authors,
      List.mem_cons, List.mem_map, TableMap.mem_filter]
    constructor
    · rintro (h | ⟨k, fl, hget, hfol, hfe⟩)
      · exact .inl (beq_iff_eq.mp h)
      · exact .inr ⟨fl, ⟨⟨k, hget⟩, hfol⟩, (beq_iff_eq.mp hfe).symm⟩
    · rintro (h | ⟨fl, ⟨⟨k, hget⟩, hfol⟩, hfe⟩)
      · exact .inl (beq_iff_eq.mpr h)
      · exact .inr ⟨k, fl, hget, hfol, beq_iff_eq.mpr hfe.symm⟩
  have hauthors : authors db₁ = authors db₂ := by
    dsimp only [authors]
    rw [h.follows]
  refine TableRef.scanKeysetFilter_congr _ _ _ _ _ m
    (fun p => by rw [heval db₁ p, heval db₂ p, hauthors]) ?_
  have hpred₁ : ((QueryFilter.ofWhere (t := RookeryDb.postsRef) (posts.col.author.eq n)).or
      (QueryFilter.inSubquery posts.col.author RookeryDb.followsRef follows.col.followee
        (follows.col.follower.eq n))).eval db₁ = fun p => (authors db₁).contains p.author :=
    funext (heval db₁)
  have hpred₂ : ((QueryFilter.ofWhere (t := RookeryDb.postsRef) (posts.col.author.eq n)).or
      (QueryFilter.inSubquery posts.col.author RookeryDb.followsRef follows.col.followee
        (follows.col.follower.eq n))).eval db₂ = fun p => (authors db₁).contains p.author :=
    funext fun p => by rw [heval db₂ p, hauthors]
  rw [hpred₁, hpred₂]
  exact h.posts (authors db₁) fun a ha => by
    rcases List.mem_cons.mp ha with rfl | ha
    · exact .inl rfl
    · obtain ⟨f, hfm, rfl⟩ := List.mem_map.mp ha
      exact .inr ⟨f, hfm, rfl⟩

/-- **What a member's timeline reads (`Rookery.Web.timeline_confidential`).** The query the home
page asks, live, of a member's session (`watchTimelineQuery`) answers alike on any two databases
that agree on that session's row and, when that session is open for the member at `at_s`, on the
member's timeline (`SameTimeline`): their follow rows, and the posts of whom they follow and
their own. When the session is not open for the member at `at_s`, the query's result depends only
on that session's row, regardless of any follow or post rows. Whatever else differs — `members`,
`windows`, `failures`, `apiKeys`, every other session, every other account's follow rows and the
posts of accounts the member does not follow — it answers the same. -/
theorem timeline_confidential (config : Config) (at_s : Int64) (n : Name)
    (sid : SessionId) (cursor? : Option TimelineCursor) (m : Moment) {db₁ db₂ : RookeryDb}
    (hsession : db₁.sessions.get sid.val = db₂.sessions.get sid.val)
    (h : (Auth.Rows.Sessions.holder (E := Empty) config.sessions RookeryDb.sessionsRef sid.val at_s).runQuery
      m db₁ = .ok (some n.val) → SameTimeline n db₁ db₂) :
    (watchTimelineQuery config at_s n sid cursor?).runQuery m db₁ =
      (watchTimelineQuery config at_s n sid cursor?).runQuery m db₂ := by
  unfold watchTimelineQuery
  refine DbM.bind_runQuery_congr ?_ fun holder hh => ?_
  · exact Auth.Rows.Sessions.holder_runQuery_congr _ RookeryDb.sessionsRef sid.val _ m hsession
  · split
    · rename_i heq
      have hopen : holder = some n.val := by simpa using heq
      exact DbM.bind_runQuery_congr
        (timelineQuery_runQuery_congr config n cursor? m (h (hopen ▸ hh))) fun _ _ => rfl
    · rfl

/-- **Read confidentiality on `GET /` (`Rookery.Web.home_confidential`).** Across any two
`Loopback` states serving `Web.router s` alike (`Loopback.Alike`) with the same commit count
(`lb₁.commits = lb₂.commits`, so the rendered live token's version matches), whose stores may fail
or not answer a read by one rule (`Loopback.FaultsBy`) — whatever else differs (`members`,
`windows`, `failures`, `apiKeys`, every other session, every other account's follow rows, and the
posts of accounts the member does not follow) — `Loopback.send` produces the exact same
`Http.Response` if, for the member and session the request's cookie names (`AuthScheme.extract`),
the databases agree on that session's row and on their timeline (`SameTimeline`). -/
theorem home_confidential (s : Web.Settings)
    (lb₁ lb₂ : Loopback RookeryDb RookeryError Cmd) (req : Http.Request)
    (hmethod : req.method = Web.Routes.home.method := by rfl)
    (hpath : req.path = Web.Routes.home.path.print () := by rfl)
    (alike : Loopback.Alike (Web.router s) lb₁ lb₂ := by constructor <;> rfl)
    (hcommits : lb₁.commits = lb₂.commits)
    (rule : Loopback.FaultRule RookeryDb RookeryError := Loopback.neverFaults)
    (faults₁ : lb₁.FaultsBy rule := by intro _ _ _; rfl)
    (faults₂ : lb₂.FaultsBy rule := by intro _ _ _; rfl)
    (hsee : ∀ raw : AuthenticatedAs Web.SessionCred,
      (Web.browserAuth s).extract (Loopback.arriving lb₁.now_ms req) = some raw →
      lb₁.db.sessions.get raw.user.user.session.val = lb₂.db.sessions.get raw.user.user.session.val ∧
        SameTimeline raw.user.user.name lb₁.db lb₂.db) :
    (lb₁.send req).2 = (lb₂.send req).2 := by
  have hmem : (Web.browserSubRouter s).mountEndpoint
      (.read "home" Web.Routes.home .optional Web.home) ∈
      (Web.router s).endpoints :=
    SubRouter.mountEndpoint_mem_of _ (by simp) (by simp [Web.browserSubRouter])
  refine Loopback.liveRead_confidential alike hcommits hmem () req hmethod hpath
    (fun auth cursor? _ hauth hres => ?_)
    (hscheme := fun q raw _ => browser_scheme_alike s faults₁ faults₂ _ (fun raw h => (hsee raw h).1) q raw)
  cases hres
  dsimp only [Web.home, AuthScheme.context_env, Web.browserSubRouter]
  cases auth with
  | none => exact Loopback.ReadQueriesAgree.handlerPure _
  | some me =>
    obtain ⟨raw, hraw, huser⟩ := browser_admits s faults₁ _ (hauth me rfl)
    refine Loopback.ReadQueriesAgree.handlerLiveTotal _ _ _ ?_ fun res _ => by
      cases res <;> exact Loopback.ReadQueriesAgree.handlerPure _
    refine faults₁.runQuery_eq faults₂ _ _ ?_
    rw [DbM.runQuery_mapError, DbM.runQuery_mapError, huser,
      timeline_confidential s.config _ raw.user.user.name raw.user.user.session cursor? _
        (hsee raw hraw).1 (fun _ => (hsee raw hraw).2)]

/-- The API's scheme reads the row of the token's member alone. -/
private theorem api_scheme_alike (s : Web.Settings)
    {lb₁ lb₂ : Loopback RookeryDb RookeryError Cmd} {rule : Loopback.FaultRule RookeryDb RookeryError}
    (faults₁ : lb₁.FaultsBy rule) (faults₂ : lb₂.FaultsBy rule) (req : Http.Request)
    (hmember : ∀ raw : AuthenticatedAs Web.BotClaim, (Web.apiAuth s).extract req = some raw →
      lb₁.db.members.get raw.user.name = lb₂.db.members.get raw.user.name) :
    ∀ q raw, (Web.apiAuth s).resolve = .db q → (Web.apiAuth s).extract req = some raw →
      lb₁.runQuery lb₁.moment lb₁.db (q raw.user raw.source) =
        lb₂.runQuery lb₁.moment lb₂.db (q raw.user raw.source) := by
  intro q raw hq hraw
  simp only [Web.apiAuth, Auth.bearerScheme_resolve, AuthResolver.db.injEq] at hq
  subst hq
  refine faults₁.runQuery_eq faults₂ _ _ ?_
  simp only [DbM.liftM_mapError, DbM.runQuery_mapError, Web.botUserQuery, bearerQuery, DbM.runQuery_map,
    DbM.runQuery_bind, TableRef.get_runQuery, RookeryDb.membersRef_getMap, hmember raw hraw]
  rfl

/-- **Read confidentiality on `GET /api/timeline` (`Rookery.Web.api_timeline_confidential`).** Across
any two `Loopback` states serving `Web.router s` alike (`Loopback.Alike`), whose stores may fail or
not answer a read by one rule (`Loopback.FaultsBy`), whatever else differs, `Loopback.send` answers
alike if, for the member the request's token names (`AuthScheme.extract`), the databases agree on
that member's row, which holds their current token, and on their timeline (`SameTimeline`). -/
theorem api_timeline_confidential (s : Web.Settings)
    (lb₁ lb₂ : Loopback RookeryDb RookeryError Cmd) (req : Http.Request)
    (hmethod : req.method = Web.Routes.timeline.method := by rfl)
    (hpath : req.path = ((Web.apiSubRouter s).under Web.Routes.timeline).path.print () := by rfl)
    (alike : Loopback.Alike (Web.router s) lb₁ lb₂ := by constructor <;> rfl)
    (rule : Loopback.FaultRule RookeryDb RookeryError := Loopback.neverFaults)
    (faults₁ : lb₁.FaultsBy rule := by intro _ _ _; rfl)
    (faults₂ : lb₂.FaultsBy rule := by intro _ _ _; rfl)
    (hsee : ∀ raw : AuthenticatedAs Web.BotClaim,
      (Web.apiAuth s).extract (Loopback.arriving lb₁.now_ms req) = some raw →
      lb₁.db.members.get raw.user.name = lb₂.db.members.get raw.user.name ∧
        SameTimeline raw.user.name lb₁.db lb₂.db) :
    (lb₁.send req).2 = (lb₂.send req).2 := by
  have hmem : (Web.apiSubRouter s).mountEndpoint
      (.read "api-timeline" Web.Routes.timeline .required Web.apiTimeline) ∈
      (Web.router s).endpoints :=
    SubRouter.mountEndpoint_mem_of _ (by simp) (by simp [Web.apiSubRouter])
  refine Loopback.read_confidential alike hmem () req hmethod hpath
    (fun auth cursor? me hauth hres => ?_)
    (hscheme := fun q raw _ => api_scheme_alike s faults₁ faults₂ _ (fun raw h => (hsee raw h).1) q raw)
  cases auth with
  | none => cases hres
  | some me' =>
    cases hres
    obtain ⟨raw, hraw, huser, _⟩ := api_admits_token_member s faults₁ _ (hauth me rfl)
    dsimp only [Web.apiTimeline, AuthScheme.context_env, Web.apiSubRouter]
    refine ⟨Loopback.NoWatch.handlerBind (Loopback.NoWatch.handlerTotal _) fun _ => trivial,
      Loopback.ReadQueriesAgree.handlerBind (Loopback.ReadQueriesAgree.handlerTotal _ ?_)
        fun _ _ => trivial⟩
    rw [huser]
    refine faults₁.runQuery_eq faults₂ _ _ ?_
    rw [DbM.runQuery_mapError, DbM.runQuery_mapError,
      timelineQuery_runQuery_congr s.config _ cursor? _ (hsee raw hraw).2]

/-- **Read confidentiality on `GET /api/u/<name>` (`Rookery.Web.api_profile_confidential`).** As
`profile_confidential`, for the JSON API: if the two databases agree on whether `whom` has an
account and on `whom`'s posts, `Loopback.send` answers alike, whatever else differs, every
`members` row included. -/
theorem api_profile_confidential (s : Web.Settings)
    (lb₁ lb₂ : Loopback RookeryDb RookeryError Cmd)
    (whom : Name) (req : Http.Request)
    (hmethod : req.method = Web.Routes.profile.method := by rfl)
    (hpath : req.path = ((Web.apiSubRouter s).under Web.Routes.profile).path.print whom := by rfl)
    (alike : Loopback.Alike (Web.router s) lb₁ lb₂ := by constructor <;> rfl)
    (rule : Loopback.FaultRule RookeryDb RookeryError := Loopback.neverFaults)
    (faults₁ : lb₁.FaultsBy rule := by intro _ _ _; rfl)
    (faults₂ : lb₂.FaultsBy rule := by intro _ _ _; rfl)
    (haccount : lb₁.db.members.contains whom = lb₂.db.members.contains whom)
    (hposts : lb₁.db.posts.filter (·.author == whom) = lb₂.db.posts.filter (·.author == whom)) :
    (lb₁.send req).2 = (lb₂.send req).2 := by
  have hmem : (Web.apiSubRouter s).mountEndpoint
      (.read "api-profile" Web.Routes.profile .anon Web.apiProfile) ∈
      (Web.router s).endpoints :=
    SubRouter.mountEndpoint_mem_of _ (by simp) (by simp [Web.apiSubRouter])
  refine Loopback.read_confidential alike hmem whom req hmethod hpath
    (fun _ cursor? _ _ _ => ?_) (hscheme := fun _ _ h => absurd rfl h)
  dsimp only [Web.apiProfile, AuthScheme.context_env, Web.apiSubRouter]
  refine ⟨Loopback.NoWatch.handlerBind (Loopback.NoWatch.handlerTotal _) fun r => by
      rcases r with ⟨_ | _, _⟩ <;> trivial,
    Loopback.ReadQueriesAgree.handlerBind (Loopback.ReadQueriesAgree.handlerTotal _ ?_) fun r _ => by
      rcases r with ⟨_ | _, _⟩ <;> trivial⟩
  refine faults₁.runQuery_eq faults₂ _ _ ?_
  rw [DbM.runQuery_mapError, DbM.runQuery_mapError,
    profileQuery_runQuery_congr s.config whom cursor? _ haccount hposts]

/-- **A method a path does not allow is answered `405 Method Not Allowed`**: whatever its path, a
request whose path some route serves, but by none of the request's method, is answered `405` at
once, without a query or a transaction. -/
theorem router_405_on_wrong_method (s : Web.Settings) (req : Request)
    (hserved : (router s).allowedMethods req.path ≠ [])
    (hnot : req.method ∉ (router s).allowedMethods req.path) :
    ∃ resp, (router s).decide req = .done (.response resp) ∧ resp.status = 405 := by
  refine ⟨_, Router.methodNotAllowed_405 _ req hnot (by simpa using hserved)
    (hnotRedir := TrailingSlashPolicy.redirectTarget?_strict req)
    (hnotSubPre := Router.subPreflight?_eq_none _ req rfl), ?_⟩
  simp [router]

/-- **A member's home page shows their timeline, live**: run in `Loopback` on any database, the
home page of a request a session let in, when `watchTimelineQuery` answers that session's
timeline `posts`, is `HomePage` of exactly those posts, in a region that watches the request's own
route, with the link to older posts `olderCursor` makes of them. -/
theorem home_shows (db : RookeryDb) (r : BrowserIn Unit (Option TimelineCursor) .optional)
    (me : AuthenticatedAs BrowserUser) (hme : r.me = some me) :
    let lb := Loopback.ofSchema (Http.Router.of [] : Http.Router RookeryDb RookeryError Db.NoCmd)
      (fun c => nomatch c) db
    ∀ posts, (watchTimelineQuery r.env.config r.now_s me.user.name me.user.session r.params).runQuery
        lb.moment db = .ok (.open posts) →
      (lb.runProgram (HandlerM.run (home r))).2.map (·.body) =
        .ok (page (HomePage (viewer r.csrf me) posts (some (lb.mint r.request.target (.ofCount lb.commits) []))
          r.flash ((olderCursor r.env.config posts).map (Routes.home.linkWithParams () <| some ·)))).body := by
  intro lb posts hq
  simp only [home, hme, lb, HandlerM.run_liveTotal, Loopback.runProgram_watch,
    Loopback.answer_watch, Loopback.ofSchema_runQuery, Loopback.ofSchema_db, Db.DbM.runQuery_mapError] at hq ⊢
  simp [hq, Except.mapError, Except.map]

end Rookery.Web
