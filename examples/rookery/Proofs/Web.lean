import Rookery.Web
import Lanes.Proofs

/-! # Router policy enforcement proofs for rookery -/

namespace Rookery

open Lanes Lanes.Db

/-! ## Router policy enforcement -/

/-- Protected routes of `Web.router`: every authenticated browser route and bot API route. -/
inductive ProtectedRoute where
  | logOut | token | timeline | timelineLive | post | delete | follow | unfollow
  | apiTimeline | apiPost | apiDelete | apiFollow | apiUnfollow
  deriving DecidableEq

def ProtectedRoute.route : ProtectedRoute → Http.Route Unit
  | .logOut => Web.Routes.logOut
  | .token => Web.Routes.token
  | .timeline => Web.Routes.timeline
  | .timelineLive => Web.Routes.timelineLive
  | .post => Web.Routes.post
  | .delete => Web.Routes.delete
  | .follow => Web.Routes.follow
  | .unfollow => Web.Routes.unfollow
  | .apiTimeline => Web.Routes.apiTimeline
  | .apiPost => Web.Routes.apiPost
  | .apiDelete => Web.Routes.apiDelete
  | .apiFollow => Web.Routes.apiFollow
  | .apiUnfollow => Web.Routes.apiUnfollow

/-- Mutating browser routes of `Web.router` that enforce CSRF checks. -/
inductive BrowserWriteRoute where
  | logOut | token | post | delete | follow | unfollow
  deriving DecidableEq

def BrowserWriteRoute.route : BrowserWriteRoute → Http.Route Unit
  | .logOut => Web.Routes.logOut
  | .token => Web.Routes.token
  | .post => Web.Routes.post
  | .delete => Web.Routes.delete
  | .follow => Web.Routes.follow
  | .unfollow => Web.Routes.unfollow

private theorem match_seg_iff {m : Http.Method} {seg : String} {h : Http.Segment.Clean seg}
    {req : Http.Request} :
    (Http.Route.mk m (Http.Path.seg seg h)).match? req = some () ↔
      req.method = m ∧ req.path = [seg] := by
  cases req with | mk method path query headers body arrived _ _ =>
  simp only [Http.Route.match?, Http.Path.seg]
  cases hmeq : (method == m) <;> simp_all [beq_iff_eq]
  cases path with
  | nil => simp
  | cons a rest =>
    cases rest with
    | nil => by_cases hs : a = seg <;> simp [hs]
    | cons b more => simp

private theorem match_pre_seg_iff {m : Http.Method} {p seg : String}
    {hp : Http.Segment.Clean p} {hs : Http.Segment.Clean seg} {req : Http.Request} :
    (Http.Route.mk m (Http.Path.pre p (Http.Path.seg seg hs) hp)).match? req = some () ↔
      req.method = m ∧ req.path = [p, seg] := by
  cases req with | mk method path query headers body arrived _ _ =>
  simp only [Http.Route.match?, Http.Path.pre, Http.Path.seg]
  cases hmeq : (method == m) <;> simp_all [beq_iff_eq]
  cases path with
  | nil => simp
  | cons a rest =>
    cases ha : (a == p) <;> simp_all [beq_iff_eq]
    cases rest with
    | nil => simp
    | cons b more =>
      cases more with
      | nil => by_cases hb : b = seg <;> simp [hb]
      | cons c tail => simp

/-- **Unauthenticated requests to any protected route of `Web.router` never touch the database.** -/
theorem router_requires_auth (s : Web.Settings) (r : ProtectedRoute) (req : Http.Request)
    (hmatch : r.route.match? req = some ())
    (hverify : (Web.authScheme s).verify (req.arrived_ms / 1000) req = none)
    (hbody : req.body.size ≤ s.maxBody_bytes) :
    (Web.router s).decide req = .respond ((Web.authScheme s).onUnauthenticated req) := by
  cases req with | mk method path query headers body arrived _ _ =>
  cases r
  all_goals
    simp only [ProtectedRoute.route, Web.Routes.logOut, Web.Routes.token, Web.Routes.timeline,
      Web.Routes.timelineLive, Web.Routes.post, Web.Routes.delete, Web.Routes.follow,
      Web.Routes.unfollow, Web.Routes.apiTimeline, Web.Routes.apiPost, Web.Routes.apiDelete,
      Web.Routes.apiFollow, Web.Routes.apiUnfollow, Http.Route.get, Http.Route.post] at hmatch
    first
    | (obtain ⟨hm, hp⟩ := match_seg_iff.mp hmatch)
    | (obtain ⟨hm, hp⟩ := match_pre_seg_iff.mp hmatch)
    dsimp only at hm hp
    subst hm; subst hp
    refine Http.Router.decide_requires_auth (Web.router s) _ (by rfl) (by rfl) hverify ?_
    intro limit hlim
    cases hlim
    exact hbody

/-- **Mutating browser requests to any browser write route of `Web.router` failing CSRF checks
never touch the database.** -/
theorem router_enforces_csrf (s : Web.Settings) (r : BrowserWriteRoute) (req : Http.Request)
    (hmatch : r.route.match? req = some ())
    (hauth : ((Web.authScheme s).context req).auth.isSome = true)
    (hfail : (Web.authScheme s).checkCsrf ((Web.authScheme s).context req) = false)
    (hbody : req.body.size ≤ s.maxBody_bytes) :
    (Web.router s).decide req = .respond ((Web.authScheme s).onForbidden req) := by
  cases req with | mk method path query headers body arrived _ _ =>
  cases r
  all_goals
    simp only [BrowserWriteRoute.route, Web.Routes.logOut, Web.Routes.token, Web.Routes.post,
      Web.Routes.delete, Web.Routes.follow, Web.Routes.unfollow, Http.Route.post] at hmatch
    obtain ⟨hm, hp⟩ := match_seg_iff.mp hmatch
    dsimp only at hm hp
    subst hm; subst hp
    refine Http.Router.decide_enforces_csrf (Web.router s) _ (by rfl) (by rfl) (by rfl) hfail ?_ (fun _ => hauth)
    intro limit hlim
    cases hlim
    exact hbody

/-! ## Account attribution and credential boundaries -/

/-- The store `Ask` produced by a router `Action`, if it touches the store. -/
def actionAsk? {A : Type} : Http.Action Ask A → Option Ask
  | .respond _ => none
  | .query q _ => some q
  | .liveQuery q _ _ => some q
  | .txn q _ => some q

/-- The account name carried by a verified `Web.Identity`. -/
def Web.Identity.name : Web.Identity → Name
  | .browser n _ | .bot n _ => n

/-- A store `Request` acts under the verified `Web.Identity`: matching account name and
session id (for browser sessions) or token generation (for bot API tokens). -/
def Request.attributedTo : Request → Web.Identity → Prop
  | .logOut n sid, .browser name sid' => n = name ∧ sid = sid'
  | .newToken n sid, .browser name sid' => n = name ∧ sid = sid'
  | .web n sid _, .browser name sid' => n = name ∧ sid = sid'
  | .watch n sid, .browser name sid' => n = name ∧ sid = sid'
  | .api n gen _ _, .bot name gen' => n = name ∧ gen = gen'
  | _, _ => False

theorem Request.attributedTo_name {r : Request} {id : Web.Identity}
    (h : r.attributedTo id) : r.name = id.name := by
  cases r <;> cases id <;> simp only [attributedTo, Request.name, Web.Identity.name] at h ⊢ <;>
    exact h.1

private theorem actionAsk?_mapResponse {A : Type} (f : Http.Response → Http.Response)
    (a : Http.Action Ask A) : actionAsk? (a.mapResponse f) = actionAsk? a := by
  cases a <;> rfl

private theorem checkPolicy_ok_auth {U : Type} (scheme : Http.AuthScheme U)
    (policy : Http.RoutePolicy) (ctx : Http.Ctx U) {auth : Option (Http.AuthenticatedAs U)}
    (h : Http.checkPolicy scheme policy ctx = .ok auth) :
    auth = ctx.auth := by
  unfold Http.checkPolicy at h
  split at h
  · split at h
    · cases h
    · exact checkAuth_ok h
  · exact checkAuth_ok h
where
  checkAuth_ok {auth} (h : Http.checkPolicy.checkAuth scheme policy ctx = .ok auth) :
      auth = ctx.auth := by
    unfold Http.checkPolicy.checkAuth at h
    split at h
    · cases h
    · split at h
      · cases h
      · cases h; rfl

private theorem guard_actionAsk? {U A : Type} (scheme : Http.AuthScheme U)
    (policy : Http.RoutePolicy) (ctx : Http.Ctx U)
    (run : Option (Http.AuthenticatedAs U) → Http.Action Ask A) {ask : Ask}
    (h : actionAsk? (Http.guard scheme policy ctx run) = some ask) :
    actionAsk? (run ctx.auth) = some ask := by
  unfold Http.guard at h
  cases hc : Http.checkPolicy scheme policy ctx with
  | error resp => simp [hc, actionAsk?] at h
  | ok auth =>
    have hauth := checkPolicy_ok_auth scheme policy ctx hc
    subst hauth
    simp only [hc, actionAsk?_mapResponse] at h
    exact h

private theorem context_auth_eq {U : Type} (scheme : Http.AuthScheme U) (req : Http.Request)
    {me : Http.AuthenticatedAs U} (h : (scheme.context req).auth = some me) :
    ∃ sk vc, scheme.verify (req.arrived_ms / 1000) req = some (me.user, sk, vc) := by
  simp only [Http.AuthScheme.context, Http.AuthScheme.authenticate, Option.map_eq_some_iff] at h
  obtain ⟨⟨user, sk, vc⟩, hv, hme⟩ := h
  cases hme
  exact ⟨sk, vc, hv⟩

private theorem findEndpoint_mem {U Q A : Type} (router : Http.Router U Q A) (req : Http.Request)
    {ep : Http.Endpoint U Q A}
    {run : Http.Ctx U → Option (Http.AuthenticatedAs U) → Http.Action Q A}
    (h : router.findEndpoint req = some (ep, run)) :
    ep ∈ router.endpoints ∧ ∃ req', ep.match? req' = some run := by
  have ofFind : ∀ (r : Http.Request),
      (router.endpoints.findSome? fun e => (e.match? r).map (e, ·)) = some (ep, run) →
      ep ∈ router.endpoints ∧ ∃ req', ep.match? req' = some run := by
    intro r hf
    rw [List.findSome?_eq_some_iff] at hf
    obtain ⟨_, ep', _, hsplit, hmap, _⟩ := hf
    simp only [Option.map_eq_some_iff] at hmap
    obtain ⟨run', hmatch, heq⟩ := hmap
    cases heq
    exact ⟨hsplit ▸ List.mem_append_right _ List.mem_cons_self, r, hmatch⟩
  unfold Http.Router.findEndpoint at h
  cases hf : router.endpoints.findSome? fun e => (e.match? req).map (e, ·) with
  | some hit =>
    simp only [hf, Option.some.injEq] at h
    subst h
    exact ofFind req hf
  | none =>
    simp only [hf] at h
    split at h
    · exact ofFind { req with method := .get } h
    · cases h

private theorem apiChange_attributed (name : Name) (gen : Int64) (r : Http.Request)
    (op : Web.Change → Option Action) {out : Request}
    (h : Web.apiChange name gen r op = .ok out) :
    out.attributedTo (.bot name gen) := by
  unfold Web.apiChange at h
  split at h
  · split at h
    · cases h; exact ⟨rfl, rfl⟩
    · cases h
  · cases h

private theorem browserTxn_attributed (s : Web.Settings) {α : Type} (route : Http.Route α)
    (build : α → Http.Request → Name → Int64 → Except Http.Response Request)
    (policy : Http.RoutePolicy)
    (hbuild : ∀ a r name sid out, build a r name sid = .ok out → out.attributedTo (.browser name sid))
    {req req' : Http.Request}
    {run : Http.Ctx Web.Identity → Option (Http.AuthenticatedAs Web.Identity) → Http.Action Ask Response}
    (hm : (Web.browserTxn s route build policy).match? req' = some run)
    {ask : Ask}
    (hask : actionAsk? (run ((Web.authScheme s).context req) ((Web.authScheme s).context req).auth) = some ask) :
    ∃ id sk vc,
      (Web.authScheme s).verify (req.arrived_ms / 1000) req = some (id, sk, vc) ∧
      ask.request.attributedTo id ∧
      ask.at_s = Int64.ofNat (req.arrived_ms / 1000) := by
  simp only [Web.browserTxn, Http.Endpoint.txnAuthRaw, Option.map_eq_some_iff] at hm
  obtain ⟨a, _, rfl⟩ := hm
  cases ha : ((Web.authScheme s).context req).auth with
  | none => simp [ha, actionAsk?] at hask
  | some me =>
    obtain ⟨sk, vc, hv⟩ := context_auth_eq (Web.authScheme s) req ha
    simp only [ha] at hask
    cases huser : me.user with
    | bot _ _ => simp [huser, actionAsk?] at hask
    | browser name sid =>
      simp only [huser] at hask hv
      cases hb : build a ((Web.authScheme s).context req).request name sid with
      | error e => simp [hb, bind, Except.bind, actionAsk?] at hask
      | ok out =>
        simp only [hb, bind, Except.bind, Web.askAt, actionAsk?, Option.some.injEq] at hask
        subst hask
        exact ⟨.browser name sid, sk, vc, hv, hbuild a _ name sid out hb, rfl⟩

private theorem botTxn_attributed (s : Web.Settings) {α : Type} (route : Http.Route α)
    (op : Web.Change → Option Action)
    {req req' : Http.Request}
    {run : Http.Ctx Web.Identity → Option (Http.AuthenticatedAs Web.Identity) → Http.Action Ask Response}
    (hm : (Web.botTxn s route op).match? req' = some run)
    {ask : Ask}
    (hask : actionAsk? (run ((Web.authScheme s).context req) ((Web.authScheme s).context req).auth) = some ask) :
    ∃ id sk vc,
      (Web.authScheme s).verify (req.arrived_ms / 1000) req = some (id, sk, vc) ∧
      ask.request.attributedTo id ∧
      ask.at_s = Int64.ofNat (req.arrived_ms / 1000) := by
  simp only [Web.botTxn, Http.Endpoint.txnAuthRaw, Option.map_eq_some_iff] at hm
  obtain ⟨a, _, rfl⟩ := hm
  cases ha : ((Web.authScheme s).context req).auth with
  | none => simp [ha, actionAsk?] at hask
  | some me =>
    obtain ⟨sk, vc, hv⟩ := context_auth_eq (Web.authScheme s) req ha
    simp only [ha] at hask
    cases huser : me.user with
    | browser _ _ => simp [huser, actionAsk?] at hask
    | bot name gen =>
      simp only [huser] at hask hv
      cases hb : Web.apiChange name gen ((Web.authScheme s).context req).request op with
      | error e => simp [hb, bind, Except.bind, actionAsk?] at hask
      | ok out =>
        simp only [hb, bind, Except.bind, Web.askAt, actionAsk?, Option.some.injEq] at hask
        subst hask
        exact ⟨.bot name gen, sk, vc, hv, apiChange_attributed name gen _ op hb, rfl⟩

private theorem map_attributed (x : Except Http.Response Action)
    (name : Name) (sid : Int64) {out : Request}
    (h : Except.map (Request.web name sid) x = .ok out) :
    out.attributedTo (.browser name sid) := by
  cases x with
  | error _ => cases h
  | ok a => cases h; exact ⟨rfl, rfl⟩

private theorem decide_router_unfold (s : Web.Settings) (req : Http.Request)
    {ask : Ask} (hask : actionAsk? ((Web.router s).decide req) = some ask) :
    ∃ ep run,
      (Web.router s).findEndpoint req = some (ep, run) ∧
      ep.bypassContext = false ∧
      actionAsk? (run ((Web.authScheme s).context req) ((Web.authScheme s).context req).auth) = some ask := by
  have hcors : (Web.router s).cors = none := rfl
  have hauth_eq : (Web.router s).auth = Web.authScheme s := rfl
  unfold Http.Router.decide at hask
  rw [hcors, hauth_eq] at hask
  simp only [Option.bind_none] at hask
  cases hf : (Web.router s).findEndpoint req with
  | none => simp [hf, actionAsk?] at hask
  | some pair =>
    obtain ⟨ep, run⟩ := pair
    simp only [hf] at hask
    by_cases hby : ep.bypassContext = true
    · obtain ⟨hmem, _, hm⟩ := findEndpoint_mem (Web.router s) req hf
      simp only [Web.router, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp only [Http.Endpoint.static, Option.map_eq_some_iff] at hm
        obtain ⟨resp, _, rfl⟩ := hm
        simp [Http.Endpoint.static, actionAsk?] at hask
      all_goals simp [Web.browserTxn, Web.botTxn, Http.Endpoint.liveQuery, Http.Endpoint.pure,
        Http.Endpoint.txnAuthRaw, Http.Endpoint.liveQueryAuth, Http.Endpoint.queryRaw,
        Http.Endpoint.queryAuth] at hby
    · have hby' : ep.bypassContext = false := Bool.eq_false_iff.mpr hby
      simp only [hby', Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hask
      exact ⟨ep, run, rfl, hby', guard_actionAsk? (Web.authScheme s) ep.policy _ (run _) hask⟩

private theorem router_decide_classified (s : Web.Settings) (req : Http.Request)
    {ask : Ask} (hask : actionAsk? ((Web.router s).decide req) = some ask) :
    ((∃ name, ask.request = .profile name) ∧
      ((Web.router s).decide req).isReadOnly = true ∧
      ∃ ep run, (Web.router s).findEndpoint req = some (ep, run) ∧ ep.policy.auth = .any) ∨
    (∃ id sk vc,
      (Web.authScheme s).verify (req.arrived_ms / 1000) req = some (id, sk, vc) ∧
      ask.request.attributedTo id ∧
      ask.at_s = Int64.ofNat (req.arrived_ms / 1000)) := by
  obtain ⟨ep, run, hfind, hby, hrun⟩ := decide_router_unfold s req hask
  obtain ⟨hmem, _, hm⟩ := findEndpoint_mem (Web.router s) req hfind
  have hro : (run ((Web.authScheme s).context req) ((Web.authScheme s).context req).auth).isReadOnly = true →
      ((Web.router s).decide req).isReadOnly = true := by
    intro h
    have hcors : (Web.router s).cors = none := rfl
    have hauth_eq : (Web.router s).auth = Web.authScheme s := rfl
    unfold Http.Router.decide
    rw [hcors, hauth_eq, hfind]
    simp only [Option.bind_none, hby, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Http.guard]
    cases hc : Http.checkPolicy (Web.authScheme s) ep.policy ((Web.authScheme s).context req) with
    | error _ => rfl
    | ok auth =>
      have hauth := checkPolicy_ok_auth (Web.authScheme s) ep.policy _ hc
      subst hauth
      cases hr : run ((Web.authScheme s).context req) ((Web.authScheme s).context req).auth <;>
        simp_all [Http.Action.mapResponse, Http.Action.isReadOnly]
  simp only [Web.router, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [Http.Endpoint.static] at hby
  · right
    simp only [Http.Endpoint.liveQuery, Option.map_eq_some_iff] at hm
    obtain ⟨⟨⟩, _, rfl⟩ := hm
    cases ha : ((Web.authScheme s).context req).auth with
    | none => simp [ha, actionAsk?] at hrun
    | some me =>
      obtain ⟨sk, vc, hv⟩ := context_auth_eq (Web.authScheme s) req ha
      simp only [ha] at hrun
      cases huser : me.user with
      | bot _ _ => simp [huser, actionAsk?] at hrun
      | browser name sid =>
        simp only [huser, Web.askAt, actionAsk?, Option.some.injEq] at hrun hv
        subst hrun
        exact ⟨.browser name sid, sk, vc, hv, ⟨rfl, rfl⟩, rfl⟩
  · simp only [Http.Endpoint.pure, Option.map_eq_some_iff] at hm
    obtain ⟨⟨⟩, _, rfl⟩ := hm
    simp [actionAsk?] at hrun
  · exact Or.inr (browserTxn_attributed s _ _ _ (fun _ _ _ _ _ h => by
      simp only [Except.ok.injEq] at h; subst h; exact ⟨rfl, rfl⟩) hm hrun)
  · exact Or.inr (browserTxn_attributed s _ _ _ (fun _ _ _ _ _ h => by
      simp only [Except.ok.injEq] at h; subst h; exact ⟨rfl, rfl⟩) hm hrun)
  · exact Or.inr (browserTxn_attributed s _ _ _ (fun _ _ _ _ _ h => by
      simp only [Except.ok.injEq] at h; subst h; exact ⟨rfl, rfl⟩) hm hrun)
  · right
    simp only [Http.Endpoint.liveQueryAuth, Option.map_eq_some_iff] at hm
    obtain ⟨⟨⟩, _, rfl⟩ := hm
    cases ha : ((Web.authScheme s).context req).auth with
    | none => simp [ha, actionAsk?] at hrun
    | some me =>
      obtain ⟨sk, vc, hv⟩ := context_auth_eq (Web.authScheme s) req ha
      simp only [ha] at hrun
      cases huser : me.user with
      | bot _ _ => simp [huser, actionAsk?] at hrun
      | browser name sid =>
        simp only [huser, Web.askAt, actionAsk?, Option.some.injEq] at hrun hv
        subst hrun
        exact ⟨.browser name sid, sk, vc, hv, ⟨rfl, rfl⟩, rfl⟩
  · exact Or.inr (browserTxn_attributed s _ _ _ (fun _ r name sid _ h => map_attributed (Web.bodyOp r) name sid h) hm hrun)
  · exact Or.inr (browserTxn_attributed s _ _ _ (fun _ r name sid _ h => map_attributed (Web.deleteOp r) name sid h) hm hrun)
  · exact Or.inr (browserTxn_attributed s _ _ _ (fun _ r name sid _ h => map_attributed (Web.nameOp Action.follow r) name sid h) hm hrun)
  · exact Or.inr (browserTxn_attributed s _ _ _ (fun _ r name sid _ h => map_attributed (Web.nameOp Action.unfollow r) name sid h) hm hrun)
  · left
    simp only [Http.Endpoint.queryRaw, Option.map_eq_some_iff] at hm
    obtain ⟨whom, _, rfl⟩ := hm
    cases hn : Name.ofString? whom.text with
    | none => simp [hn, actionAsk?] at hrun
    | some name =>
      simp only [hn, Web.askAt, actionAsk?, Option.some.injEq] at hrun
      subst hrun
      exact ⟨⟨name, rfl⟩, hro (by simp [hn, Http.Action.isReadOnly]), _, _, hfind, rfl⟩
  · left
    simp only [Http.Endpoint.queryRaw, Option.map_eq_some_iff] at hm
    obtain ⟨whom, _, rfl⟩ := hm
    cases hn : Name.ofString? whom.text with
    | none => simp [hn, actionAsk?] at hrun
    | some name =>
      simp only [hn, Web.askAt, actionAsk?, Option.some.injEq] at hrun
      subst hrun
      exact ⟨⟨name, rfl⟩, hro (by simp [hn, Http.Action.isReadOnly]), _, _, hfind, rfl⟩
  · right
    simp only [Http.Endpoint.queryAuth, Option.map_eq_some_iff] at hm
    obtain ⟨⟨⟩, _, rfl⟩ := hm
    cases ha : ((Web.authScheme s).context req).auth with
    | none => simp [ha, actionAsk?] at hrun
    | some me =>
      obtain ⟨sk, vc, hv⟩ := context_auth_eq (Web.authScheme s) req ha
      simp only [ha] at hrun
      cases huser : me.user with
      | browser _ _ => simp [huser, actionAsk?] at hrun
      | bot name gen =>
        simp only [huser, Web.askAt, actionAsk?, Option.some.injEq] at hrun hv
        subst hrun
        exact ⟨.bot name gen, sk, vc, hv, ⟨rfl, rfl⟩, rfl⟩
  · exact Or.inr (botTxn_attributed s _ _ hm hrun)
  · exact Or.inr (botTxn_attributed s _ _ hm hrun)
  · exact Or.inr (botTxn_attributed s _ _ hm hrun)
  · exact Or.inr (botTxn_attributed s _ _ hm hrun)
  · left
    simp only [Http.Endpoint.queryRaw, Option.map_eq_some_iff] at hm
    obtain ⟨whom, _, rfl⟩ := hm
    cases hn : Name.ofString? whom.text with
    | none => simp [hn, actionAsk?] at hrun
    | some name =>
      simp only [hn, Web.askAt, actionAsk?, Option.some.injEq] at hrun
      subst hrun
      exact ⟨⟨name, rfl⟩, hro (by simp [hn, Http.Action.isReadOnly]), _, _, hfind, rfl⟩

private theorem findEndpoint_auth_ne_any {U Q A : Type} (router : Http.Router U Q A) (req : Http.Request)
    {ep : Http.Endpoint U Q A} {run} (hfind : router.findEndpoint req = some (ep, run))
    (hreq : ep.policy.auth = .required)
    {ep' run'} (hfind' : router.findEndpoint req = some (ep', run')) (hany : ep'.policy.auth = .any) : False := by
  rw [hfind] at hfind'
  cases hfind'
  rw [hreq] at hany
  cases hany

/-- **Every protected route of `Web.router` that produces a store action (`.query`, `.liveQuery`,
or `.txn`) acts only under the verified account name and session/token generation returned by
`(Web.authScheme s).verify`.** -/
theorem router_acts_as_verified (s : Web.Settings) (r : ProtectedRoute) (req : Http.Request)
    (hmatch : r.route.match? req = some ())
    {ask : Ask} (hask : actionAsk? ((Web.router s).decide req) = some ask) :
    ∃ id sk vc,
      (Web.authScheme s).verify (req.arrived_ms / 1000) req = some (id, sk, vc) ∧
      ask.request.attributedTo id ∧
      ask.at_s = Int64.ofNat (req.arrived_ms / 1000) := by
  cases req with | mk method path query headers body arrived _ _ =>
  cases r
  all_goals
    simp only [ProtectedRoute.route, Web.Routes.logOut, Web.Routes.token, Web.Routes.timeline,
      Web.Routes.timelineLive, Web.Routes.post, Web.Routes.delete, Web.Routes.follow,
      Web.Routes.unfollow, Web.Routes.apiTimeline, Web.Routes.apiPost, Web.Routes.apiDelete,
      Web.Routes.apiFollow, Web.Routes.apiUnfollow, Http.Route.get, Http.Route.post] at hmatch
    first
    | (obtain ⟨hm, hp⟩ := match_seg_iff.mp hmatch)
    | (obtain ⟨hm, hp⟩ := match_pre_seg_iff.mp hmatch)
    dsimp only at hm hp
    subst hm; subst hp
    rcases router_decide_classified s _ hask with ⟨_, _, ep, run, hfind, hany⟩ | h
    · exact False.elim (findEndpoint_auth_ne_any (Web.router s) _ (by rfl) (by rfl) hfind hany)
    · exact h

/-- **Every store transaction (`.txn`) produced by `Web.router` for any HTTP request acts only
under the verified account and session/token generation returned by `(Web.authScheme s).verify`.** -/
theorem router_txn_acts_as_verified (s : Web.Settings) (req : Http.Request)
    {ask : Ask} {render : Db.Result Response → Http.Response}
    (htxn : (Web.router s).decide req = .txn ask render) :
    ∃ id sk vc,
      (Web.authScheme s).verify (req.arrived_ms / 1000) req = some (id, sk, vc) ∧
      ask.request.attributedTo id ∧
      ask.at_s = Int64.ofNat (req.arrived_ms / 1000) := by
  have hask : actionAsk? ((Web.router s).decide req) = some ask := by simp [htxn, actionAsk?]
  rcases router_decide_classified s req hask with ⟨_, hro, _⟩ | h
  · simp [htxn, Http.Action.isReadOnly] at hro
  · exact h

/-- **No endpoint of `Web.router` ever produces a `.signUp` or `.logIn` store request: raw
passwords are never accepted or forwarded by the router.** -/
theorem router_no_credentials (s : Web.Settings) (req : Http.Request)
    {ask : Ask} (hask : actionAsk? ((Web.router s).decide req) = some ask) :
    (∀ name hash bot, ask.request ≠ .signUp name hash bot) ∧
    (∀ name checked, ask.request ≠ .logIn name checked) := by
  rcases router_decide_classified s req hask with ⟨⟨_, hp⟩, _, _⟩ | ⟨id, _, _, _, hattr, _⟩
  · constructor <;> intro _ _ <;> simp [hp]
  · constructor
    · intro n h b heq; rw [heq] at hattr; cases id <;> exact hattr
    · intro n c heq; rw [heq] at hattr; cases id <;> exact hattr

/-- **`Web.hashSignUp` never forwards a raw password: every accepted sign-up request carries
the Argon2id PHC encoding under the supplied 16-byte salt.** -/
theorem hashSignUp_hashes_password (s : Web.Settings) (salt : ByteArray) (h : salt.size = 16)
    (req : Http.Request) (csrf : Option String) {out : Request}
    (hok : Web.hashSignUp s salt h req csrf = .ok out) :
    ∃ name password phc,
      s.password.hash salt h password = some phc ∧
      out = .signUp name phc.encode (req.field? "bot" == some "yes") ∧
      s.minPassword ≤ password.length := by
  unfold Web.hashSignUp Web.parseCredentials at hok
  split at hok
  · rename_i name password _ _
    split at hok
    · cases hok
    · rename_i hge
      simp only [bind, Except.bind] at hok
      cases hh : s.password.hash salt h password with
      | none => simp [hh] at hok
      | some phc =>
        simp only [hh, pure, Except.pure, Except.ok.injEq] at hok
        exact ⟨name, password, phc, hh, hok.symm, Nat.le_of_not_lt hge⟩
  · cases hok

/-- **`Web.checkLogInCredentials` emits a `.logIn` request only when the stored-hash read
committed, carrying a `Checked` verdict bound to that exact `stored` hash (and any rehash is
Argon2id-encoded under `salt`).** -/
theorem checkLogIn_against_stored (s : Web.Settings) (salt : ByteArray) (h : salt.size = 16)
    (name : Name) (password : String) (read : Db.Result (Option String)) {out : Request}
    (hok : Web.checkLogInCredentials s salt h name password read = .ok out) :
    ∃ stored checked,
      read = .committed stored ∧
      out = .logIn name checked ∧
      checked.stored = stored ∧
      ∀ hash newHash, checked = .right hash (some newHash) →
        ∃ phc, s.password.hash salt h password = some phc ∧ newHash = phc.encode := by
  cases read with
  | failed _ | unknown => simp [Web.checkLogInCredentials] at hok
  | committed stored =>
    simp only [Web.checkLogInCredentials, Except.ok.injEq] at hok
    refine ⟨stored, Web.check s salt h name.val password stored, rfl, hok.symm, ?_, ?_⟩
    · unfold Web.check
      cases stored with
      | none => rfl
      | some hash =>
        simp only [bind, Option.bind]
        cases hread : Auth.Stored.read? hash with
        | none => rfl
        | some st =>
          dsimp only
          cases s.password.verify password st <;> simp [Checked.stored]
    · intro hash newHash hright
      unfold Web.check at hright
      cases stored with
      | none => cases hright
      | some storedHash =>
        simp only [bind, Option.bind] at hright
        cases hread : Auth.Stored.read? storedHash with
        | none => simp [hread] at hright
        | some st =>
          simp only [hread] at hright
          cases hv : s.password.verify password st with
          | wrong => simp [hv] at hright
          | ok => simp [hv] at hright
          | rehash =>
            simp only [hv, Checked.right.injEq, Option.map_eq_some_iff] at hright
            obtain ⟨_, phc, hh, henc⟩ := hright
            exact ⟨phc, hh, henc.symm⟩

end Rookery

