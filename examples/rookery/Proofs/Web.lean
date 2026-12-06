import Rookery.Web
import Lanes.Proofs

/-!
# `EffectRouterSound` security proofs for rookery

Proves across both mounted sub-routers (`browserSubRouter` and `apiSubRouter`) via
`EffectRouter.forall_routes` and `EffectRouter.forall_routes_auth_pure`:
- `router_requires_auth`: unauthenticated requests to any protected browser or API route return `.pure`.
- `router_enforces_csrf`: mutating browser requests failing CSRF (including `/signup` and `/login`) return `.pure`.
- `hashSignUp_hashes_password` & `checkLogIn_against_stored`: pure Argon2id credential boundaries.
-/

namespace Rookery

open Lanes Lanes.Db Lanes.Http Lanes.Http.Effect

/-- Every authenticated route across both mounted sub-routers (`browserSubRouter` and `apiSubRouter`). -/
inductive ProtectedRoute where
  | logOut | token | timeline | timelineLive | post | delete | follow | unfollow
  | apiTimeline | apiPost | apiDelete | apiFollow | apiUnfollow
  deriving DecidableEq

def ProtectedRoute.method : ProtectedRoute → Method
  | .timeline | .timelineLive | .apiTimeline => .get
  | _ => .post

def ProtectedRoute.path : ProtectedRoute → List String
  | .logOut => ["logout"] | .token => ["token"] | .timeline => ["timeline"]
  | .timelineLive => ["timeline", "live"] | .post => ["post"] | .delete => ["delete"]
  | .follow => ["follow"] | .unfollow => ["unfollow"]
  | .apiTimeline => ["api", "timeline"] | .apiPost => ["api", "post"]
  | .apiDelete => ["api", "delete"] | .apiFollow => ["api", "follow"]
  | .apiUnfollow => ["api", "unfollow"]

def ProtectedRoute.isApi : ProtectedRoute → Bool
  | .apiTimeline | .apiPost | .apiDelete | .apiFollow | .apiUnfollow => true
  | _ => false

/-- Every mutating browser route enforcing CSRF (including `/signup` and `/login`). -/
inductive BrowserWriteRoute where
  | signUp | logIn | logOut | token | post | delete | follow | unfollow
  deriving DecidableEq

def BrowserWriteRoute.path : BrowserWriteRoute → List String
  | .signUp => ["signup"] | .logIn => ["login"] | .logOut => ["logout"] | .token => ["token"]
  | .post => ["post"] | .delete => ["delete"] | .follow => ["follow"] | .unfollow => ["unfollow"]

/-! ## Handler-opaque route matching helpers -/

private theorem match?_eff_false {Q : Type → Type u} {Cmd : Type → Type v} {Ext : Type → Type}
    {E U α β : Type} (pre : List String) (name : String) (route : TypedRoute α β) (policy : RoutePolicy)
    (handle : α → β → Effect.Ctx U → RouteEff Q Cmd Ext E Response) (req : Http.Request)
    (h : match Http.Endpoint.stripPrefix pre req.path with
      | none => true
      | some rest => ((req.method == route.method) && (route.path.parseExact rest).isSome) = false) :
    (((Http.Endpoint.stripPrefix pre req.path).map fun rest => { req with path := rest }).bind
      (Effect.Endpoint.eff name route policy handle).match?).isSome = false := by
  cases hs : Http.Endpoint.stripPrefix pre req.path with
  | none => rfl
  | some rest =>
    rw [hs] at h; simp only [Option.map_some, Option.bind_some, Effect.Endpoint.eff, TypedRoute.match?]
    cases hmeq : (req.method == route.method)
    · simp [beq_eq_false_iff_ne.mp hmeq]
    · simp only [hmeq, Bool.true_and] at h; simp only [beq_iff_eq.mp hmeq, ↓reduceIte]
      cases hp : route.path.parseExact rest with | none => rfl | some _ => simp [hp] at h

private theorem match?_effAuth_false {Q : Type → Type u} {Cmd : Type → Type v} {Ext : Type → Type}
    {E U α β : Type} (pre : List String) (name : String) (route : TypedRoute α β) (policy : RoutePolicy)
    (handle : α → β → Effect.Ctx U → AuthenticatedAs U → RouteEff Q Cmd Ext E Response) (req : Http.Request)
    (h : match Http.Endpoint.stripPrefix pre req.path with
      | none => true
      | some rest => ((req.method == route.method) && (route.path.parseExact rest).isSome) = false) :
    (((Http.Endpoint.stripPrefix pre req.path).map fun rest => { req with path := rest }).bind
      (Effect.Endpoint.effAuth name route policy handle).match?).isSome = false := by
  cases hs : Http.Endpoint.stripPrefix pre req.path with
  | none => rfl
  | some rest =>
    rw [hs] at h; simp only [Option.map_some, Option.bind_some, Effect.Endpoint.effAuth, TypedRoute.match?]
    cases hmeq : (req.method == route.method)
    · simp [beq_eq_false_iff_ne.mp hmeq]
    · simp only [hmeq, Bool.true_and] at h; simp only [beq_iff_eq.mp hmeq, ↓reduceIte]
      cases hp : route.path.parseExact rest with | none => rfl | some _ => simp [hp] at h

private theorem match?_static_false {Q : Type → Type u} {Cmd : Type → Type v} {Ext : Type → Type}
    {E U : Type} (name : String) (req : Http.Request) (h : Static.serve Web.assets req = none) :
    (((Http.Endpoint.stripPrefix [] req.path).map fun rest => { req with path := rest }).bind
      (Effect.Endpoint.static (Q := Q) (Cmd := Cmd) (Ext := Ext) (E := E) (U := U) name Web.assets).match?).isSome = false := by
  have hs : Http.Endpoint.stripPrefix [] req.path = some req.path := rfl
  simp only [hs, Option.map_some, Option.bind_some, Effect.Endpoint.static, h, Option.map_none, Option.isSome_none]

private theorem match?_browserAction_false {config s name route parse} (req : Http.Request)
    (h : ((req.method == route.method) && (route.path.parseExact req.path).isSome) = false) :
    (((Http.Endpoint.stripPrefix [] req.path).map fun rest => { req with path := rest }).bind
      (Web.browserActionEndpoint config s name route parse).match?).isSome = false :=
  match?_effAuth_false [] name route (Web.browserWrite s) _ req h

private theorem match?_apiMutation_false {config s name route op} (req : Http.Request)
    (h : match Http.Endpoint.stripPrefix ["api"] req.path with
      | none => true
      | some rest => ((req.method == route.method) && (route.path.parseExact rest).isSome) = false) :
    (((Http.Endpoint.stripPrefix ["api"] req.path).map fun rest => { req with path := rest }).bind
      (Web.apiMutationEndpoint config s name route op).match?).isSome = false :=
  match?_effAuth_false ["api"] name route (Web.apiAuth s) _ req h

/-! ## Router security theorems -/

/-- Unauthenticated requests to any protected browser or API route return `.pure` (zero DB/ext effects). -/
theorem router_requires_auth (config : Config) (s : Web.Settings) (r : ProtectedRoute)
    (req : Http.Request) (hm : req.method = r.method) (hp : req.path = r.path)
    (hverify : if r.isApi then (Web.apiAuthScheme s).verify (req.arrived_ms / 1000) req = none
               else (Web.browserAuth s).verify (req.arrived_ms / 1000) req = none)
    (hbody : req.body.size ≤ s.maxBody_bytes) :
    ((Web.router config s).decide req).isPure = true := by
  refine EffectRouter.forall_routes_auth_pure (Web.router config s) req ?_
  intro ep hmem r' hr' hmatch
  have hr_eq : r' = req := by
    rcases hr' with rfl | ⟨hhead, _⟩
    · simp [Web.router, EffectRouter.normalizeReq, EffectRouter.mount, EffectRouter.empty, TrailingSlashPolicy.normalize]
    · cases r <;> simp [hm, ProtectedRoute.method] at hhead
  cases hr_eq
  have hst : Static.serve Web.assets req = none := by
    cases r <;> simp [Static.serve, Web.assets, Static.Asset.ofText, Static.Asset.ofBytes, hp, ProtectedRoute.path]
  have hbrowserAuthOk : r.isApi = false → ((Web.browserAuth s).authenticate req).isSome = false := by
    intro hapi; simp only [hapi, Bool.false_eq_true, ↓reduceIte] at hverify; simp [Effect.AuthScheme.authenticate, hverify]
  have hapiAuthOk : r.isApi = true → ((Web.apiAuthScheme s).authenticate req).isSome = false := by
    intro hapi; simp only [hapi, ↓reduceIte] at hverify; simp [Effect.AuthScheme.authenticate, hverify]
  simp only [Web.router, EffectRouter.mount, EffectRouter.empty, List.nil_append, List.mem_append,
    Web.browserSubRouter, Web.apiSubRouter, SubRouter.mount, List.mem_map] at hmem
  rcases hmem with ⟨ep', hep', rfl⟩ | ⟨ep', hep', rfl⟩
  · dsimp only at hmatch ⊢; simp only [List.mem_cons, List.not_mem_nil, or_false] at hep'
    rcases hep' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exfalso; rw [match?_static_false "assets" req hst] at hmatch; cases hmatch
    all_goals first
      | (cases hapi : r.isApi
         · exact ⟨rfl, hbrowserAuthOk hapi, fun _ hl => by cases hl; exact hbody⟩
         · exfalso; first
             | rw [match?_effAuth_false [] _ _ _ _ req (by cases r <;> simp [hm, hp, ProtectedRoute.method, ProtectedRoute.path, ProtectedRoute.isApi, Http.Endpoint.stripPrefix] at hapi ⊢ <;> decide)] at hmatch
             | rw [match?_browserAction_false req (by cases r <;> simp [hm, hp, ProtectedRoute.method, ProtectedRoute.path, ProtectedRoute.isApi] at hapi ⊢ <;> decide)] at hmatch
           cases hmatch)
      | (exfalso; rw [match?_eff_false [] _ _ _ _ req (by cases r <;> simp [hm, hp, ProtectedRoute.method, ProtectedRoute.path, Http.Endpoint.stripPrefix] <;> decide)] at hmatch; cases hmatch)
  · dsimp only at hmatch ⊢; simp only [List.mem_cons, List.not_mem_nil, or_false] at hep'
    rcases hep' with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first
      | (cases hapi : r.isApi
         · exfalso; first
             | rw [match?_effAuth_false ["api"] _ _ _ _ req (by cases r <;> simp [hp, ProtectedRoute.path, ProtectedRoute.isApi, Http.Endpoint.stripPrefix] at hapi ⊢ <;> decide)] at hmatch
             | rw [match?_apiMutation_false req (by cases r <;> simp [hp, ProtectedRoute.path, ProtectedRoute.isApi, Http.Endpoint.stripPrefix] at hapi ⊢ <;> decide)] at hmatch
           cases hmatch
         · exact ⟨rfl, hapiAuthOk hapi, fun _ hl => by cases hl; exact hbody⟩)
      | (exfalso; rw [match?_eff_false ["api"] _ _ _ _ req (by cases r <;> simp [hm, hp, ProtectedRoute.method, ProtectedRoute.path, Http.Endpoint.stripPrefix] <;> decide)] at hmatch; cases hmatch)

/-- Mutating browser requests failing CSRF (including `/signup` and `/login`) return `.pure`. -/
theorem router_enforces_csrf (config : Config) (s : Web.Settings) (r : BrowserWriteRoute)
    (req : Http.Request) (hm : req.method = .post) (hp : req.path = r.path)
    (hfail : (Web.browserAuth s).checkCsrf req ((Web.browserAuth s).authenticate req) = false)
    (hauth : r ≠ .signUp → r ≠ .logIn → ((Web.browserAuth s).authenticate req).isSome = true)
    (hbody : req.body.size ≤ s.maxBody_bytes) :
    ((Web.router config s).decide req).isPure = true := by
  refine EffectRouter.forall_routes (Web.router config s) req (fun e => e.isPure = true)
    (fun _ => rfl) (fun f e h => by rw [RouteEff.mapResponse_isPure]; exact h) ?_
  intro ep hmem eff hrun
  have hdirect : ep.run (Web.router config s).proxy req = some eff := by
    rcases hrun with hd | ⟨hh, _⟩
    · simpa [Web.router, EffectRouter.normalizeReq, EffectRouter.mount, EffectRouter.empty, TrailingSlashPolicy.normalize] using hd
    · simp [hm] at hh
  have hmatch : ep.matchesReq req = true := by rw [← ep.run_some_iff (Web.router config s).proxy, hdirect]; rfl
  have hcsrf_done : ep.policy.csrf = true → ep.csrfOk req = false →
      (∀ limit, ep.policy.maxBodyBytes = some limit → req.body.size ≤ limit) →
      (ep.policy.auth = .required → ep.verifyOk req = true) → eff.isPure = true := by
    intro hc hf hb ha
    have hreq := ep.run_enforces_csrf (Web.router config s).proxy req hmatch hc (by simp [hm, Method.isMutating]) hf hb ha
    rw [hdirect] at hreq; cases hreq; rfl
  simp only [Web.router, EffectRouter.mount, EffectRouter.empty, List.nil_append, List.mem_append,
    Web.browserSubRouter, Web.apiSubRouter, SubRouter.mount, List.mem_map] at hmem
  rcases hmem with ⟨ep', hep', rfl⟩ | ⟨ep', hep', rfl⟩
  · dsimp only at hmatch hcsrf_done; simp only [List.mem_cons, List.not_mem_nil, or_false] at hep'
    rcases hep' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exfalso; rw [match?_static_false "assets" req (by simp [Static.serve, hm])] at hmatch; cases hmatch
    all_goals first
      | exact hcsrf_done rfl hfail (fun _ hl => by cases hl; exact hbody) (by intro h; contradiction)
      | (refine hcsrf_done rfl hfail (fun _ hl => by cases hl; exact hbody) (fun _ => hauth ?_ ?_)
         all_goals (
           intro heq; subst heq
           first
             | rw [match?_effAuth_false [] _ _ _ _ req (by simp [hm, hp, BrowserWriteRoute.path, Http.Endpoint.stripPrefix]; decide)] at hmatch
             | rw [match?_browserAction_false req (by simp [hm, hp, BrowserWriteRoute.path]; decide)] at hmatch
           cases hmatch))
      | (exfalso; first
           | rw [match?_eff_false [] _ _ _ _ req (by simp [hm, Http.Endpoint.stripPrefix, Web.Routes.home, Web.Routes.login, Web.Routes.profile, Web.Routes.profilePosts, TypedRoute.get])] at hmatch
           | rw [match?_effAuth_false [] _ _ _ _ req (by simp [hm, Http.Endpoint.stripPrefix, Web.Routes.timeline, Web.Routes.timelineLive, TypedRoute.get])] at hmatch
         cases hmatch)
  · exfalso; dsimp only at hmatch
    have hno : Http.Endpoint.stripPrefix ["api"] req.path = none := by cases r <;> simp [hp, BrowserWriteRoute.path, Http.Endpoint.stripPrefix]
    simp only [hno, Option.map_none, Option.bind_none, Option.isSome_none] at hmatch; cases hmatch

/-! ## Pure Argon2id credential-boundary theorems -/

/-- `Web.hashSignUp` forwards only Argon2id PHC encodings under the supplied 16-byte salt. -/
theorem hashSignUp_hashes_password (s : Web.Settings) (salt : ByteArray) (h : salt.size = 16)
    (req : Http.Request) (csrf : Option String) {out : Request}
    (hok : Web.hashSignUp s salt h req csrf = .ok out) :
    ∃ name password phc,
      s.password.hash salt h password = some phc ∧
      out = .signUp name phc.encode (req.field? "bot" == some "yes") ∧
      s.minPassword ≤ password.length := by
  unfold Web.hashSignUp Web.parseCredentials at hok
  split at hok
  · rename_i name password _ _; split at hok
    · cases hok
    · rename_i hge; simp only [bind, Except.bind] at hok
      cases hh : s.password.hash salt h password with
      | none => simp [hh] at hok
      | some phc =>
        simp only [hh, pure, Except.pure, Except.ok.injEq] at hok
        exact ⟨name, password, phc, hh, hok.symm, Nat.le_of_not_lt hge⟩
  · cases hok

/-- `Web.checkLogInCredentials` emits `.logIn` only on `.ok stored` with `checked.stored = stored`. -/
theorem checkLogIn_against_stored (s : Web.Settings) (salt : ByteArray) (h : salt.size = 16)
    (name : Name) (password : String) (read : Db.Outcome RookeryError (Option String))
    {out : Request} (hok : Web.checkLogInCredentials s salt h name password read = .ok out) :
    ∃ stored checked, read = .ok stored ∧ out = .logIn name checked ∧ checked.stored = stored ∧
      ∀ hash newHash, checked = .right hash (some newHash) →
        ∃ phc, s.password.hash salt h password = some phc ∧ newHash = phc.encode := by
  cases read with
  | aborted _ | failed _ | unknown _ => simp [Web.checkLogInCredentials] at hok
  | ok stored =>
    simp only [Web.checkLogInCredentials, Except.ok.injEq] at hok
    refine ⟨stored, Web.check s salt h password stored, rfl, hok.symm, ?_, ?_⟩
    · unfold Web.check; cases stored with
      | none => rfl
      | some hash =>
        simp only [bind, Option.bind]; cases Auth.Stored.read? hash with
        | none => rfl
        | some st => dsimp only; cases s.password.verify password st <;> simp [Checked.stored]
    · intro hash newHash hright; unfold Web.check at hright; cases stored with
      | none => cases hright
      | some storedHash =>
        simp only [bind, Option.bind] at hright
        cases hread : Auth.Stored.read? storedHash with
        | none => simp [hread] at hright
        | some st =>
          simp only [hread] at hright
          cases hv : s.password.verify password st with
          | wrong | ok => simp [hv] at hright
          | rehash =>
            simp only [hv, Checked.right.injEq, Option.map_eq_some_iff] at hright
            obtain ⟨_, phc, hh, henc⟩ := hright; exact ⟨phc, hh, henc.symm⟩

end Rookery
