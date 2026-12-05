/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Web.Http.Router
public import Lanes.Web.Http.RouteSound

/-!
Soundness theorems for `Lanes.Http.Router`:

- `router_requires_auth`: a route with `policy.auth = .required` never invokes its handler or runs
  a database query/transaction when `AuthScheme.verify` returns `none`.
- `router_enforces_csrf`: a mutating route with `policy.csrf = true` never invokes its handler or
  touches the database when `AuthScheme.checkCsrf` fails.
- `router_enforces_maxBody`: a route with `policy.maxBodyBytes = some limit` refuses bodies over
  `limit` with `413` before invoking its handler.
- `endpoint_liveQuery_readOnly` and `endpoint_static_readOnly`: live-query and static endpoints
  never produce `.txn` actions.
-/

@[expose] public section

namespace Lanes.Http.Router

variable {U Q A : Type}

/-- If `guard` sees `policy.maxBodyBytes = some limit` exceeded, it answers `413` without invoking `run`. -/
theorem guard_maxBody (scheme : AuthScheme U) (policy : RoutePolicy) (ctx : Ctx U)
    (run : Option (AuthenticatedAs U) → Action Q A) {limit : Nat}
    (hlim : policy.maxBodyBytes = some limit) (hbig : limit < ctx.request.body.size) :
    guard scheme policy ctx run = .respond (Response.text "request body too large\n" 413) := by
  simp [guard, checkPolicy, hlim, hbig]

/-- If `policy.auth = .required` and `ctx.auth = none` (and body limit passes), `guard` returns
`onUnauthenticated` without invoking `run`. -/
theorem guard_requires_auth (scheme : AuthScheme U) (policy : RoutePolicy) (ctx : Ctx U)
    (run : Option (AuthenticatedAs U) → Action Q A)
    (hauth : policy.auth = .required) (hnone : ctx.auth = none)
    (hbody : ∀ limit, policy.maxBodyBytes = some limit → ctx.request.body.size ≤ limit) :
    guard scheme policy ctx run = .respond (scheme.onUnauthenticated ctx.request) := by
  unfold guard checkPolicy
  cases hm : policy.maxBodyBytes with
  | none => simp [checkPolicy.checkAuth, hauth, hnone]
  | some limit =>
    have hle := hbody limit hm
    have hnot : ¬ (limit < ctx.request.body.size) := Nat.not_lt.mpr hle
    simp [hnot, checkPolicy.checkAuth, hauth, hnone]

/-- If `policy.csrf = true`, the method is mutating, and `checkCsrf` fails (while body and auth
checks pass), `guard` returns `onForbidden` without invoking `run`. -/
theorem guard_enforces_csrf (scheme : AuthScheme U) (policy : RoutePolicy) (ctx : Ctx U)
    (run : Option (AuthenticatedAs U) → Action Q A)
    (hcsrf : policy.csrf = true) (hmut : ctx.request.method.isMutating = true)
    (hfail : scheme.checkCsrf ctx = false)
    (hbody : ∀ limit, policy.maxBodyBytes = some limit → ctx.request.body.size ≤ limit)
    (hauth : policy.auth = .required → ctx.auth.isSome = true) :
    guard scheme policy ctx run = .respond (scheme.onForbidden ctx.request) := by
  have hcheck : checkPolicy.checkAuth scheme policy ctx = .error (scheme.onForbidden ctx.request) := by
    unfold checkPolicy.checkAuth
    cases hp : policy.auth with
    | any => simp [hcsrf, hmut, hfail]
    | required =>
      have hsome := hauth hp
      cases ha : ctx.auth with
      | none => simp [ha] at hsome
      | some me => simp [hcsrf, hmut, hfail]
  unfold guard checkPolicy
  cases hm : policy.maxBodyBytes with
  | none => simp [hcheck]
  | some limit =>
    have hle := hbody limit hm
    have hnot : ¬ (limit < ctx.request.body.size) := Nat.not_lt.mpr hle
    simp [hnot, hcheck]

/-- A CORS preflight on a router with `cors = some cfg` always answers directly without touching
the database. -/
theorem decide_preflight_no_db (router : Router U Q A) (request : Request) {cfg : Cors.Config}
    (hcors : router.cors = some cfg) (hpre : Cors.isPreflight request = true) :
    ∃ resp, router.decide request = .respond resp := by
  have hsome : (cfg.preflight? request).isSome = true := by
    unfold Cors.Config.preflight?
    simp only [hpre, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    cases cfg.allowOrigin? request with
    | none => rfl
    | some _ => dsimp only; split <;> rfl
  obtain ⟨resp, hresp⟩ := Option.isSome_iff_exists.mp hsome
  exact ⟨resp, by simp [decide, hcors, hresp]⟩

/-- A matched `.required` route on a non-preflight unauthenticated request never touches the
database. -/
theorem decide_requires_auth (router : Router U Q A) (request : Request)
    {ep : Endpoint U Q A} {run : Ctx U → Option (AuthenticatedAs U) → Action Q A}
    (hfind : router.findEndpoint request = some (ep, run))
    (hauth : ep.policy.auth = .required)
    (hverify : router.auth.verify (request.arrived_ms / 1000) request = none)
    (hbody : ∀ limit, ep.policy.maxBodyBytes = some limit → request.body.size ≤ limit)
    (hnotPre : router.cors.bind (·.preflight? request) = none := by rfl) :
    router.decide request = .respond (Cors.applyOpt router.cors request (router.auth.onUnauthenticated request)) := by
  have hneq : (AuthMode.required == AuthMode.any) = false := by decide
  have hguard : guard router.auth ep.policy (router.auth.context request)
      (run (router.auth.context request)) = .respond (router.auth.onUnauthenticated request) := by
    apply guard_requires_auth
    · exact hauth
    · simp [AuthScheme.context, AuthScheme.authenticate, hverify]
    · exact hbody
  simp only [decide, hnotPre, hfind, hauth, hneq, Bool.and_false, Bool.false_and,
    Bool.false_eq_true, ↓reduceIte, hguard]
  cases router.cors <;> rfl

/-- A matched CSRF-protected mutating route that fails `checkCsrf` never touches the database. -/
theorem decide_enforces_csrf (router : Router U Q A) (request : Request)
    {ep : Endpoint U Q A} {run : Ctx U → Option (AuthenticatedAs U) → Action Q A}
    (hfind : router.findEndpoint request = some (ep, run))
    (hcsrf : ep.policy.csrf = true) (hmut : request.method.isMutating = true)
    (hfail : router.auth.checkCsrf (router.auth.context request) = false)
    (hbody : ∀ limit, ep.policy.maxBodyBytes = some limit → request.body.size ≤ limit)
    (hauth : ep.policy.auth = .required → (router.auth.context request).auth.isSome = true) :
    router.decide request = .respond (Cors.applyOpt router.cors request (router.auth.onForbidden request)) := by
  have hnotOpt : request.method ≠ .options := by
    intro hopt
    rw [hopt] at hmut
    cases hmut
  have hnotPre : router.cors.bind (·.preflight? request) = none := by
    cases hcors : router.cors with
    | none => rfl
    | some cfg =>
      simp only [Option.bind_some]
      have hbeq : (request.method == .options) = false := beq_eq_false_iff_ne.mpr hnotOpt
      simp [Cors.Config.preflight?, Cors.isPreflight, hbeq]
  have hguard := guard_enforces_csrf router.auth ep.policy (router.auth.context request)
    (run (router.auth.context request)) hcsrf hmut hfail hbody hauth
  simp only [decide, hnotPre, hfind, hcsrf, Bool.not_true, Bool.and_false, Bool.false_and,
    Bool.false_eq_true, ↓reduceIte, hguard]
  cases router.cors <;> rfl

/-- A matched route with `maxBodyBytes = some limit` refuses bodies over `limit` with `413` on a
non-preflight request without touching the database. -/
theorem decide_enforces_maxBody (router : Router U Q A) (request : Request)
    {ep : Endpoint U Q A} {run : Ctx U → Option (AuthenticatedAs U) → Action Q A}
    {limit : Nat}
    (hfind : router.findEndpoint request = some (ep, run))
    (hlim : ep.policy.maxBodyBytes = some limit)
    (hbig : limit < request.body.size)
    (hnotPre : router.cors.bind (·.preflight? request) = none := by rfl) :
    router.decide request =
      .respond (Cors.applyOpt router.cors request (Response.text "request body too large\n" 413)) := by
  have hguard : guard router.auth ep.policy (router.auth.context request)
      (run (router.auth.context request)) = .respond (Response.text "request body too large\n" 413) :=
    guard_maxBody router.auth ep.policy (router.auth.context request)
      (run (router.auth.context request)) hlim hbig
  simp only [decide, hnotPre, hfind, hlim, Option.isNone_some, Bool.and_false,
    Bool.false_eq_true, ↓reduceIte, hguard]
  cases router.cors <;> rfl

/-- `checkCsrf` fails closed when `AuthScheme.origin` is unset for anonymous or cookie-authenticated
requests. -/
theorem checkCsrf_none_origin (scheme : AuthScheme U) (ctx : Ctx U) (h : scheme.origin = none)
    (hnotBearer : ctx.auth.all (·.viaCookie) = true) :
    scheme.checkCsrf ctx = false := by
  cases ha : ctx.auth with
  | none => simp [AuthScheme.checkCsrf, ha, h]
  | some a =>
    simp only [ha, Option.all_some] at hnotBearer
    simp [AuthScheme.checkCsrf, ha, hnotBearer, h]

/-- Non-cookie credentials (`viaCookie = false`, e.g. Bearer tokens) are not subject to browser
CSRF checks. -/
theorem checkCsrf_bearer (scheme : AuthScheme U) (ctx : Ctx U) {a : AuthenticatedAs U}
    (ha : ctx.auth = some a) (hbearer : a.viaCookie = false) :
    scheme.checkCsrf ctx = true := by
  simp [AuthScheme.checkCsrf, ha, hbearer]

/-- `checkCsrf` fails closed for cookie-authenticated requests when `AuthScheme.keys` is unset. -/
theorem checkCsrf_cookie_none_keys (scheme : AuthScheme U) (ctx : Ctx U) {a : AuthenticatedAs U}
    (ha : ctx.auth = some a) (hcookie : a.viaCookie = true) (hk : scheme.keys = none) :
    scheme.checkCsrf ctx = false := by
  simp [AuthScheme.checkCsrf, ha, hcookie, hk]

/-- `checkCsrf` fails closed for anonymous and cookie-authenticated requests when both `Origin`
and `Sec-Fetch-Site` headers are absent. -/
theorem checkCsrf_missing_origin_headers (scheme : AuthScheme U) (ctx : Ctx U)
    (hnotBearer : ctx.auth.all (·.viaCookie) = true)
    (ho : ctx.request.headerValues "origin" = [])
    (hs : ctx.request.headerValues "sec-fetch-site" = []) :
    scheme.checkCsrf ctx = false := by
  have hsame : ∀ origin, ctx.request.sameOrigin origin = false := fun origin => by
    simp [Request.sameOrigin, ho, hs]
  cases ha : ctx.auth with
  | none =>
    cases horg : scheme.origin <;> simp [AuthScheme.checkCsrf, ha, horg, hsame]
  | some a =>
    simp only [ha, Option.all_some] at hnotBearer
    cases horg : scheme.origin <;> simp [AuthScheme.checkCsrf, ha, hnotBearer, horg, hsame]

/-- `checkCsrf` fails closed for anonymous requests when `anonCsrf` is configured without signing
`keys`. -/
theorem checkCsrf_anon_none_keys (scheme : AuthScheme U) (ctx : Ctx U) {cfg : AnonCsrf.Config}
    (ha : ctx.auth = none) (hcfg : scheme.anonCsrf = some cfg) (hk : scheme.keys = none) :
    scheme.checkCsrf ctx = false := by
  simp [AuthScheme.checkCsrf, ha, hcfg, hk]

/-- `checkCsrf` fails closed for anonymous requests when `anonCsrf` is configured and the request
lacks the anonymous CSRF cookie. -/
theorem checkCsrf_anon_missing_cookie (scheme : AuthScheme U) (ctx : Ctx U) {cfg : AnonCsrf.Config}
    (ha : ctx.auth = none) (hcfg : scheme.anonCsrf = some cfg)
    (hnoCookie : ctx.request.cookie? (AnonCsrf.cookieName cfg) = none) :
    scheme.checkCsrf ctx = false := by
  simp only [AuthScheme.checkCsrf, ha, hcfg]
  cases hk : scheme.keys with
  | none => simp
  | some keys =>
    simp only
    cases hsup : (ctx.request.header? scheme.csrfHeader.toLower).orElse (fun _ => ctx.request.field? scheme.csrfField) with
    | none => simp
    | some tok => simp [AnonCsrf.verify, hnoCookie]

/-- An anonymous CSRF cookie and form token verify before expiry. -/
theorem anonCsrf_verify_valid (keys : Auth.Keys) (cfg : AnonCsrf.Config)
    {issued_s now_s : Nat} (h : now_s < issued_s + cfg.ttl_s) (nonce : String)
    (req : Request) (hcookie : req.cookie? (AnonCsrf.cookieName cfg) =
      some (Auth.sign keys AnonCsrf.purpose (issued_s + cfg.ttl_s) nonce)) :
    AnonCsrf.verify keys cfg now_s req (Auth.formToken keys nonce) = true := by
  simp [AnonCsrf.verify, hcookie, Auth.verify_sign keys AnonCsrf.purpose h, Auth.checkForm_formToken]

/-- An expired anonymous CSRF cookie is refused even with the matching form token. -/
theorem anonCsrf_verify_expired (keys : Auth.Keys) (cfg : AnonCsrf.Config)
    {issued_s now_s : Nat} (h : issued_s + cfg.ttl_s ≤ now_s) (nonce : String)
    (req : Request) (hcookie : req.cookie? (AnonCsrf.cookieName cfg) =
      some (Auth.sign keys AnonCsrf.purpose (issued_s + cfg.ttl_s) nonce)) :
    AnonCsrf.verify keys cfg now_s req (Auth.formToken keys nonce) = false := by
  simp [AnonCsrf.verify, hcookie, Auth.sign, Auth.verify_expired keys keys.current AnonCsrf.purpose h]

/-- `Endpoint.liveQuery` never produces a `.txn` action. -/
theorem endpoint_liveQuery_readOnly {α : Type} (route : Route α)
    (handle : α → Ctx U → Except Response (Q × (A → Option (String × String) → Response)))
    (policy : RoutePolicy) (watchRoute : Option (α → String) := none) (req : Request)
    {fn : Ctx U → Option (AuthenticatedAs U) → Action Q A}
    (hm : (Endpoint.liveQuery route handle policy watchRoute).match? req = some fn)
    (ctx : Ctx U) (auth : Option (AuthenticatedAs U)) :
    (fn ctx auth).isReadOnly = true := by
  simp only [Endpoint.liveQuery, Option.map_eq_some_iff] at hm
  obtain ⟨a, _, rfl⟩ := hm
  dsimp only
  cases handle a ctx <;> rfl

/-- `Endpoint.liveQueryAuth` never produces a `.txn` action. -/
theorem endpoint_liveQueryAuth_readOnly {α : Type} (route : Route α)
    (handle : α → Ctx U → AuthenticatedAs U →
      Except Response (Q × (A → Option (String × String) → Response)))
    (policy : RoutePolicy) (watchRoute : Option (α → String) := none) (req : Request)
    {fn : Ctx U → Option (AuthenticatedAs U) → Action Q A}
    (hm : (Endpoint.liveQueryAuth route handle policy watchRoute).match? req = some fn)
    (ctx : Ctx U) (auth : Option (AuthenticatedAs U)) :
    (fn ctx auth).isReadOnly = true := by
  simp only [Endpoint.liveQueryAuth, Option.map_eq_some_iff] at hm
  obtain ⟨a, _, rfl⟩ := hm
  cases auth with
  | none => rfl
  | some me => dsimp only; cases handle a ctx me <;> rfl

/-- `Endpoint.query` never produces a `.txn` action. -/
theorem endpoint_query_readOnly {α : Type} (route : Route α)
    (handle : α → Ctx U → Except Response (Q × (A → Response)))
    (policy : RoutePolicy) (req : Request)
    {fn : Ctx U → Option (AuthenticatedAs U) → Action Q A}
    (hm : (Endpoint.query route handle policy).match? req = some fn)
    (ctx : Ctx U) (auth : Option (AuthenticatedAs U)) :
    (fn ctx auth).isReadOnly = true := by
  simp only [Endpoint.query, Option.map_eq_some_iff] at hm
  obtain ⟨a, _, rfl⟩ := hm
  dsimp only
  cases handle a ctx <;> rfl

/-- `Endpoint.queryAuth` never produces a `.txn` action. -/
theorem endpoint_queryAuth_readOnly {α : Type} (route : Route α)
    (handle : α → Ctx U → AuthenticatedAs U → Except Response (Q × (A → Response)))
    (policy : RoutePolicy) (req : Request)
    {fn : Ctx U → Option (AuthenticatedAs U) → Action Q A}
    (hm : (Endpoint.queryAuth route handle policy).match? req = some fn)
    (ctx : Ctx U) (auth : Option (AuthenticatedAs U)) :
    (fn ctx auth).isReadOnly = true := by
  simp only [Endpoint.queryAuth, Option.map_eq_some_iff] at hm
  obtain ⟨a, _, rfl⟩ := hm
  cases auth with
  | none => rfl
  | some me => dsimp only; cases handle a ctx me <;> rfl

/-- `Endpoint.static` never produces a database action: every match is `.respond`. -/
theorem endpoint_static_readOnly (assets : List Static.Asset) (req : Request)
    {fn : Ctx U → Option (AuthenticatedAs U) → Action Q A}
    (hm : (Endpoint.static (U := U) (Q := Q) (A := A) assets).match? req = some fn)
    (ctx : Ctx U) (auth : Option (AuthenticatedAs U)) :
    (fn ctx auth).isReadOnly = true := by
  simp only [Endpoint.static, Option.map_eq_some_iff] at hm
  obtain ⟨resp, _, rfl⟩ := hm
  rfl

/-- `Action.map` preserves read-only classification. -/
theorem action_map_readOnly {Q₁ A₁ Q₂ A₂ : Type} (toQ : Q₁ → Q₂) (fromA : A₂ → Option A₁)
    (a : Action Q₁ A₁) : (a.map toQ fromA).isReadOnly = a.isReadOnly := by
  cases a <;> rfl

/-- `Endpoint.stripPrefix` succeeds iff the request path begins with `segs`. -/
theorem stripPrefix_eq_some (segs path rest : List String) :
    Endpoint.stripPrefix segs path = some rest ↔ path = segs ++ rest := by
  induction segs generalizing path with
  | nil => simp [Endpoint.stripPrefix, eq_comm]
  | cons s segs ih =>
    cases path with
    | nil => simp [Endpoint.stripPrefix]
    | cons p ps =>
      simp only [Endpoint.stripPrefix, List.cons_append, List.cons.injEq]
      by_cases h : s = p
      · subst h; simp [ih]
      · have hbeq : (s == p) = false := beq_eq_false_iff_ne.mpr h
        simp [hbeq, Ne.symm h]

/-- `Endpoint.prefixPath` matches iff the request path starts with `segs` and `ep` matches the
remaining segments. -/
theorem endpoint_prefixPath_match?_iff (segs : List String) (ep : Endpoint U Q A) (req : Request)
    (fn : Ctx U → Option (AuthenticatedAs U) → Action Q A) :
    (ep.prefixPath segs).match? req = some fn ↔
      ∃ rest, req.path = segs ++ rest ∧ ep.match? { req with path := rest } = some fn := by
  simp only [Endpoint.prefixPath, Option.bind_eq_some_iff, stripPrefix_eq_some]

/-- `Endpoint.prefixPath` preserves read-only endpoints. -/
theorem endpoint_prefixPath_readOnly (segs : List String) (ep : Endpoint U Q A)
    (hro : ∀ r fn ctx auth, ep.match? r = some fn → (fn ctx auth).isReadOnly = true)
    (req : Request) {fn : Ctx U → Option (AuthenticatedAs U) → Action Q A}
    (hm : (ep.prefixPath segs).match? req = some fn)
    (ctx : Ctx U) (auth : Option (AuthenticatedAs U)) :
    (fn ctx auth).isReadOnly = true := by
  obtain ⟨rest, _, hmatch⟩ := (endpoint_prefixPath_match?_iff segs ep req fn).mp hm
  exact hro { req with path := rest } fn ctx auth hmatch

/-- `Endpoint.map` preserves read-only endpoints. -/
theorem endpoint_map_readOnly {Q₁ A₁ Q₂ A₂ : Type} (toQ : Q₁ → Q₂) (fromA : A₂ → Option A₁)
    (ep : Endpoint U Q₁ A₁)
    (hro : ∀ r fn ctx auth, ep.match? r = some fn → (fn ctx auth).isReadOnly = true)
    (req : Request) {fn : Ctx U → Option (AuthenticatedAs U) → Action Q₂ A₂}
    (hm : (ep.map toQ fromA).match? req = some fn)
    (ctx : Ctx U) (auth : Option (AuthenticatedAs U)) :
    (fn ctx auth).isReadOnly = true := by
  simp only [Endpoint.map, Option.map_eq_some_iff] at hm
  obtain ⟨fn₁, hmatch, rfl⟩ := hm
  rw [action_map_readOnly]
  exact hro req fn₁ ctx auth hmatch

/-- Any endpoint returned by `Router.findEndpoint` belongs to `router.endpoints` and matched
either `request` directly or `{ request with method := .get }` for a `HEAD` fallback. -/
theorem findEndpoint_mem (router : Router U Q A) (request : Request)
    {ep : Endpoint U Q A} {run : Ctx U → Option (AuthenticatedAs U) → Action Q A}
    (h : router.findEndpoint request = some (ep, run)) :
    ep ∈ router.endpoints ∧ ∃ req', ep.match? req' = some run := by
  have ofFind : ∀ (r : Request),
      (router.endpoints.findSome? fun e => (e.match? r).map (e, ·)) = some (ep, run) →
      ep ∈ router.endpoints ∧ ∃ req', ep.match? req' = some run := by
    intro r hf
    rw [List.findSome?_eq_some_iff] at hf
    obtain ⟨_, ep', _, hsplit, hmap, _⟩ := hf
    simp only [Option.map_eq_some_iff] at hmap
    obtain ⟨run', hmatch, heq⟩ := hmap
    cases heq
    exact ⟨hsplit ▸ List.mem_append_right _ List.mem_cons_self, r, hmatch⟩
  unfold findEndpoint at h
  cases hf : router.endpoints.findSome? fun e => (e.match? request).map (e, ·) with
  | some hit =>
    simp only [hf, Option.some.injEq] at h
    subst h
    exact ofFind request hf
  | none =>
    simp only [hf] at h
    split at h
    · exact ofFind { request with method := .get } h
    · cases h

/-- **Universal route-property combinator (`Router.forall_endpoints`)**: if `P` holds on every
immediate `.respond` action, is preserved by `Action.mapResponse`, and holds for every matched
endpoint in `router.endpoints` (under `guard` or bypass), then `P (router.decide request)` holds. -/
theorem forall_endpoints (router : Router U Q A) (request : Request)
    (P : Action Q A → Prop)
    (hrespond : ∀ resp, P (.respond resp))
    (hmap : ∀ f a, P a → P (a.mapResponse f))
    (hroutes : ∀ ep ∈ router.endpoints, ∀ req' run,
      ep.match? req' = some run →
      P (if ep.bypassContext && ep.policy.auth == .any && !ep.policy.csrf && ep.policy.maxBodyBytes.isNone then
          run { request, arrived_ms := request.arrived_ms, auth := none } none
        else
          let ctx := router.auth.context request
          guard router.auth ep.policy ctx (run ctx))) :
    P (router.decide request) := by
  unfold decide
  cases hpre : router.cors.bind (·.preflight? request) with
  | some resp => exact hrespond resp
  | none =>
    dsimp only
    have hbody : P (match router.findEndpoint request with
        | none => .respond (router.unmatchedResponse request)
        | some (ep, run) =>
          if ep.bypassContext && ep.policy.auth == .any && !ep.policy.csrf && ep.policy.maxBodyBytes.isNone then
            run { request, arrived_ms := request.arrived_ms, auth := none } none
          else
            let ctx := router.auth.context request
            guard router.auth ep.policy ctx (run ctx)) := by
      cases hf : router.findEndpoint request with
      | none => exact hrespond _
      | some pair =>
        rcases pair with ⟨ep, run⟩
        obtain ⟨hmem, req', hmatch⟩ := findEndpoint_mem router request hf
        exact hroutes ep hmem req' run hmatch
    cases hcors : router.cors with
    | none => exact hbody
    | some cfg => exact hmap (cfg.apply request) _ hbody

/-- When no endpoint matches `request` (and it is not a CORS preflight), if `allowedMethods` is
non-empty then `router.decide` answers `onMethodNotAllowed` (`405` + `Allow`) without touching
the database. -/
theorem decide_methodNotAllowed (router : Router U Q A) (request : Request)
    (hnone : router.findEndpoint request = none)
    (hallowed : (router.allowedMethods request.path).isEmpty = false)
    (hnotPre : router.cors.bind (·.preflight? request) = none := by rfl) :
    router.decide request =
      .respond (Cors.applyOpt router.cors request
        (router.onMethodNotAllowed (router.allowedMethods request.path) request)) := by
  simp only [decide, hnotPre, hnone, unmatchedResponse, hallowed, Bool.false_eq_true, ↓reduceIte]
  cases router.cors <;> rfl

/-- `RateLimitPolicy.check` keeps the token-bucket table bounded by `rl.config.maxKeys`. -/
theorem rateLimit_check_bounded (rl : RateLimitPolicy) (proxy : TrustedProxyConfig)
    {tab : RateLimit.Table String} (h : tab.buckets.size ≤ rl.config.maxKeys) (req : Request) :
    (rl.check proxy tab req).2.buckets.size ≤ rl.config.maxKeys := by
  unfold RateLimitPolicy.check
  dsimp only
  split
  · exact h
  · next key _ =>
    split <;> exact RateLimit.Table.size_allow_le rl.config h key req.arrived_ms rl.cost

end Lanes.Http.Router
