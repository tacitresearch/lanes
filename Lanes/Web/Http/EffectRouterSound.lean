/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Web.Http.EffectRouter
public import Lanes.Web.Http.RouteSound

/-!
Soundness theorems for `Lanes.Http.Effect.EffectRouter`:
- Lawful monad laws (`RouteEff.bind_pure`, `RouteEff.bind_assoc`) and `mapResponse_isPure`,
- Guard theorems (`guard_auth`, `guard_authz`, `guard_csrf`, `guard_maxBody`) lifted across
  mounted sub-routers (`decide_requires_auth`, `decide_enforces_csrf`, `decide_enforces_maxBody`,
  `decide_enforces_authz`),
- `methodNotAllowed_405` (`405` + `Allow` on unmatched method with matching path),
- `trailingSlash_redirect_308` (`308` redirect preserving query under `.redirect` policy),
- `ws_origin_fail_closed` (browser WebSocket upgrades with `.inherit` and unset origin fail closed),
- `forall_routes` and `forall_routes_auth_pure` proof combinators eliminating positional `rcases`.
-/

@[expose] public section

namespace Lanes.Http.Effect

open Lanes.Http

universe u v

variable {Q : Type → Type u} {Cmd : Type → Type v} {Ext : Type → Type} {E : Type}

namespace RouteEff

theorem bind_pure {α : Type} (e : RouteEff Q Cmd Ext E α) : e.bind RouteEff.pure = e := by
  induction e with
  | pure a => rfl
  | query q k ih => simp only [RouteEff.bind]; congr; funext r; exact ih r
  | liveQuery q t k ih => simp only [RouteEff.bind]; congr; funext r tok; exact ih r tok
  | txn c k ih => simp only [RouteEff.bind]; congr; funext r; exact ih r
  | hashPassword pw k ih => simp only [RouteEff.bind]; congr; funext h; exact ih h
  | verifyPassword pw h k ih => simp only [RouteEff.bind]; congr; funext ok; exact ih ok
  | randomBytes n k ih => simp only [RouteEff.bind]; congr; funext b; exact ih b
  | httpCall req k ih => simp only [RouteEff.bind]; congr; funext r; exact ih r
  | stream s hs cs => rfl
  | streamPull s hs src => rfl
  | ws h post => rfl
  | ext op k ih => simp only [RouteEff.bind]; congr; funext r; exact ih r

theorem bind_assoc {α β γ : Type} (e : RouteEff Q Cmd Ext E α)
    (f : α → RouteEff Q Cmd Ext E β) (g : β → RouteEff Q Cmd Ext E γ) :
    (e.bind f).bind g = e.bind fun a => (f a).bind g := by
  induction e with
  | pure a => rfl
  | query q k ih => simp only [RouteEff.bind]; congr; funext r; exact ih r
  | liveQuery q t k ih => simp only [RouteEff.bind]; congr; funext r tok; exact ih r tok
  | txn c k ih => simp only [RouteEff.bind]; congr; funext r; exact ih r
  | hashPassword pw k ih => simp only [RouteEff.bind]; congr; funext h; exact ih h
  | verifyPassword pw h k ih => simp only [RouteEff.bind]; congr; funext ok; exact ih ok
  | randomBytes n k ih => simp only [RouteEff.bind]; congr; funext b; exact ih b
  | httpCall req k ih => simp only [RouteEff.bind]; congr; funext r; exact ih r
  | stream s hs cs => rfl
  | streamPull s hs src => rfl
  | ws h post => rfl
  | ext op k ih => simp only [RouteEff.bind]; congr; funext r; exact ih r

theorem mapResponse_isPure (f : Response → Response) (e : RouteEff Q Cmd Ext E Response) :
    (e.mapResponse f).isPure = e.isPure := by
  cases e <;> rfl

end RouteEff

/-- **CSWSH origin check fails closed**: a WebSocket endpoint with `origin = .inherit` and no
configured router origin always refuses upgrades before `onConnect` runs. -/
theorem ws_origin_fail_closed {S : Type} (ep : WsEndpoint Q Cmd S E) (req : Request)
    (hinh : ep.origin = .inherit) :
    ep.checkOrigin none req = false := by
  simp [WsEndpoint.checkOrigin, hinh, WebSocket.OriginPolicy.resolve]

namespace EffectRouter

/-- Every endpoint returned by `EffectRouter.findEndpoint` belongs to `router.endpoints` and
matched either `router.normalizeReq req` or its `HEAD → GET` fallback. -/
theorem findEndpoint_mem (router : EffectRouter Q Cmd Ext E) (req : Request)
    {ep : MountedEndpoint Q Cmd Ext E} {eff : RouteEff Q Cmd Ext E Response}
    (h : router.findEndpoint req = some (ep, eff)) :
    ep ∈ router.endpoints ∧
      (ep.run router.proxy (router.normalizeReq req) = some eff ∨
        (req.method = .head ∧
          ep.run router.proxy { router.normalizeReq req with method := .get } = some eff)) := by
  have ofFind : ∀ (r : Request),
      (router.endpoints.findSome? fun e => (e.run router.proxy r).map (e, ·)) = some (ep, eff) →
      ep ∈ router.endpoints ∧ ep.run router.proxy r = some eff := by
    intro r hf
    rw [List.findSome?_eq_some_iff] at hf
    obtain ⟨_, ep', _, hsplit, hmap, _⟩ := hf
    simp only [Option.map_eq_some_iff] at hmap
    obtain ⟨eff', hrun, heq⟩ := hmap
    cases heq
    exact ⟨hsplit ▸ List.mem_append_right _ List.mem_cons_self, hrun⟩
  unfold EffectRouter.findEndpoint at h
  cases hf : router.endpoints.findSome? fun e => (e.run router.proxy (router.normalizeReq req)).map (e, ·) with
  | some hit =>
    simp only [hf, Option.some.injEq] at h
    subst h
    obtain ⟨hm, hr⟩ := ofFind (router.normalizeReq req) hf
    exact ⟨hm, .inl hr⟩
  | none =>
    simp only [hf] at h
    split at h
    · rename_i hhead
      have hmhead : req.method = .head := by simpa [EffectRouter.normalizeReq] using hhead
      obtain ⟨hm, hr⟩ := ofFind { router.normalizeReq req with method := .get } h
      exact ⟨hm, .inr ⟨hmhead, hr⟩⟩
    · cases h

/-- **Universal route-property combinator (`EffectRouter.forall_routes`)**: if `P` holds on every
immediate `.pure` response, is preserved by `RouteEff.mapResponse`, and holds on every matched
endpoint's effect across all mounted sub-routers, then `P (router.decide req)` holds. -/
theorem forall_routes (router : EffectRouter Q Cmd Ext E) (req : Request)
    (P : RouteEff Q Cmd Ext E Response → Prop)
    (hpure : ∀ resp, P (.pure resp))
    (hmap : ∀ f e, P e → P (e.mapResponse f))
    (hroutes : ∀ ep ∈ router.endpoints, ∀ eff,
      (ep.run router.proxy (router.normalizeReq req) = some eff ∨
        (req.method = .head ∧
          ep.run router.proxy { router.normalizeReq req with method := .get } = some eff)) →
      P eff) :
    P (router.decide req) := by
  unfold EffectRouter.decide
  cases hpre : router.cors.bind (·.preflight? req) with
  | some resp => exact hpure resp
  | none =>
    dsimp only
    cases hredir : router.trailingSlash.redirectTarget? req with
    | some target => exact hpure _
    | none =>
      dsimp only
      cases hsub : router.subPreflight? req with
      | some resp => exact hpure resp
      | none =>
        dsimp only
        have hbody : P (match router.findEndpoint req with
            | some (_, e) => e
            | none =>
              let allowed := router.allowedMethods req.path
              if allowed.isEmpty then .pure (router.notFound req)
              else .pure (router.onMethodNotAllowed allowed req)) := by
          cases hf : router.findEndpoint req with
          | none =>
            dsimp only
            split <;> exact hpure _
          | some pair =>
            rcases pair with ⟨ep, eff⟩
            obtain ⟨hmem, hrun⟩ := findEndpoint_mem router req hf
            exact hroutes ep hmem eff hrun
        cases hcors : router.cors with
        | none => exact hbody
        | some cfg => exact hmap (cfg.apply req) _ hbody

/-- **Auth-guard theorem across all mounted sub-routers**: when a non-preflight, non-redirect
request directly matches a mounted endpoint with `policy.auth = .required` and `verifyOk = false`
(within `maxBodyBytes`), `router.decide req` returns `.pure` without touching DB, crypto, HTTP,
WebSockets, or extension effects. -/
theorem decide_requires_auth (router : EffectRouter Q Cmd Ext E) (req : Request)
    {ep : MountedEndpoint Q Cmd Ext E} {eff : RouteEff Q Cmd Ext E Response}
    (hf : router.findEndpoint req = some (ep, eff))
    (hdirect : ep.run router.proxy (router.normalizeReq req) = some eff)
    (hauth : ep.policy.auth = .required)
    (hv : ep.verifyOk (router.normalizeReq req) = false)
    (hbody : ∀ limit, ep.policy.maxBodyBytes = some limit → req.body.size ≤ limit)
    (hnotPre : router.cors.bind (·.preflight? req) = none := by rfl)
    (hnotRedir : router.trailingSlash.redirectTarget? req = none := by rfl)
    (hnotSubPre : router.subPreflight? req = none := by rfl) :
    router.decide req =
      .pure (Cors.applyOpt router.cors req (ep.postProcess (router.normalizeReq req)
        (ep.onUnauthenticated (router.normalizeReq req)))) := by
  have hm : ep.matchesReq (router.normalizeReq req) = true := by
    rw [← ep.run_some_iff router.proxy, hdirect]; rfl
  have hreq := ep.run_requires_auth router.proxy (router.normalizeReq req) hm hauth hv hbody
  rw [hdirect] at hreq
  cases hreq
  simp only [EffectRouter.decide, hnotPre, hnotRedir, hnotSubPre, hf]
  cases router.cors <;> rfl

/-- **CSRF enforcement across all mounted sub-routers**: a mutating request failing CSRF on a
matched mounted endpoint immediately returns `.pure (onForbidden)`. -/
theorem decide_enforces_csrf (router : EffectRouter Q Cmd Ext E) (req : Request)
    {ep : MountedEndpoint Q Cmd Ext E} {eff : RouteEff Q Cmd Ext E Response}
    (hf : router.findEndpoint req = some (ep, eff))
    (hdirect : ep.run router.proxy (router.normalizeReq req) = some eff)
    (hcsrf : ep.policy.csrf = true)
    (hmut : req.method.isMutating = true)
    (hfail : ep.csrfOk (router.normalizeReq req) = false)
    (hbody : ∀ limit, ep.policy.maxBodyBytes = some limit → req.body.size ≤ limit)
    (hauth : ep.policy.auth = .required → ep.verifyOk (router.normalizeReq req) = true)
    (hnotPre : router.cors.bind (·.preflight? req) = none := by rfl)
    (hnotRedir : router.trailingSlash.redirectTarget? req = none := by rfl)
    (hnotSubPre : router.subPreflight? req = none := by rfl) :
    router.decide req =
      .pure (Cors.applyOpt router.cors req (ep.postProcess (router.normalizeReq req)
        (ep.onForbidden (router.normalizeReq req)))) := by
  have hm : ep.matchesReq (router.normalizeReq req) = true := by
    rw [← ep.run_some_iff router.proxy, hdirect]; rfl
  have hreq := ep.run_enforces_csrf router.proxy (router.normalizeReq req) hm hcsrf hmut hfail
    hbody hauth
  rw [hdirect] at hreq
  cases hreq
  simp only [EffectRouter.decide, hnotPre, hnotRedir, hnotSubPre, hf]
  cases router.cors <;> rfl

/-- **Body-limit enforcement across all mounted sub-routers**: an oversized request on a matched
mounted endpoint immediately returns `.pure (onTooLarge)` (`413`). -/
theorem decide_enforces_maxBody (router : EffectRouter Q Cmd Ext E) (req : Request)
    {ep : MountedEndpoint Q Cmd Ext E} {eff : RouteEff Q Cmd Ext E Response} {limit : Nat}
    (hf : router.findEndpoint req = some (ep, eff))
    (hdirect : ep.run router.proxy (router.normalizeReq req) = some eff)
    (hlim : ep.policy.maxBodyBytes = some limit)
    (hbig : limit < req.body.size)
    (hnotPre : router.cors.bind (·.preflight? req) = none := by rfl)
    (hnotRedir : router.trailingSlash.redirectTarget? req = none := by rfl)
    (hnotSubPre : router.subPreflight? req = none := by rfl) :
    router.decide req =
      .pure (Cors.applyOpt router.cors req (ep.postProcess (router.normalizeReq req)
        (ep.onTooLarge (router.normalizeReq req)))) := by
  have hm : ep.matchesReq (router.normalizeReq req) = true := by
    rw [← ep.run_some_iff router.proxy, hdirect]; rfl
  have hreq := ep.run_maxBody router.proxy (router.normalizeReq req) limit hm hlim hbig
  rw [hdirect] at hreq
  cases hreq
  simp only [EffectRouter.decide, hnotPre, hnotRedir, hnotSubPre, hf]
  cases router.cors <;> rfl

/-- **AuthZ enforcement across all mounted sub-routers**: when a verified user lacks the required
role (`authzOk = false` with pure `hasCheckDb = false`), `router.decide req` immediately returns
`.pure (onForbidden)`. -/
theorem decide_enforces_authz (router : EffectRouter Q Cmd Ext E) (req : Request)
    {ep : MountedEndpoint Q Cmd Ext E} {eff : RouteEff Q Cmd Ext E Response}
    (hf : router.findEndpoint req = some (ep, eff))
    (hdirect : ep.run router.proxy (router.normalizeReq req) = some eff)
    (hdb : ep.hasCheckDb = false)
    (hv : ep.verifyOk (router.normalizeReq req) = true)
    (hdeny : ep.authzOk (router.normalizeReq req) = false)
    (hbody : ∀ limit, ep.policy.maxBodyBytes = some limit → req.body.size ≤ limit)
    (hcsrf : ep.policy.csrf = true → req.method.isMutating = true →
      ep.csrfOk (router.normalizeReq req) = true)
    (hnotPre : router.cors.bind (·.preflight? req) = none := by rfl)
    (hnotRedir : router.trailingSlash.redirectTarget? req = none := by rfl)
    (hnotSubPre : router.subPreflight? req = none := by rfl) :
    router.decide req =
      .pure (Cors.applyOpt router.cors req (ep.postProcess (router.normalizeReq req)
        (ep.onForbidden (router.normalizeReq req)))) := by
  have hm : ep.matchesReq (router.normalizeReq req) = true := by
    rw [← ep.run_some_iff router.proxy, hdirect]; rfl
  have hreq := ep.run_enforces_authz router.proxy (router.normalizeReq req) hm hdb hv hdeny hbody hcsrf
  rw [hdirect] at hreq
  cases hreq
  simp only [EffectRouter.decide, hnotPre, hnotRedir, hnotSubPre, hf]
  cases router.cors <;> rfl

/-- **`405 Method Not Allowed` theorem**: whenever no endpoint matches `req`'s method+path (and
no CORS preflight or trailing-slash redirect applies), if at least one mounted endpoint matches
the path under another method, `router.decide req` returns `onMethodNotAllowed` with `Allow`. -/
theorem methodNotAllowed_405 (router : EffectRouter Q Cmd Ext E) (req : Request)
    (hnone : router.findEndpoint req = none)
    (hallowed : (router.allowedMethods req.path).isEmpty = false)
    (hnotPre : router.cors.bind (·.preflight? req) = none := by rfl)
    (hnotRedir : router.trailingSlash.redirectTarget? req = none := by rfl)
    (hnotSubPre : router.subPreflight? req = none := by rfl) :
    router.decide req =
      .pure (Cors.applyOpt router.cors req
        (router.onMethodNotAllowed (router.allowedMethods req.path) req)) := by
  simp only [EffectRouter.decide, hnotPre, hnotRedir, hnotSubPre, hnone, hallowed,
    Bool.false_eq_true, ↓reduceIte]
  cases router.cors <;> rfl

/-- **Trailing-slash redirect theorem**: under `trailingSlash = .redirect`, any non-preflight
request whose path has a trailing slash immediately receives `308` to the canonical target. -/
theorem trailingSlash_redirect_308 (router : EffectRouter Q Cmd Ext E) (req : Request)
    {target : String} (hredir : router.trailingSlash.redirectTarget? req = some target)
    (hnotPre : router.cors.bind (·.preflight? req) = none := by rfl) :
    router.decide req = .pure (Cors.applyOpt router.cors req (Response.redirect target 308)) := by
  simp [EffectRouter.decide, hnotPre, hredir]

/-- **Derived `forall_routes` combinator for anonymous-request isolation**: if every endpoint
capable of matching `req` (directly or via `HEAD → GET`) requires auth, rejects `req`'s
credentials, and accepts `req`'s body size, then `(router.decide req).isPure = true` (zero
DB/crypto/HTTP/streaming/WS/extension effects). -/
theorem forall_routes_auth_pure (router : EffectRouter Q Cmd Ext E) (req : Request)
    (hroutes : ∀ ep ∈ router.endpoints, ∀ r,
      (r = router.normalizeReq req ∨ (req.method = .head ∧ r = { router.normalizeReq req with method := .get })) →
      ep.matchesReq r = true →
      ep.policy.auth = .required ∧
      ep.verifyOk r = false ∧
      (∀ limit, ep.policy.maxBodyBytes = some limit → r.body.size ≤ limit)) :
    (router.decide req).isPure = true := by
  refine forall_routes router req (fun e => e.isPure = true) (fun _ => rfl)
    (fun f e h => by rw [RouteEff.mapResponse_isPure]; exact h) ?_
  intro ep hmem eff hrun
  rcases hrun with hdirect | ⟨hhead, hget⟩
  · have hm : ep.matchesReq (router.normalizeReq req) = true := by
      rw [← ep.run_some_iff router.proxy, hdirect]; rfl
    obtain ⟨hauth, hv, hbody⟩ := hroutes ep hmem (router.normalizeReq req) (.inl rfl) hm
    have hreq := ep.run_requires_auth router.proxy _ hm hauth hv hbody
    rw [hdirect] at hreq
    cases hreq
    rfl
  · have hm : ep.matchesReq { router.normalizeReq req with method := .get } = true := by
      rw [← ep.run_some_iff router.proxy, hget]; rfl
    obtain ⟨hauth, hv, hbody⟩ := hroutes ep hmem { router.normalizeReq req with method := .get }
      (.inr ⟨hhead, rfl⟩) hm
    have hreq := ep.run_requires_auth router.proxy _ hm hauth hv hbody
    rw [hget] at hreq
    cases hreq
    rfl

end EffectRouter

/-! ## Shared CSRF, anonymous CSRF, prefix stripping, and rate-limit policy soundness -/

section SharedPolicy

variable {U : Type}

/-- `checkCsrf` fails closed when `AuthScheme.origin` is unset for anonymous or cookie-authenticated
requests. -/
theorem checkCsrf_none_origin (scheme : Http.AuthScheme U) (ctx : Http.Ctx U) (h : scheme.origin = none)
    (hnotBearer : ctx.auth.all (·.viaCookie) = true) :
    scheme.checkCsrf ctx = false := by
  cases ha : ctx.auth with
  | none => simp [Http.AuthScheme.checkCsrf, ha, h]
  | some a =>
    simp only [ha, Option.all_some] at hnotBearer
    simp [Http.AuthScheme.checkCsrf, ha, hnotBearer, h]

/-- Non-cookie credentials (`viaCookie = false`, e.g. Bearer tokens) are not subject to browser
CSRF checks. -/
theorem checkCsrf_bearer (scheme : Http.AuthScheme U) (ctx : Http.Ctx U) {a : AuthenticatedAs U}
    (ha : ctx.auth = some a) (hbearer : a.viaCookie = false) :
    scheme.checkCsrf ctx = true := by
  simp [Http.AuthScheme.checkCsrf, ha, hbearer]

/-- `checkCsrf` fails closed for cookie-authenticated requests when `AuthScheme.keys` is unset. -/
theorem checkCsrf_cookie_none_keys (scheme : Http.AuthScheme U) (ctx : Http.Ctx U) {a : AuthenticatedAs U}
    (ha : ctx.auth = some a) (hcookie : a.viaCookie = true) (hk : scheme.keys = none) :
    scheme.checkCsrf ctx = false := by
  simp [Http.AuthScheme.checkCsrf, ha, hcookie, hk]

/-- `checkCsrf` fails closed for anonymous and cookie-authenticated requests when both `Origin`
and `Sec-Fetch-Site` headers are absent. -/
theorem checkCsrf_missing_origin_headers (scheme : Http.AuthScheme U) (ctx : Http.Ctx U)
    (hnotBearer : ctx.auth.all (·.viaCookie) = true)
    (ho : ctx.request.headerValues "origin" = [])
    (hs : ctx.request.headerValues "sec-fetch-site" = []) :
    scheme.checkCsrf ctx = false := by
  have hsame : ∀ origin, ctx.request.sameOrigin origin = false := fun origin => by
    simp [Request.sameOrigin, ho, hs]
  cases ha : ctx.auth with
  | none =>
    cases horg : scheme.origin <;> simp [Http.AuthScheme.checkCsrf, ha, horg, hsame]
  | some a =>
    simp only [ha, Option.all_some] at hnotBearer
    cases horg : scheme.origin <;> simp [Http.AuthScheme.checkCsrf, ha, hnotBearer, horg, hsame]

/-- `checkCsrf` fails closed for anonymous requests when `anonCsrf` is configured without signing
`keys`. -/
theorem checkCsrf_anon_none_keys (scheme : Http.AuthScheme U) (ctx : Http.Ctx U) {cfg : AnonCsrf.Config}
    (ha : ctx.auth = none) (hcfg : scheme.anonCsrf = some cfg) (hk : scheme.keys = none) :
    scheme.checkCsrf ctx = false := by
  simp [Http.AuthScheme.checkCsrf, ha, hcfg, hk]

/-- `checkCsrf` fails closed for anonymous requests when `anonCsrf` is configured and the request
lacks the anonymous CSRF cookie. -/
theorem checkCsrf_anon_missing_cookie (scheme : Http.AuthScheme U) (ctx : Http.Ctx U) {cfg : AnonCsrf.Config}
    (ha : ctx.auth = none) (hcfg : scheme.anonCsrf = some cfg)
    (hnoCookie : ctx.request.cookie? (AnonCsrf.cookieName cfg) = none) :
    scheme.checkCsrf ctx = false := by
  simp only [Http.AuthScheme.checkCsrf, ha, hcfg]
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

end SharedPolicy

end Lanes.Http.Effect
