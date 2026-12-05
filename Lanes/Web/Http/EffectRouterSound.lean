/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Web.Http.EffectRouter
public import Lanes.Web.Http.RouterSound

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

universe u

variable {Q : Type → Type u} {Cmd : Type → Type} {Ext : Type → Type}

namespace RouteEff

theorem bind_pure {α : Type} (e : RouteEffEx Q Cmd Ext α) : e.bind RouteEffEx.pure = e := by
  induction e with
  | pure a => rfl
  | query q k ih => simp only [RouteEffEx.bind]; congr; funext r; exact ih r
  | liveQuery q t k ih => simp only [RouteEffEx.bind]; congr; funext r tok; exact ih r tok
  | txn c k ih => simp only [RouteEffEx.bind]; congr; funext r; exact ih r
  | hashPassword pw k ih => simp only [RouteEffEx.bind]; congr; funext h; exact ih h
  | verifyPassword pw h k ih => simp only [RouteEffEx.bind]; congr; funext ok; exact ih ok
  | randomBytes n k ih => simp only [RouteEffEx.bind]; congr; funext b; exact ih b
  | httpCall req k ih => simp only [RouteEffEx.bind]; congr; funext r; exact ih r
  | stream s hs cs k ih => simp only [RouteEffEx.bind]; congr; funext r; exact ih r
  | streamPull s hs src k ih => simp only [RouteEffEx.bind]; congr; funext r; exact ih r
  | ws h k ih => simp only [RouteEffEx.bind]; congr; funext r; exact ih r
  | ext op k ih => simp only [RouteEffEx.bind]; congr; funext r; exact ih r

theorem bind_assoc {α β γ : Type} (e : RouteEffEx Q Cmd Ext α)
    (f : α → RouteEffEx Q Cmd Ext β) (g : β → RouteEffEx Q Cmd Ext γ) :
    (e.bind f).bind g = e.bind fun a => (f a).bind g := by
  induction e with
  | pure a => rfl
  | query q k ih => simp only [RouteEffEx.bind]; congr; funext r; exact ih r
  | liveQuery q t k ih => simp only [RouteEffEx.bind]; congr; funext r tok; exact ih r tok
  | txn c k ih => simp only [RouteEffEx.bind]; congr; funext r; exact ih r
  | hashPassword pw k ih => simp only [RouteEffEx.bind]; congr; funext h; exact ih h
  | verifyPassword pw h k ih => simp only [RouteEffEx.bind]; congr; funext ok; exact ih ok
  | randomBytes n k ih => simp only [RouteEffEx.bind]; congr; funext b; exact ih b
  | httpCall req k ih => simp only [RouteEffEx.bind]; congr; funext r; exact ih r
  | stream s hs cs k ih => simp only [RouteEffEx.bind]; congr; funext r; exact ih r
  | streamPull s hs src k ih => simp only [RouteEffEx.bind]; congr; funext r; exact ih r
  | ws h k ih => simp only [RouteEffEx.bind]; congr; funext r; exact ih r
  | ext op k ih => simp only [RouteEffEx.bind]; congr; funext r; exact ih r

theorem mapResponse_isPure (f : Response → Response) (e : RouteEffEx Q Cmd Ext Response) :
    (e.mapResponse f).isPure = e.isPure := by
  cases e <;> rfl

end RouteEff

/-- **CSWSH origin check fails closed**: a WebSocket endpoint with `origin = .inherit` and no
configured router origin always refuses upgrades before `onConnect` runs. -/
theorem ws_origin_fail_closed {S : Type} (ep : WsEndpoint Q Cmd S) (req : Request)
    (hinh : ep.origin = .inherit) :
    ep.checkOrigin none req = false := by
  simp [WsEndpoint.checkOrigin, hinh, WebSocket.OriginPolicy.resolve]

namespace EffectRouter

/-- Every endpoint returned by `EffectRouterEx.findEndpoint` belongs to `router.endpoints` and
matched either `router.normalizeReq req` or its `HEAD → GET` fallback. -/
theorem findEndpoint_mem (router : EffectRouterEx Q Cmd Ext) (req : Request)
    {ep : MountedEndpointEx Q Cmd Ext} {eff : RouteEffEx Q Cmd Ext Response}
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
  unfold EffectRouterEx.findEndpoint at h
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
      have hmhead : req.method = .head := by simpa [EffectRouterEx.normalizeReq] using hhead
      obtain ⟨hm, hr⟩ := ofFind { router.normalizeReq req with method := .get } h
      exact ⟨hm, .inr ⟨hmhead, hr⟩⟩
    · cases h

/-- **Universal route-property combinator (`EffectRouter.forall_routes`)**: if `P` holds on every
immediate `.pure` response, is preserved by `RouteEffEx.mapResponse`, and holds on every matched
endpoint's effect across all mounted sub-routers, then `P (router.decide req)` holds. -/
theorem forall_routes (router : EffectRouterEx Q Cmd Ext) (req : Request)
    (P : RouteEffEx Q Cmd Ext Response → Prop)
    (hpure : ∀ resp, P (.pure resp))
    (hmap : ∀ f e, P e → P (e.mapResponse f))
    (hroutes : ∀ ep ∈ router.endpoints, ∀ eff,
      (ep.run router.proxy (router.normalizeReq req) = some eff ∨
        (req.method = .head ∧
          ep.run router.proxy { router.normalizeReq req with method := .get } = some eff)) →
      P eff) :
    P (router.decide req) := by
  unfold EffectRouterEx.decide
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
theorem decide_requires_auth (router : EffectRouterEx Q Cmd Ext) (req : Request)
    {ep : MountedEndpointEx Q Cmd Ext} {eff : RouteEffEx Q Cmd Ext Response}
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
  simp only [EffectRouterEx.decide, hnotPre, hnotRedir, hnotSubPre, hf]
  cases router.cors <;> rfl

/-- **CSRF enforcement across all mounted sub-routers**: a mutating request failing CSRF on a
matched mounted endpoint immediately returns `.pure (onForbidden)`. -/
theorem decide_enforces_csrf (router : EffectRouterEx Q Cmd Ext) (req : Request)
    {ep : MountedEndpointEx Q Cmd Ext} {eff : RouteEffEx Q Cmd Ext Response}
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
  simp only [EffectRouterEx.decide, hnotPre, hnotRedir, hnotSubPre, hf]
  cases router.cors <;> rfl

/-- **Body-limit enforcement across all mounted sub-routers**: an oversized request on a matched
mounted endpoint immediately returns `.pure (onTooLarge)` (`413`). -/
theorem decide_enforces_maxBody (router : EffectRouterEx Q Cmd Ext) (req : Request)
    {ep : MountedEndpointEx Q Cmd Ext} {eff : RouteEffEx Q Cmd Ext Response} {limit : Nat}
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
  simp only [EffectRouterEx.decide, hnotPre, hnotRedir, hnotSubPre, hf]
  cases router.cors <;> rfl

/-- **AuthZ enforcement across all mounted sub-routers**: when a verified user lacks the required
role (`authzOk = false` with pure `hasCheckDb = false`), `router.decide req` immediately returns
`.pure (onForbidden)`. -/
theorem decide_enforces_authz (router : EffectRouterEx Q Cmd Ext) (req : Request)
    {ep : MountedEndpointEx Q Cmd Ext} {eff : RouteEffEx Q Cmd Ext Response}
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
  simp only [EffectRouterEx.decide, hnotPre, hnotRedir, hnotSubPre, hf]
  cases router.cors <;> rfl

/-- **`405 Method Not Allowed` theorem**: whenever no endpoint matches `req`'s method+path (and
no CORS preflight or trailing-slash redirect applies), if at least one mounted endpoint matches
the path under another method, `router.decide req` returns `onMethodNotAllowed` with `Allow`. -/
theorem methodNotAllowed_405 (router : EffectRouterEx Q Cmd Ext) (req : Request)
    (hnone : router.findEndpoint req = none)
    (hallowed : (router.allowedMethods req.path).isEmpty = false)
    (hnotPre : router.cors.bind (·.preflight? req) = none := by rfl)
    (hnotRedir : router.trailingSlash.redirectTarget? req = none := by rfl)
    (hnotSubPre : router.subPreflight? req = none := by rfl) :
    router.decide req =
      .pure (Cors.applyOpt router.cors req
        (router.onMethodNotAllowed (router.allowedMethods req.path) req)) := by
  simp only [EffectRouterEx.decide, hnotPre, hnotRedir, hnotSubPre, hnone, hallowed,
    Bool.false_eq_true, ↓reduceIte]
  cases router.cors <;> rfl

/-- **Trailing-slash redirect theorem**: under `trailingSlash = .redirect`, any non-preflight
request whose path has a trailing slash immediately receives `308` to the canonical target. -/
theorem trailingSlash_redirect_308 (router : EffectRouterEx Q Cmd Ext) (req : Request)
    {target : String} (hredir : router.trailingSlash.redirectTarget? req = some target)
    (hnotPre : router.cors.bind (·.preflight? req) = none := by rfl) :
    router.decide req = .pure (Cors.applyOpt router.cors req (Response.redirect target 308)) := by
  simp [EffectRouterEx.decide, hnotPre, hredir]

/-- **Derived `forall_routes` combinator for anonymous-request isolation**: if every endpoint
capable of matching `req` (directly or via `HEAD → GET`) requires auth, rejects `req`'s
credentials, and accepts `req`'s body size, then `(router.decide req).isPure = true` (zero
DB/crypto/HTTP/streaming/WS/extension effects). -/
theorem forall_routes_auth_pure (router : EffectRouterEx Q Cmd Ext) (req : Request)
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

end Lanes.Http.Effect
