/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Web.Http.Router
public import Lanes.Web.Http.RouteSound

/-!
Soundness theorems for `Lanes.Http.Effect.Router`:
- Lawful monad laws (`RouteEff.bind_pure`, `RouteEff.bind_assoc`) and `mapResponse_isPure`,
- Guard theorems (`guard_auth`, `guard_authz`, `guard_csrf`, `guard_maxBody`) lifted across
  mounted sub-routers (`decide_requires_auth`, `decide_enforces_csrf`, `decide_enforces_maxBody`,
  `decide_enforces_authz`),
- `methodNotAllowed_405` (`405` + `Allow` on unmatched method with matching path),
- `trailingSlash_redirect_308` (`308` redirect preserving query under `.redirect` policy),
- `ws_origin_fail_closed` (browser WebSocket upgrades with `.inherit` and unset origin fail closed),
- `WsCalls.admit_bounded`, `admit_full`, `admit_duplicate`, `complete_absent`, `expire_kept`,
  `expire_due` (a socket's correlated DB calls are bounded, refused when full, and dropped once
  expired),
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
  | offload op k ih => simp only [RouteEff.bind]; congr; funext r; exact ih r

theorem bind_assoc {α β γ : Type} (e : RouteEff Q Cmd Ext E α)
    (f : α → RouteEff Q Cmd Ext E β) (g : β → RouteEff Q Cmd Ext E γ) :
    (e.bind f).bind g = e.bind fun a => (f a).bind g := by
  induction e with
  | pure a => rfl
  | query q k ih => simp only [RouteEff.bind]; congr; funext r; exact ih r
  | liveQuery q t k ih => simp only [RouteEff.bind]; congr; funext r tok; exact ih r tok
  | txn c k ih => simp only [RouteEff.bind]; congr; funext r; exact ih r
  | offload op k ih => simp only [RouteEff.bind]; congr; funext r; exact ih r

theorem mapResponse_isPure (f : Response → Response)
    (e : RouteEff Q Cmd Ext E (RouteResult Q Cmd Ext E)) :
    (e.mapResponse f).isPure = e.isPure := by
  cases e <;> rfl

end RouteEff

/-- **CSWSH origin check fails closed**: a WebSocket endpoint with `origin = .inherit` and no
configured router origin always refuses upgrades before `onConnect` runs. -/
theorem ws_origin_fail_closed {S : Type} (ep : WsEndpoint Q Cmd S E) (req : Request)
    (hinh : ep.origin = .inherit) :
    ep.checkOrigin none req = false := by
  simp [WsEndpoint.checkOrigin, hinh, WebSocket.OriginPolicy.resolve]

namespace WsCalls

/-- A socket never has more than `gate.maxPending` calls in flight. -/
theorem admit_bounded (gate : GateConfig) (now_ms : Nat) (calls : WsCalls) (corrId : ReqId)
    (h : calls.inFlight.length ≤ gate.maxPending) :
    (WsCalls.admit gate now_ms calls corrId).2.inFlight.length ≤ gate.maxPending := by
  unfold WsCalls.admit
  split
  · exact h
  · next hc =>
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Nat.not_le] at hc
    simp only [List.length_cons]
    omega

/-- With `gate.maxPending` calls in flight, the next is refused and nothing changes. -/
theorem admit_full (gate : GateConfig) (now_ms : Nat) (calls : WsCalls) (corrId : ReqId)
    (h : gate.maxPending ≤ calls.inFlight.length) :
    WsCalls.admit gate now_ms calls corrId = (false, calls) := by
  simp [WsCalls.admit, h]

/-- A call under an id already in flight is refused and nothing changes. -/
theorem admit_duplicate (gate : GateConfig) (now_ms : Nat) (calls : WsCalls) (corrId : ReqId)
    (h : calls.has corrId = true) : WsCalls.admit gate now_ms calls corrId = (false, calls) := by
  simp [WsCalls.admit, h]

/-- An admitted call is in flight, due `gate.requestTimeout_ms` after it was admitted. -/
theorem admit_inFlight (gate : GateConfig) (now_ms : Nat) (calls : WsCalls) (corrId : ReqId)
    (h : (WsCalls.admit gate now_ms calls corrId).1 = true) :
    (WsCalls.admit gate now_ms calls corrId).2.inFlight
      = (corrId, now_ms + gate.requestTimeout_ms) :: calls.inFlight := by
  unfold WsCalls.admit at h ⊢
  split
  · simp_all
  · rfl

/-- The result of a call not in flight is dropped and nothing changes. -/
theorem complete_absent (calls : WsCalls) (corrId : ReqId) (h : calls.has corrId = false) :
    complete calls corrId = (false, calls) := by
  simp [complete, h]

/-- A call completes once: after its result is delivered it is in flight no more. -/
theorem complete_once (calls : WsCalls) (corrId : ReqId) :
    (complete calls corrId).2.has corrId = false := by
  unfold complete
  split
  · simp [has]
  · next h => simpa using h

/-- Expiry keeps exactly the calls whose deadline has not passed. -/
theorem expire_kept (now_ms : Nat) (calls : WsCalls) (e : ReqId × Nat) :
    e ∈ (expire now_ms calls).2.inFlight ↔ e ∈ calls.inFlight ∧ now_ms < e.2 := by
  simp [expire, List.partition_eq_filter_filter, Nat.not_le]

/-- Expiry names exactly the calls whose deadline has passed. -/
theorem expire_due (now_ms : Nat) (calls : WsCalls) (corrId : ReqId) :
    corrId ∈ (expire now_ms calls).1 ↔ ∃ due_ms, (corrId, due_ms) ∈ calls.inFlight ∧ due_ms ≤ now_ms := by
  simp [expire, List.partition_eq_filter_filter]

/-- Expiry never puts more calls in flight. -/
theorem expire_bounded (now_ms : Nat) (calls : WsCalls) :
    (expire now_ms calls).2.inFlight.length ≤ calls.inFlight.length := by
  simp only [expire, List.partition_eq_filter_filter]
  exact List.length_filter_le _ _

end WsCalls

namespace Router

/-- Every endpoint returned by `Router.findEndpoint` belongs to `router.endpoints` and
matched either `router.normalizeReq req` or its `HEAD → GET` fallback. -/
theorem findEndpoint_mem (router : Router Q Cmd Ext E) (req : Request)
    {ep : MountedEndpoint Q Cmd Ext E} {eff : RouteEff Q Cmd Ext E (RouteResult Q Cmd Ext E)}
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
  unfold Router.findEndpoint at h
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
      have hmhead : req.method = .head := by simpa [Router.normalizeReq] using hhead
      obtain ⟨hm, hr⟩ := ofFind { router.normalizeReq req with method := .get } h
      exact ⟨hm, .inr ⟨hmhead, hr⟩⟩
    · cases h

/-- **Universal route-property combinator (`Router.forall_routes`)**: if `P` holds on every
immediate `.pure (.response resp)`, is preserved by `RouteEff.mapResponse`, and holds on every
matched endpoint's effect across all mounted sub-routers, then `P (router.decide req)` holds. -/
theorem forall_routes (router : Router Q Cmd Ext E) (req : Request)
    (P : RouteEff Q Cmd Ext E (RouteResult Q Cmd Ext E) → Prop)
    (hpure : ∀ resp, P (.pure (.response resp)))
    (hmap : ∀ f e, P e → P (e.mapResponse f))
    (hroutes : ∀ ep ∈ router.endpoints, ∀ eff,
      (ep.run router.proxy (router.normalizeReq req) = some eff ∨
        (req.method = .head ∧
          ep.run router.proxy { router.normalizeReq req with method := .get } = some eff)) →
      P eff) :
    P (router.decide req) := by
  unfold Router.decide Router.route
  dsimp only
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
              if allowed.isEmpty then .pure (.response (router.notFound req))
              else .pure (.response (router.onMethodNotAllowed allowed req))) := by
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
(within `maxBodyBytes`), `router.decide req` returns `.pure (.response ...)` without touching DB,
crypto, HTTP, WebSockets, or extension effects. -/
theorem decide_requires_auth (router : Router Q Cmd Ext E) (req : Request)
    {ep : MountedEndpoint Q Cmd Ext E} {eff : RouteEff Q Cmd Ext E (RouteResult Q Cmd Ext E)}
    (hf : router.findEndpoint req = some (ep, eff))
    (hdirect : ep.run router.proxy (router.normalizeReq req) = some eff)
    (hauth : ep.policy.auth = .required)
    (hv : ep.verifyOk (router.normalizeReq req) = false)
    (hbody : ∀ limit, ep.policy.maxBodyBytes = some limit → req.body.size ≤ limit)
    (hnotPre : router.cors.bind (·.preflight? req) = none := by rfl)
    (hnotRedir : router.trailingSlash.redirectTarget? req = none := by rfl)
    (hnotSubPre : router.subPreflight? req = none := by rfl) :
    router.decide req =
      .pure (.response (Cors.applyOpt router.cors req (ep.postProcess (router.normalizeReq req)
        (ep.onUnauthenticated (router.normalizeReq req))))) := by
  have hm : ep.matchesReq (router.normalizeReq req) = true := by
    rw [← ep.run_some_iff router.proxy, hdirect]; rfl
  have hreq := ep.run_requires_auth router.proxy (router.normalizeReq req) hm hauth hv hbody
  rw [hdirect] at hreq
  cases hreq
  simp only [Router.decide, Router.route, hnotPre, hnotRedir, hnotSubPre, hf]
  cases router.cors <;> rfl

/-- **CSRF enforcement across all mounted sub-routers**: a mutating request failing CSRF on a
matched mounted endpoint immediately returns `.pure (.response (onForbidden))`. -/
theorem decide_enforces_csrf (router : Router Q Cmd Ext E) (req : Request)
    {ep : MountedEndpoint Q Cmd Ext E} {eff : RouteEff Q Cmd Ext E (RouteResult Q Cmd Ext E)}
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
      .pure (.response (Cors.applyOpt router.cors req (ep.postProcess (router.normalizeReq req)
        (ep.onForbidden (router.normalizeReq req))))) := by
  have hm : ep.matchesReq (router.normalizeReq req) = true := by
    rw [← ep.run_some_iff router.proxy, hdirect]; rfl
  have hreq := ep.run_enforces_csrf router.proxy (router.normalizeReq req) hm hcsrf hmut hfail
    hbody hauth
  rw [hdirect] at hreq
  cases hreq
  simp only [Router.decide, Router.route, hnotPre, hnotRedir, hnotSubPre, hf]
  cases router.cors <;> rfl

/-- **Body-limit enforcement across all mounted sub-routers**: an oversized request on a matched
mounted endpoint immediately returns `.pure (.response (onTooLarge))` (`413`). -/
theorem decide_enforces_maxBody (router : Router Q Cmd Ext E) (req : Request)
    {ep : MountedEndpoint Q Cmd Ext E} {eff : RouteEff Q Cmd Ext E (RouteResult Q Cmd Ext E)} {limit : Nat}
    (hf : router.findEndpoint req = some (ep, eff))
    (hdirect : ep.run router.proxy (router.normalizeReq req) = some eff)
    (hlim : ep.policy.maxBodyBytes = some limit)
    (hbig : limit < req.body.size)
    (hnotPre : router.cors.bind (·.preflight? req) = none := by rfl)
    (hnotRedir : router.trailingSlash.redirectTarget? req = none := by rfl)
    (hnotSubPre : router.subPreflight? req = none := by rfl) :
    router.decide req =
      .pure (.response (Cors.applyOpt router.cors req (ep.postProcess (router.normalizeReq req)
        (ep.onTooLarge (router.normalizeReq req))))) := by
  have hm : ep.matchesReq (router.normalizeReq req) = true := by
    rw [← ep.run_some_iff router.proxy, hdirect]; rfl
  have hreq := ep.run_maxBody router.proxy (router.normalizeReq req) limit hm hlim hbig
  rw [hdirect] at hreq
  cases hreq
  simp only [Router.decide, Router.route, hnotPre, hnotRedir, hnotSubPre, hf]
  cases router.cors <;> rfl

/-- **AuthZ enforcement across all mounted sub-routers**: when a verified user lacks the required
role (`authzOk = false` with pure `hasCheckDb = false`), `router.decide req` immediately returns
`.pure (.response (onForbidden))`. -/
theorem decide_enforces_authz (router : Router Q Cmd Ext E) (req : Request)
    {ep : MountedEndpoint Q Cmd Ext E} {eff : RouteEff Q Cmd Ext E (RouteResult Q Cmd Ext E)}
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
      .pure (.response (Cors.applyOpt router.cors req (ep.postProcess (router.normalizeReq req)
        (ep.onForbidden (router.normalizeReq req))))) := by
  have hm : ep.matchesReq (router.normalizeReq req) = true := by
    rw [← ep.run_some_iff router.proxy, hdirect]; rfl
  have hreq := ep.run_enforces_authz router.proxy (router.normalizeReq req) hm hdb hv hdeny hbody hcsrf
  rw [hdirect] at hreq
  cases hreq
  simp only [Router.decide, Router.route, hnotPre, hnotRedir, hnotSubPre, hf]
  cases router.cors <;> rfl

/-- **`405 Method Not Allowed` theorem**: whenever no endpoint matches `req`'s method+path (and
no CORS preflight or trailing-slash redirect applies), if at least one mounted endpoint matches
the path under another method, `router.decide req` returns `onMethodNotAllowed` with `Allow`. -/
theorem methodNotAllowed_405 (router : Router Q Cmd Ext E) (req : Request)
    (hnone : router.findEndpoint req = none)
    (hallowed : (router.allowedMethods req.path).isEmpty = false)
    (hnotPre : router.cors.bind (·.preflight? req) = none := by rfl)
    (hnotRedir : router.trailingSlash.redirectTarget? req = none := by rfl)
    (hnotSubPre : router.subPreflight? req = none := by rfl) :
    router.decide req =
      .pure (.response (Cors.applyOpt router.cors req
        (router.onMethodNotAllowed (router.allowedMethods req.path) req))) := by
  simp only [Router.decide, Router.route, hnotPre, hnotRedir, hnotSubPre, hnone, hallowed,
    Bool.false_eq_true, ↓reduceIte]
  cases router.cors <;> rfl

/-- **Trailing-slash redirect theorem**: under `trailingSlash = .redirect`, any non-preflight
request whose path has a trailing slash immediately receives `308` to the canonical target. -/
theorem trailingSlash_redirect_308 (router : Router Q Cmd Ext E) (req : Request)
    {target : String} (hredir : router.trailingSlash.redirectTarget? req = some target)
    (hnotPre : router.cors.bind (·.preflight? req) = none := by rfl) :
    router.decide req = .pure (.response (Cors.applyOpt router.cors req (Response.redirect target 308))) := by
  simp [Router.decide, Router.route, hnotPre, hredir]

/-- **Derived `forall_routes` combinator for anonymous-request isolation**: if every endpoint
capable of matching `req` (directly or via `HEAD → GET`) requires auth, rejects `req`'s
credentials, and accepts `req`'s body size, then `(router.decide req).isPure = true` (zero
DB/crypto/HTTP/streaming/WS/extension effects). -/
theorem forall_routes_auth_pure (router : Router Q Cmd Ext E) (req : Request)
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

/-- **Protected-route isolation (`Router.forall_protected_routes`)**: if every endpoint matching
`req` (directly or via `HEAD → GET`) requires auth and rejects `req`'s credentials, then
`(router.decide req).isPure = true` (zero DB/crypto/HTTP/WS/extension effects), regardless of
request body size (oversized bodies are already rejected with `413` before auth). -/
theorem forall_protected_routes (router : Router Q Cmd Ext E) (req : Request)
    (hroutes : ∀ ep ∈ router.endpoints, ∀ r,
      (r = router.normalizeReq req ∨ (req.method = .head ∧ r = { router.normalizeReq req with method := .get })) →
      ep.matchesReq r = true →
      ep.policy.auth = .required ∧ ep.verifyOk r = false) :
    (router.decide req).isPure = true := by
  refine forall_routes router req (fun e => e.isPure = true) (fun _ => rfl)
    (fun f e h => by rw [RouteEff.mapResponse_isPure]; exact h) ?_
  intro ep hmem eff hrun
  have hstep : ∀ r, (r = router.normalizeReq req ∨
      (req.method = .head ∧ r = { router.normalizeReq req with method := .get })) →
      ep.run router.proxy r = some eff → eff.isPure = true := by
    intro r hr hrun'
    have hm : ep.matchesReq r = true := by
      rw [← ep.run_some_iff router.proxy, hrun']; rfl
    obtain ⟨hauth, hv⟩ := hroutes ep hmem r hr hm
    cases hlim : ep.policy.maxBodyBytes with
    | none =>
      have hreq := ep.run_requires_auth router.proxy r hm hauth hv (fun _ h => by simp [hlim] at h)
      rw [hrun'] at hreq; cases hreq; rfl
    | some limit =>
      by_cases hbig : limit < r.body.size
      · have hreq := ep.run_maxBody router.proxy r limit hm hlim hbig
        rw [hrun'] at hreq; cases hreq; rfl
      · have hreq := ep.run_requires_auth router.proxy r hm hauth hv
          (fun _ h => by rw [hlim, Option.some.injEq] at h; subst h; exact Nat.le_of_not_lt hbig)
        rw [hrun'] at hreq; cases hreq; rfl
  rcases hrun with hdirect | ⟨hhead, hget⟩
  · exact hstep (router.normalizeReq req) (.inl rfl) hdirect
  · exact hstep { router.normalizeReq req with method := .get } (.inr ⟨hhead, rfl⟩) hget

/-- **Mutating-route CSRF enforcement (`Router.forall_mutating_routes`)**: for any mutating
request (`req.method.isMutating = true`), if every endpoint matching `router.normalizeReq req`
either requires auth and rejects `req`'s credentials, or enforces CSRF (`policy.csrf = true`)
and fails `csrfOk`, then `(router.decide req).isPure = true` (zero DB/crypto/HTTP/WS/extension
effects), regardless of body size or auth status. -/
theorem forall_mutating_routes (router : Router Q Cmd Ext E) (req : Request)
    (hmut : req.method.isMutating = true)
    (hroutes : ∀ ep ∈ router.endpoints,
      ep.matchesReq (router.normalizeReq req) = true →
      (ep.policy.auth = .required ∧ ep.verifyOk (router.normalizeReq req) = false) ∨
      (ep.policy.csrf = true ∧ ep.csrfOk (router.normalizeReq req) = false)) :
    (router.decide req).isPure = true := by
  refine forall_routes router req (fun e => e.isPure = true) (fun _ => rfl)
    (fun f e h => by rw [RouteEff.mapResponse_isPure]; exact h) ?_
  intro ep hmem eff hrun
  have hdirect : ep.run router.proxy (router.normalizeReq req) = some eff := by
    rcases hrun with hd | ⟨hhead, _⟩
    · exact hd
    · simp [hhead, Method.isMutating] at hmut
  let r := router.normalizeReq req
  have hrmut : r.method.isMutating = true := by
    simpa [r, Router.normalizeReq, TrailingSlashPolicy.normalize] using hmut
  have hm : ep.matchesReq r = true := by
    rw [← ep.run_some_iff router.proxy, hdirect]; rfl
  have hbodyOrPure : (∀ limit, ep.policy.maxBodyBytes = some limit → r.body.size ≤ limit) ∨
      eff.isPure = true := by
    cases hlim : ep.policy.maxBodyBytes with
    | none => exact .inl fun _ h => by simp at h
    | some limit =>
      by_cases hbig : limit < r.body.size
      · have hreq := ep.run_maxBody router.proxy r limit hm hlim hbig
        rw [hdirect] at hreq; cases hreq; exact .inr rfl
      · exact .inl fun _ h => by
          cases h; exact Nat.le_of_not_lt hbig
  rcases hbodyOrPure with hbody | hpure
  · rcases hroutes ep hmem hm with ⟨hauth, hv⟩ | ⟨hcsrf, hfail⟩
    · have hreq := ep.run_requires_auth router.proxy r hm hauth hv hbody
      rw [hdirect] at hreq; cases hreq; rfl
    · by_cases hneed : ep.policy.auth = .required ∧ ep.verifyOk r = false
      · have hreq := ep.run_requires_auth router.proxy r hm hneed.1 hneed.2 hbody
        rw [hdirect] at hreq; cases hreq; rfl
      · have hauth : ep.policy.auth = .required → ep.verifyOk r = true := fun ha => by
          cases hv : ep.verifyOk r with
          | true => rfl
          | false => exact absurd ⟨ha, hv⟩ hneed
        have hreq := ep.run_enforces_csrf router.proxy r hm hcsrf hrmut hfail hbody hauth
        rw [hdirect] at hreq; cases hreq; rfl
  · exact hpure

end Router

/-! ## Shared CSRF, anonymous CSRF, prefix stripping, and rate-limit policy soundness -/

section SharedPolicy

variable {U : Type}

/-- `defaultCheckCsrf` fails closed when `origin` is unset for anonymous or cookie-authenticated
requests. -/
theorem defaultCheckCsrf_none_origin (keys : Option Auth.Keys) (anonCsrf : Option AnonCsrf.Config)
    (csrfField csrfHeader : String) (req : Request) (auth : Option (AuthenticatedAs U))
    (hnotBearer : auth.all (·.viaCookie) = true) :
    defaultCheckCsrf keys none anonCsrf csrfField csrfHeader req auth = false := by
  cases auth with
  | none => simp [defaultCheckCsrf]
  | some a =>
    simp only [Option.all_some] at hnotBearer
    simp [defaultCheckCsrf, hnotBearer]

/-- Non-cookie credentials (`viaCookie = false`, e.g. Bearer tokens) are not subject to browser
CSRF checks. -/
theorem defaultCheckCsrf_bearer (keys : Option Auth.Keys) (origin : Option String)
    (anonCsrf : Option AnonCsrf.Config) (csrfField csrfHeader : String) (req : Request)
    {a : AuthenticatedAs U} (hbearer : a.viaCookie = false) :
    defaultCheckCsrf keys origin anonCsrf csrfField csrfHeader req (some a) = true := by
  simp [defaultCheckCsrf, hbearer]

/-- `defaultCheckCsrf` fails closed for cookie-authenticated requests when `keys` is unset. -/
theorem defaultCheckCsrf_cookie_none_keys (origin : Option String)
    (anonCsrf : Option AnonCsrf.Config) (csrfField csrfHeader : String) (req : Request)
    {a : AuthenticatedAs U} (hcookie : a.viaCookie = true) :
    defaultCheckCsrf none origin anonCsrf csrfField csrfHeader req (some a) = false := by
  simp [defaultCheckCsrf, hcookie]

/-- `defaultCheckCsrf` fails closed for anonymous and cookie-authenticated requests when both
`Origin` and `Sec-Fetch-Site` headers are absent. -/
theorem defaultCheckCsrf_missing_origin_headers (keys : Option Auth.Keys) (origin : Option String)
    (anonCsrf : Option AnonCsrf.Config) (csrfField csrfHeader : String) (req : Request)
    (auth : Option (AuthenticatedAs U)) (hnotBearer : auth.all (·.viaCookie) = true)
    (ho : req.headerValues "origin" = []) (hs : req.headerValues "sec-fetch-site" = []) :
    defaultCheckCsrf keys origin anonCsrf csrfField csrfHeader req auth = false := by
  have hsame : ∀ o, req.sameOrigin o = false := fun o => by
    simp [Request.sameOrigin, ho, hs]
  cases auth with
  | none => cases origin <;> simp [defaultCheckCsrf, hsame]
  | some a =>
    simp only [Option.all_some] at hnotBearer
    cases origin <;> simp [defaultCheckCsrf, hnotBearer, hsame]

/-- `defaultCheckCsrf` fails closed for anonymous requests when `anonCsrf` is configured without
signing `keys`. -/
theorem defaultCheckCsrf_anon_none_keys (origin : Option String) (cfg : AnonCsrf.Config)
    (csrfField csrfHeader : String) (req : Request) :
    defaultCheckCsrf (U := U) none origin (some cfg) csrfField csrfHeader req none = false := by
  simp [defaultCheckCsrf]

/-- `defaultCheckCsrf` fails closed for anonymous requests when `anonCsrf` is configured and the
request lacks the anonymous CSRF cookie. -/
theorem defaultCheckCsrf_anon_missing_cookie (keys : Option Auth.Keys) (origin : Option String)
    (cfg : AnonCsrf.Config) (csrfField csrfHeader : String) (req : Request)
    (hnoCookie : req.cookie? (AnonCsrf.cookieName cfg) = none) :
    defaultCheckCsrf (U := U) keys origin (some cfg) csrfField csrfHeader req none = false := by
  simp only [defaultCheckCsrf]
  cases keys with
  | none => simp
  | some keys =>
    simp only
    cases hsup : (req.header? csrfHeader.toLower).orElse (fun _ => req.field? csrfField) with
    | none => simp
    | some tok => simp [AnonCsrf.verify, hnoCookie]

section Scheme

variable (scheme : AuthScheme Q U) (req : Request)

/-- A scheme without `customCheckCsrf` checks CSRF with `defaultCheckCsrf` over its own fields. -/
theorem AuthScheme.checkCsrf_eq_default (hc : scheme.customCheckCsrf = none)
    (auth : Option (AuthenticatedAs U)) :
    scheme.checkCsrf req auth = defaultCheckCsrf scheme.keys scheme.origin scheme.anonCsrf
      scheme.csrfField scheme.csrfHeader req auth := by
  simp [AuthScheme.checkCsrf, hc]

/-- `checkCsrf` fails closed when `AuthScheme.origin` is unset for anonymous or cookie-authenticated
requests. -/
theorem checkCsrf_none_origin (hc : scheme.customCheckCsrf = none) (h : scheme.origin = none)
    (auth : Option (AuthenticatedAs U)) (hnotBearer : auth.all (·.viaCookie) = true) :
    scheme.checkCsrf req auth = false := by
  rw [scheme.checkCsrf_eq_default req hc, h]
  exact defaultCheckCsrf_none_origin _ _ _ _ _ _ hnotBearer

/-- Non-cookie credentials (`viaCookie = false`, e.g. Bearer tokens) are not subject to browser
CSRF checks. -/
theorem checkCsrf_bearer (hc : scheme.customCheckCsrf = none) {a : AuthenticatedAs U}
    (hbearer : a.viaCookie = false) : scheme.checkCsrf req (some a) = true := by
  rw [scheme.checkCsrf_eq_default req hc]
  exact defaultCheckCsrf_bearer _ _ _ _ _ _ hbearer

/-- `checkCsrf` fails closed for cookie-authenticated requests when `AuthScheme.keys` is unset. -/
theorem checkCsrf_cookie_none_keys (hc : scheme.customCheckCsrf = none) {a : AuthenticatedAs U}
    (hcookie : a.viaCookie = true) (hk : scheme.keys = none) :
    scheme.checkCsrf req (some a) = false := by
  rw [scheme.checkCsrf_eq_default req hc, hk]
  exact defaultCheckCsrf_cookie_none_keys _ _ _ _ _ hcookie

/-- `checkCsrf` fails closed for anonymous and cookie-authenticated requests when both `Origin`
and `Sec-Fetch-Site` headers are absent. -/
theorem checkCsrf_missing_origin_headers (hc : scheme.customCheckCsrf = none)
    (auth : Option (AuthenticatedAs U)) (hnotBearer : auth.all (·.viaCookie) = true)
    (ho : req.headerValues "origin" = []) (hs : req.headerValues "sec-fetch-site" = []) :
    scheme.checkCsrf req auth = false := by
  rw [scheme.checkCsrf_eq_default req hc]
  exact defaultCheckCsrf_missing_origin_headers _ _ _ _ _ _ _ hnotBearer ho hs

/-- `checkCsrf` fails closed for anonymous requests when `anonCsrf` is configured without signing
`keys`. -/
theorem checkCsrf_anon_none_keys (hc : scheme.customCheckCsrf = none) {cfg : AnonCsrf.Config}
    (hcfg : scheme.anonCsrf = some cfg) (hk : scheme.keys = none) :
    scheme.checkCsrf req none = false := by
  rw [scheme.checkCsrf_eq_default req hc, hcfg, hk]
  exact defaultCheckCsrf_anon_none_keys _ _ _ _ _

/-- `checkCsrf` fails closed for anonymous requests when `anonCsrf` is configured and the request
lacks the anonymous CSRF cookie. -/
theorem checkCsrf_anon_missing_cookie (hc : scheme.customCheckCsrf = none) {cfg : AnonCsrf.Config}
    (hcfg : scheme.anonCsrf = some cfg)
    (hnoCookie : req.cookie? (AnonCsrf.cookieName cfg) = none) :
    scheme.checkCsrf req none = false := by
  rw [scheme.checkCsrf_eq_default req hc, hcfg]
  exact defaultCheckCsrf_anon_missing_cookie _ _ _ _ _ _ hnoCookie

end Scheme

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
