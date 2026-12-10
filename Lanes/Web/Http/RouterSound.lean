/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Web.Http.Router
public import Lanes.Web.Http.RouteSound

/-!
Soundness theorems for `Lanes.Http.Router`:
- `RouteProgram.mapResponse_isDone`,
- Guard theorems (`guard_auth`, `guard_authz`, `guard_csrf`, `guard_maxBody`) lifted across
  mounted sub-routers (`decide_requires_auth`, `decide_enforces_csrf`, `decide_enforces_maxBody`,
  `decide_enforces_authz`),
- `methodNotAllowed_405` (`405` + `Allow` on unmatched method with matching path),
- `trailingSlash_redirect_308` (`308` redirect preserving query under `.redirect` policy),
- `forall_routes` and `forall_routes_auth_pure` proof combinators eliminating positional `rcases`.
-/

@[expose] public section

namespace Lanes.Http

universe v

variable {S E : Type} [Db.Tables S] {Cmd : Type → Type v} {C A : Type}

namespace RouteProgram

theorem mapResponse_isDone (f : Response → Response)
    (e : RouteProgram.Of S E Cmd C A (RouteResult C A)) :
    (e.mapResponse f).isDone = e.isDone := by
  cases e <;> rfl

end RouteProgram

namespace Router

/-- `Router.prepareRequest` leaves `method`, `path`, `query`, and `arrived_ms` intact on `GET`
requests (never promoting a `GET` request to a mutating method). -/
theorem prepareRequest_get (req : Request) (hm : req.method = .get) :
    (Router.prepareRequest req).method = .get ∧
      (Router.prepareRequest req).path = req.path ∧
      (Router.prepareRequest req).query = req.query ∧
      (Router.prepareRequest req).arrived_ms = req.arrived_ms := by
  have hmp : ∀ r : Request,
      (r.parseMultipart).method = r.method ∧
        (r.parseMultipart).path = r.path ∧
        (r.parseMultipart).query = r.query ∧
        (r.parseMultipart).arrived_ms = r.arrived_ms := fun r => by
    unfold Request.parseMultipart
    cases r.parsedMultipart with
    | some _ => exact ⟨rfl, rfl, rfl, rfl⟩
    | none =>
      dsimp only
      cases r.boundary? with
      | none => exact ⟨rfl, rfl, rfl, rfl⟩
      | some b =>
        dsimp only
        cases Multipart.parse {} b r.body with
        | ok ps => exact ⟨rfl, rfl, rfl, rfl⟩
        | error _ => exact ⟨rfl, rfl, rfl, rfl⟩
  obtain ⟨hm1, hp1, hq1, ha1⟩ := hmp (Router.lowercaseHeaders req)
  have hm' : ((Router.lowercaseHeaders req).parseMultipart).method = .get := by
    rw [hm1]; exact hm
  have hov : Form.overrideMethod ((Router.lowercaseHeaders req).parseMultipart) = .get := by
    rw [Form.overrideMethod_nonPost (by rw [hm']; decide), hm']
  exact ⟨hov, hp1, hq1, ha1⟩

/-- When no CORS preflight or trailing-slash redirect applies and `router.findEndpoint req` matches
`(ep, prog)`, `router.decide req` runs `prog` wrapped in `router.cors` (if any). -/
theorem decide_of_findEndpoint (router : Router S E Cmd C A) (req : Request)
    {ep : MountedEndpoint S E Cmd C A} {prog : RouteProgram.Of S E Cmd C A (RouteResult C A)}
    (hf : router.findEndpoint req = some (ep, prog))
    (hnotPre : router.cors.bind (·.preflight? req) = none := by rfl)
    (hnotRedir : router.trailingSlash.redirectTarget? req = none := by rfl)
    (hnotSubPre : router.subPreflight? req = none := by rfl) :
    router.decide req =
      match router.cors with
      | none => prog
      | some cfg => prog.mapResponse (cfg.apply req) := by
  simp only [Router.decide, Router.route, hnotPre, hnotRedir, hnotSubPre, hf]
  cases router.cors <;> rfl

/-- Every endpoint returned by `Router.findEndpoint` belongs to `router.endpoints` and
matched either `router.normalizeReq req` or its `HEAD → GET` fallback on an `allowHead` endpoint. -/
theorem findEndpoint_mem (router : Router S E Cmd C A) (req : Request)
    {ep : MountedEndpoint S E Cmd C A} {eff : RouteProgram.Of S E Cmd C A (RouteResult C A)}
    (h : router.findEndpoint req = some (ep, eff)) :
    ep ∈ router.endpoints ∧
      (ep.run router.proxy (router.normalizeReq req) = some eff ∨
        (req.method = .head ∧
          ep.run router.proxy { router.normalizeReq req with method := .get } = some eff)) := by
  unfold Router.findEndpoint at h
  cases hf : router.endpoints.findSome? fun e => (e.run router.proxy (router.normalizeReq req)).map (e, ·) with
  | some hit =>
    simp only [hf, Option.some.injEq] at h
    subst h
    rw [List.findSome?_eq_some_iff] at hf
    obtain ⟨_, ep', _, hsplit, hmap, _⟩ := hf
    simp only [Option.map_eq_some_iff] at hmap
    obtain ⟨eff', hrun, heq⟩ := hmap
    cases heq
    exact ⟨hsplit ▸ List.mem_append_right _ List.mem_cons_self, .inl hrun⟩
  | none =>
    simp only [hf] at h
    split at h
    · rename_i hhead
      have hmhead : req.method = .head := by simpa [Router.normalizeReq] using hhead
      rw [List.findSome?_eq_some_iff] at h
      obtain ⟨_, ep', _, hsplit, hmap, _⟩ := h
      split at hmap
      · simp only [Option.map_eq_some_iff] at hmap
        obtain ⟨eff', hrun, heq⟩ := hmap
        cases heq
        exact ⟨hsplit ▸ List.mem_append_right _ List.mem_cons_self, .inr ⟨hmhead, hrun⟩⟩
      · cases hmap
    · cases h

/-- `HEAD → GET` fallback in `Router.findEndpoint` never runs an endpoint with `allowHead = false`
(such as `Endpoint.write (allowGet := true)`). -/
theorem findEndpoint_head_allowHead (router : Router S E Cmd C A) (req : Request)
    {ep : MountedEndpoint S E Cmd C A} {eff : RouteProgram.Of S E Cmd C A (RouteResult C A)}
    (h : router.findEndpoint req = some (ep, eff))
    (hnotDirect : ep.run router.proxy (router.normalizeReq req) = none) :
    req.method = .head ∧ ep.allowHead = true := by
  unfold Router.findEndpoint at h
  cases hf : router.endpoints.findSome? fun e => (e.run router.proxy (router.normalizeReq req)).map (e, ·) with
  | some hit =>
    simp only [hf, Option.some.injEq] at h
    subst h
    rw [List.findSome?_eq_some_iff] at hf
    obtain ⟨_, ep', _, _, hmap, _⟩ := hf
    simp only [Option.map_eq_some_iff] at hmap
    obtain ⟨eff', hrun, heq⟩ := hmap
    cases heq
    rw [hnotDirect] at hrun
    cases hrun
  | none =>
    simp only [hf] at h
    split at h
    · rename_i hhead
      have hmhead : req.method = .head := by simpa [Router.normalizeReq] using hhead
      rw [List.findSome?_eq_some_iff] at h
      obtain ⟨_, ep', _, _, hmap, _⟩ := h
      cases hal : ep'.allowHead
      · simp [hal] at hmap
      · simp only [hal, ↓reduceIte, Option.map_eq_some_iff] at hmap
        obtain ⟨_, _, heq⟩ := hmap
        cases heq
        exact ⟨hmhead, hal⟩
    · cases h

/-- **Universal route-property combinator (`Router.forall_routes`)**: if `P` holds on every
immediate `.done (.response resp)`, is preserved by `RouteProgram.mapResponse`, and holds on every
matched endpoint's effect across all mounted sub-routers, then `P (router.decide req)` holds. -/
theorem forall_routes (router : Router S E Cmd C A) (req : Request)
    (P : RouteProgram.Of S E Cmd C A (RouteResult C A) → Prop)
    (hpure : ∀ resp, P (.done (.response resp)))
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
              if allowed.isEmpty then .done (.response (router.notFound req))
              else .done (.response (router.onMethodNotAllowed allowed req))) := by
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
request directly matches a mounted endpoint with `auth = .required` and `verifyOk = false`
(within `body_max`), `router.decide req` returns `.done (.response ...)` without touching DB,
crypto, HTTP, or outside calls. -/
theorem decide_requires_auth (router : Router S E Cmd C A) (req : Request)
    {ep : MountedEndpoint S E Cmd C A} {eff : RouteProgram.Of S E Cmd C A (RouteResult C A)}
    (hf : router.findEndpoint req = some (ep, eff))
    (hdirect : ep.run router.proxy (router.normalizeReq req) = some eff)
    (hauth : ep.auth = .required)
    (hv : ep.verifyOk (router.normalizeReq req) = false)
    (hbody : ∀ limit, ep.policy.body_max = some limit → req.body.size ≤ limit)
    (hnotPre : router.cors.bind (·.preflight? req) = none := by rfl)
    (hnotRedir : router.trailingSlash.redirectTarget? req = none := by rfl)
    (hnotSubPre : router.subPreflight? req = none := by rfl) :
    router.decide req =
      .done (.response (Cors.applyOpt router.cors req (ep.postProcess (router.normalizeReq req)
        (ep.onUnauthenticated (router.normalizeReq req))))) := by
  have hm : ep.matchesReq (router.normalizeReq req) = true := by
    rw [← ep.run_some_iff router.proxy, hdirect]; rfl
  have hreq := ep.run_requires_auth router.proxy (router.normalizeReq req) hm hauth hv hbody
  rw [hdirect] at hreq
  cases hreq
  simp only [Router.decide, Router.route, hnotPre, hnotRedir, hnotSubPre, hf]
  cases router.cors <;> rfl

/-- **CSRF enforcement across all mounted sub-routers**: a mutating request failing CSRF on a
matched mounted endpoint immediately returns `.done (.response (onForbidden))`. -/
theorem decide_enforces_csrf (router : Router S E Cmd C A) (req : Request)
    {ep : MountedEndpoint S E Cmd C A} {eff : RouteProgram.Of S E Cmd C A (RouteResult C A)}
    (hf : router.findEndpoint req = some (ep, eff))
    (hdirect : ep.run router.proxy (router.normalizeReq req) = some eff)
    (hcsrf : ep.policy.csrf = true)
    (hmut : req.method.isMutating = true)
    (hfail : ep.csrfOk (router.normalizeReq req) = false)
    (hbody : ∀ limit, ep.policy.body_max = some limit → req.body.size ≤ limit)
    (hauth : ep.auth = .required → ep.verifyOk (router.normalizeReq req) = true)
    (hnotPre : router.cors.bind (·.preflight? req) = none := by rfl)
    (hnotRedir : router.trailingSlash.redirectTarget? req = none := by rfl)
    (hnotSubPre : router.subPreflight? req = none := by rfl) :
    router.decide req =
      .done (.response (Cors.applyOpt router.cors req (ep.postProcess (router.normalizeReq req)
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
mounted endpoint immediately returns `.done (.response (onTooLarge))` (`413`). -/
theorem decide_enforces_maxBody (router : Router S E Cmd C A) (req : Request)
    {ep : MountedEndpoint S E Cmd C A} {eff : RouteProgram.Of S E Cmd C A (RouteResult C A)} {limit : Nat}
    (hf : router.findEndpoint req = some (ep, eff))
    (hdirect : ep.run router.proxy (router.normalizeReq req) = some eff)
    (hlim : ep.policy.body_max = some limit)
    (hbig : limit < req.body.size)
    (hnotPre : router.cors.bind (·.preflight? req) = none := by rfl)
    (hnotRedir : router.trailingSlash.redirectTarget? req = none := by rfl)
    (hnotSubPre : router.subPreflight? req = none := by rfl) :
    router.decide req =
      .done (.response (Cors.applyOpt router.cors req (ep.postProcess (router.normalizeReq req)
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
`.done (.response (onForbidden))`. -/
theorem decide_enforces_authz (router : Router S E Cmd C A) (req : Request)
    {ep : MountedEndpoint S E Cmd C A} {eff : RouteProgram.Of S E Cmd C A (RouteResult C A)}
    (hf : router.findEndpoint req = some (ep, eff))
    (hdirect : ep.run router.proxy (router.normalizeReq req) = some eff)
    (hdb : ep.hasCheckDb = false)
    (hv : ep.verifyOk (router.normalizeReq req) = true)
    (hdeny : ep.authzOk (router.normalizeReq req) = false)
    (hbody : ∀ limit, ep.policy.body_max = some limit → req.body.size ≤ limit)
    (hcsrf : ep.policy.csrf = true → req.method.isMutating = true →
      ep.csrfOk (router.normalizeReq req) = true)
    (hnotPre : router.cors.bind (·.preflight? req) = none := by rfl)
    (hnotRedir : router.trailingSlash.redirectTarget? req = none := by rfl)
    (hnotSubPre : router.subPreflight? req = none := by rfl) :
    router.decide req =
      .done (.response (Cors.applyOpt router.cors req (ep.postProcess (router.normalizeReq req)
        (ep.onForbidden (router.normalizeReq req))))) := by
  have hm : ep.matchesReq (router.normalizeReq req) = true := by
    rw [← ep.run_some_iff router.proxy, hdirect]; rfl
  have hreq := ep.run_enforces_authz router.proxy (router.normalizeReq req) hm hdb hv hdeny hbody hcsrf
  rw [hdirect] at hreq
  cases hreq
  simp only [Router.decide, Router.route, hnotPre, hnotRedir, hnotSubPre, hf]
  cases router.cors <;> rfl

/-- **DB-backed AuthZ & session-revocation enforcement across all mounted sub-routers
(`Router.decide_enforces_authz_checkDb`).**
When a matched endpoint uses `AuthResolver.db` (`hasCheckDb = true`, `verifyOk = true`, passing
body-size and CSRF checks), `router.decide req` issues only the single read-only session query `q`
and its continuation immediately returns `onForbidden` (`403`) whenever `checkDbVerdict = .forbidden`,
`onUnauthenticated` (`401`) whenever `checkDbVerdict = .revoked` under `auth = .required`,
and `503`/`504` on store `.failed`/`.unknown`, never running the handler or any write command. -/
theorem decide_enforces_authz_checkDb (router : Router S E Cmd C A) (req : Request)
    {ep : MountedEndpoint S E Cmd C A} {eff : RouteProgram.Of S E Cmd C A (RouteResult C A)}
    (hf : router.findEndpoint req = some (ep, eff))
    (hdirect : ep.run router.proxy (router.normalizeReq req) = some eff)
    (hdb : ep.hasCheckDb = true)
    (hv : ep.verifyOk (router.normalizeReq req) = true)
    (hbody : ∀ limit, ep.policy.body_max = some limit → req.body.size ≤ limit)
    (hcsrf : ep.policy.csrf = true → req.method.isMutating = true →
      ep.csrfOk (router.normalizeReq req) = true)
    (hnotPre : router.cors.bind (·.preflight? req) = none := by rfl)
    (hnotRedir : router.trailingSlash.redirectTarget? req = none := by rfl)
    (hnotSubPre : router.subPreflight? req = none := by rfl) :
    ∃ (β : Type) (q : Db.QueryM S E β)
      (k : Db.Outcome E β → RouteProgram.Of S E Cmd C A (RouteResult C A)),
      router.decide req = .query q k ∧
      (∀ db m, ep.checkDbVerdict db m (router.normalizeReq req) = .forbidden →
        match q.runQuery m db with
        | .ok b => k (.ok b) = .done (.response (Cors.applyOpt router.cors req
            (ep.postProcess (router.normalizeReq req) (ep.onForbidden (router.normalizeReq req)))))
        | .error e => k (.aborted e) = .done (.response (Cors.applyOpt router.cors req
            (ep.postProcess (router.normalizeReq req) (ep.onForbidden (router.normalizeReq req)))))) ∧
      (∀ db m, ep.auth = .required →
        ep.checkDbVerdict db m (router.normalizeReq req) = .revoked →
        match q.runQuery m db with
        | .ok b => k (.ok b) = .done (.response (Cors.applyOpt router.cors req
            (ep.postProcess (router.normalizeReq req) (ep.onUnauthenticated (router.normalizeReq req)))))
        | .error e => k (.aborted e) = .done (.response (Cors.applyOpt router.cors req
            (ep.postProcess (router.normalizeReq req) (ep.onUnauthenticated (router.normalizeReq req)))))) ∧
      (∀ why, k (.failed why) = .done (.response (Cors.applyOpt router.cors req
        (ep.postProcess (router.normalizeReq req) (ep.onDbFailed (router.normalizeReq req)))))) ∧
      (∀ why, k (.unknown why) = .done (.response (Cors.applyOpt router.cors req
        (ep.postProcess (router.normalizeReq req) (ep.onDbUnknown (router.normalizeReq req)))))) := by
  have hm : ep.matchesReq (router.normalizeReq req) = true := by
    rw [← ep.run_some_iff router.proxy, hdirect]; rfl
  obtain ⟨β, q, k₀, hrun, hforb, hrev, hfail, hunk⟩ :=
    ep.run_enforces_authz_checkDb router.proxy (router.normalizeReq req) hm hdb hv hbody hcsrf
  rw [hdirect] at hrun
  cases hrun
  refine ⟨β, q, fun o => match router.cors with
      | none => k₀ o
      | some cfg => (k₀ o).mapResponse (cfg.apply req),
    ?_, ?_, ?_, ?_, ?_⟩
  · simp only [Router.decide, Router.route, hnotPre, hnotRedir, hnotSubPre, hf]
    cases router.cors <;> rfl
  · intro db m hverd
    have h := hforb db m hverd
    cases hrun : q.runQuery m db with
    | ok b => simp only [hrun] at h; dsimp only; rw [h]; cases router.cors <;> rfl
    | error e => simp only [hrun] at h; dsimp only; rw [h]; cases router.cors <;> rfl
  · intro db m hreq hverd
    have h := hrev db m hreq hverd
    cases hrun : q.runQuery m db with
    | ok b => simp only [hrun] at h; dsimp only; rw [h]; cases router.cors <;> rfl
    | error e => simp only [hrun] at h; dsimp only; rw [h]; cases router.cors <;> rfl
  · intro why
    dsimp only; rw [hfail why]; cases router.cors <;> rfl
  · intro why
    dsimp only; rw [hunk why]; cases router.cors <;> rfl

/-- **Principal → command write authorization across all mounted sub-routers (`Router.commands_allowed`).**
If every mounted endpoint in `router` produces an effect satisfying `RouteProgram.CommandsHold Allowed`
(which holds vacuously for every `Endpoint.read` and `Endpoint.static` route), then every write
command `.txn c` reachable in `router.decide req` satisfies `Allowed c`. -/
theorem commands_allowed (router : Router S E Cmd C A) (req : Request)
    (Allowed : ∀ {β : Type}, Cmd β → Prop)
    (hroutes : ∀ ep ∈ router.endpoints, ∀ eff,
      (ep.run router.proxy (router.normalizeReq req) = some eff ∨
        (req.method = .head ∧
          ep.run router.proxy { router.normalizeReq req with method := .get } = some eff)) →
      RouteProgram.CommandsHold Allowed eff) :
    RouteProgram.CommandsHold Allowed (router.decide req) :=
  forall_routes router req (RouteProgram.CommandsHold Allowed)
    (fun _ => trivial) (fun _ _ h => RouteProgram.CommandsHold.mapResponse _ h) hroutes

/-- **`405 Method Not Allowed` theorem**: whenever no endpoint matches `req`'s method+path (and
no CORS preflight or trailing-slash redirect applies), if at least one mounted endpoint matches
the path under another method, `router.decide req` returns `onMethodNotAllowed` with `Allow`. -/
theorem methodNotAllowed_405 (router : Router S E Cmd C A) (req : Request)
    (hnone : router.findEndpoint req = none)
    (hallowed : (router.allowedMethods req.path).isEmpty = false)
    (hnotPre : router.cors.bind (·.preflight? req) = none := by rfl)
    (hnotRedir : router.trailingSlash.redirectTarget? req = none := by rfl)
    (hnotSubPre : router.subPreflight? req = none := by rfl) :
    router.decide req =
      .done (.response (Cors.applyOpt router.cors req
        (router.onMethodNotAllowed (router.allowedMethods req.path) req))) := by
  simp only [Router.decide, Router.route, hnotPre, hnotRedir, hnotSubPre, hnone, hallowed,
    Bool.false_eq_true, ↓reduceIte]
  cases router.cors <;> rfl

/-- **Trailing-slash redirect theorem**: under `trailingSlash = .redirect`, any non-preflight
request whose path has a trailing slash immediately receives `308` to the canonical target. -/
theorem trailingSlash_redirect_308 (router : Router S E Cmd C A) (req : Request)
    {target : String} (hredir : router.trailingSlash.redirectTarget? req = some target)
    (hnotPre : router.cors.bind (·.preflight? req) = none := by rfl) :
    router.decide req = .done (.response (Cors.applyOpt router.cors req (Response.redirect target 308))) := by
  simp [Router.decide, Router.route, hnotPre, hredir]

/-- **Derived `forall_routes` combinator for anonymous-request isolation**: if every endpoint
capable of matching `req` (directly or via `HEAD → GET`) requires auth, rejects `req`'s
credentials, and accepts `req`'s body size, then `(router.decide req).isDone = true` (zero
DB/crypto/HTTP/streaming/outside-call effects). -/
theorem forall_routes_auth_pure (router : Router S E Cmd C A) (req : Request)
    (hroutes : ∀ ep ∈ router.endpoints, ∀ r,
      (r = router.normalizeReq req ∨ (req.method = .head ∧ r = { router.normalizeReq req with method := .get })) →
      ep.matchesReq r = true →
      ep.auth = .required ∧
      ep.verifyOk r = false ∧
      (∀ limit, ep.policy.body_max = some limit → r.body.size ≤ limit)) :
    (router.decide req).isDone = true := by
  refine forall_routes router req (fun e => e.isDone = true) (fun _ => rfl)
    (fun f e h => by rw [RouteProgram.mapResponse_isDone]; exact h) ?_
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
`(router.decide req).isDone = true` (zero DB/crypto/HTTP/outside-call effects), regardless of
request body size (oversized bodies are already rejected with `413` before auth). -/
theorem forall_protected_routes (router : Router S E Cmd C A) (req : Request)
    (hroutes : ∀ ep ∈ router.endpoints, ∀ r,
      (r = router.normalizeReq req ∨ (req.method = .head ∧ r = { router.normalizeReq req with method := .get })) →
      ep.matchesReq r = true →
      ep.auth = .required ∧ ep.verifyOk r = false) :
    (router.decide req).isDone = true := by
  refine forall_routes router req (fun e => e.isDone = true) (fun _ => rfl)
    (fun f e h => by rw [RouteProgram.mapResponse_isDone]; exact h) ?_
  intro ep hmem eff hrun
  have hstep : ∀ r, (r = router.normalizeReq req ∨
      (req.method = .head ∧ r = { router.normalizeReq req with method := .get })) →
      ep.run router.proxy r = some eff → eff.isDone = true := by
    intro r hr hrun'
    have hm : ep.matchesReq r = true := by
      rw [← ep.run_some_iff router.proxy, hrun']; rfl
    obtain ⟨hauth, hv⟩ := hroutes ep hmem r hr hm
    cases hlim : ep.policy.body_max with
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
and fails `csrfOk`, then `(router.decide req).isDone = true` (zero DB/crypto/HTTP/outside-call
effects), regardless of body size or auth status. -/
theorem forall_mutating_routes (router : Router S E Cmd C A) (req : Request)
    (hmut : req.method.isMutating = true)
    (hroutes : ∀ ep ∈ router.endpoints,
      ep.matchesReq (router.normalizeReq req) = true →
      (ep.auth = .required ∧ ep.verifyOk (router.normalizeReq req) = false) ∨
      (ep.policy.csrf = true ∧ ep.csrfOk (router.normalizeReq req) = false)) :
    (router.decide req).isDone = true := by
  refine forall_routes router req (fun e => e.isDone = true) (fun _ => rfl)
    (fun f e h => by rw [RouteProgram.mapResponse_isDone]; exact h) ?_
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
  have hbodyOrPure : (∀ limit, ep.policy.body_max = some limit → r.body.size ≤ limit) ∨
      eff.isDone = true := by
    cases hlim : ep.policy.body_max with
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
    · by_cases hneed : ep.auth = .required ∧ ep.verifyOk r = false
      · have hreq := ep.run_requires_auth router.proxy r hm hneed.1 hneed.2 hbody
        rw [hdirect] at hreq; cases hreq; rfl
      · have hauth : ep.auth = .required → ep.verifyOk r = true := fun ha => by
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

variable {Cred : Type} (scheme : AuthScheme S U E Cred) (req : Request)

/-- A scheme without `customCheckCsrf` checks CSRF with `defaultCheckCsrf` over its own fields. -/
theorem AuthScheme.checkCsrf_eq_default (hc : scheme.customCheckCsrf = none)
    (auth : Option (AuthenticatedAs Cred)) :
    scheme.checkCsrf req auth = defaultCheckCsrf scheme.keys scheme.origin scheme.anonCsrf
      scheme.csrfField scheme.csrfHeader req auth := by
  simp [AuthScheme.checkCsrf, hc]

/-- `checkCsrf` fails closed when `AuthScheme.origin` is unset for anonymous or cookie-authenticated
requests. -/
theorem checkCsrf_none_origin (hc : scheme.customCheckCsrf = none) (h : scheme.origin = none)
    (auth : Option (AuthenticatedAs Cred)) (hnotBearer : auth.all (·.viaCookie) = true) :
    scheme.checkCsrf req auth = false := by
  rw [scheme.checkCsrf_eq_default req hc, h]
  exact defaultCheckCsrf_none_origin _ _ _ _ _ _ hnotBearer

/-- Non-cookie credentials (`viaCookie = false`, e.g. Bearer tokens) are not subject to browser
CSRF checks. -/
theorem checkCsrf_bearer (hc : scheme.customCheckCsrf = none) {a : AuthenticatedAs Cred}
    (hbearer : a.viaCookie = false) : scheme.checkCsrf req (some a) = true := by
  rw [scheme.checkCsrf_eq_default req hc]
  exact defaultCheckCsrf_bearer _ _ _ _ _ _ hbearer

/-- `checkCsrf` fails closed for cookie-authenticated requests when `AuthScheme.keys` is unset. -/
theorem checkCsrf_cookie_none_keys (hc : scheme.customCheckCsrf = none) {a : AuthenticatedAs Cred}
    (hcookie : a.viaCookie = true) (hk : scheme.keys = none) :
    scheme.checkCsrf req (some a) = false := by
  rw [scheme.checkCsrf_eq_default req hc, hk]
  exact defaultCheckCsrf_cookie_none_keys _ _ _ _ _ hcookie

/-- `checkCsrf` fails closed for anonymous and cookie-authenticated requests when both `Origin`
and `Sec-Fetch-Site` headers are absent. -/
theorem checkCsrf_missing_origin_headers (hc : scheme.customCheckCsrf = none)
    (auth : Option (AuthenticatedAs Cred)) (hnotBearer : auth.all (·.viaCookie) = true)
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

/-- `RateLimitPolicy.check` keeps the token-bucket table bounded by `rl.config.keys_max`. -/
theorem rateLimit_check_bounded (rl : RateLimitPolicy) (proxy : TrustedProxyConfig)
    {tab : RateLimit.Table String} (h : tab.buckets.size ≤ rl.config.keys_max) (req : Request) :
    (rl.check proxy tab req).2.buckets.size ≤ rl.config.keys_max := by
  unfold RateLimitPolicy.check
  dsimp only
  split
  · exact h
  · next key _ =>
    split <;> exact RateLimit.Table.size_allow_le rl.config h key req.arrived_ms rl.cost

end SharedPolicy

end Lanes.Http
