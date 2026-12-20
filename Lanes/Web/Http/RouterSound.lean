/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Web.Http.Router
public import Lanes.Web.Http.RouteSound

/-!
Soundness theorems for `Lanes.Http.Router`:
- `RouteM.mapResponse_isDone`,
- Guard theorems (`guard_auth`, `guard_authz`, `guard_csrf`, `guard_maxBody`) lifted across
  mounted sub-routers (`decide_requires_auth`, `decide_enforces_csrf`, `decide_enforces_maxBody`,
  `decide_enforces_authz`),
- `methodNotAllowed_405` (`405` + `Allow` on a method its path's routes do not allow, from
  `findEndpoint_eq_none`),
- `trailingSlash_redirect_308` (`308` redirect preserving query under `.redirect` policy),
- `forall_routes` and `forall_routes_auth_pure` proof combinators eliminating positional `rcases`.
-/

@[expose] public section

namespace Lanes.Http

universe v r_u

variable {S E : Type} [Db.DbState S] {Cmd : Type → Type v} {C A : Type} {L : Type → Type}

namespace RouteM

theorem mapResponse_isDone (f : Cache.Part → Response → Response)
    (e : RouteM.Of S E Cmd C A L (RouteResult S E Cmd C A L)) :
    (e.mapResponse f).isDone = e.isDone := by
  cases e <;> rfl

end RouteM

namespace Router

private theorem parseMultipart_fields (r : Request) :
    r.parseMultipart.method = r.method ∧
      r.parseMultipart.path = r.path ∧
      r.parseMultipart.query = r.query ∧
      r.parseMultipart.arrived_ms = r.arrived_ms := by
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

/-- `Router.prepareRequest` preserves `req.path`. -/
@[simp] theorem prepareRequest_path (req : Request) :
    (Router.prepareRequest req).path = req.path :=
  (parseMultipart_fields (Router.lowercaseHeaders req)).2.1

/-- `Router.prepareRequest` preserves `req.query`. -/
@[simp] theorem prepareRequest_query (req : Request) :
    (Router.prepareRequest req).query = req.query :=
  (parseMultipart_fields (Router.lowercaseHeaders req)).2.2.1

/-- `Router.prepareRequest` preserves `req.arrived_ms`. -/
@[simp] theorem prepareRequest_arrived_ms (req : Request) :
    (Router.prepareRequest req).arrived_ms = req.arrived_ms :=
  (parseMultipart_fields (Router.lowercaseHeaders req)).2.2.2

/-- `Router.prepareRequest` preserves `req.method` on every non-`POST` request (never rewriting
`GET`, `HEAD`, `PUT`, `PATCH`, `DELETE`, or `OPTIONS`). -/
theorem prepareRequest_method_nonPost (req : Request) (hm : req.method ≠ .post) :
    (Router.prepareRequest req).method = req.method := by
  have hm1 : (Router.lowercaseHeaders req).parseMultipart.method = req.method :=
    (parseMultipart_fields (Router.lowercaseHeaders req)).1
  have hne : (Router.lowercaseHeaders req).parseMultipart.method ≠ .post := hm1 ▸ hm
  exact (Form.overrideMethod_nonPost hne).trans hm1

/-- `Router.prepareRequest` leaves `method`, `path`, `query`, and `arrived_ms` intact on `GET`
requests (never promoting a `GET` request to a mutating method). -/
theorem prepareRequest_get (req : Request) (hm : req.method = .get) :
    (Router.prepareRequest req).method = .get ∧
      (Router.prepareRequest req).path = req.path ∧
      (Router.prepareRequest req).query = req.query ∧
      (Router.prepareRequest req).arrived_ms = req.arrived_ms :=
  ⟨(prepareRequest_method_nonPost req (by rw [hm]; decide)).trans hm,
    prepareRequest_path req, prepareRequest_query req, prepareRequest_arrived_ms req⟩

private theorem char_toLower_toLower (c : Char) : c.toLower.toLower = c.toLower := by
  unfold Char.toLower
  split
  · rename_i h
    split
    · rename_i h2
      exfalso
      have h1 : c.val.toNat ≥ 65 ∧ c.val.toNat ≤ 90 := h
      have hv : (c.val + ('a'.val - 'A'.val)).toNat = c.val.toNat + 32 := by
        change (c.val.toNat + 32) % 4294967296 = c.val.toNat + 32; omega
      have h2' : (c.val + ('a'.val - 'A'.val)).toNat ≤ 90 := h2.2
      omega
    · rfl
  · rfl

/-- Lowercasing the header names twice is lowercasing them once. -/
@[simp] theorem lowercaseHeaders_lowercaseHeaders (req : Request) :
    lowercaseHeaders (lowercaseHeaders req) = lowercaseHeaders req := by
  have hstr : ∀ s : String, s.toLower.toLower = s.toLower := fun s =>
    String.ext_iff.mpr (by
      simp [String.toLower, String.toList_map, Function.comp_def, char_toLower_toLower])
  simp [lowercaseHeaders, Function.comp_def, hstr]

/-- A request whose header names the gate already lowercased (`Serving.enter`, `Loopback.send`) is
prepared as the request it came from. -/
@[simp] theorem prepareRequest_lowercaseHeaders (req : Request) :
    prepareRequest (lowercaseHeaders req) = prepareRequest req := by
  unfold prepareRequest
  rw [lowercaseHeaders_lowercaseHeaders]

/-- Under the strict trailing-slash policy, the default, a request is matched as it came. -/
theorem normalizeReq_strict (router : Router S E Cmd C A L) (req : Request)
    (hstrict : router.trailingSlash = .strict := by rfl) : router.normalizeReq req = req := by
  simp [normalizeReq, hstrict, TrailingSlashPolicy.normalize]

/-- The endpoints of a mounted sub-router are its own, each erased by `SubRouter.mountEndpoint`. -/
theorem _root_.Lanes.Http.SubRouter.mem_mount {U Env Cred : Type}
    (sub : SubRouter S E Cmd U Env C A Cred L) (ep : MountedEndpoint S E Cmd C A L) :
    ep ∈ sub.mount.endpoints ↔ ∃ e ∈ sub.endpoints, sub.mountEndpoint e = ep :=
  List.mem_map

/-- **The endpoints of `Router.of subs`** are those of the sub-routers listed. For a fact about
every endpoint, `forall_mem_of` takes it of each sub-router's. -/
@[simp] theorem mem_of (subs : List (Mounted S E Cmd C A L)) (proxy : TrustedProxyConfig)
    (trailingSlash : TrailingSlashPolicy) (cors : Option Cors.Config)
    (rateLimit : Option RateLimitPolicy) (liveCheckSession : Option (String → Db.QueryM S E Bool))
    (ep : MountedEndpoint S E Cmd C A L) :
    ep ∈ (Router.of subs proxy trailingSlash cors rateLimit liveCheckSession).endpoints ↔
      ∃ sub ∈ subs, ep ∈ sub.endpoints :=
  List.mem_flatMap

/-- **A fact of every endpoint of `Router.of subs`**, from each sub-router's endpoints: no
unfolding of `Router.of`, and no position in the list. -/
theorem forall_mem_of {subs : List (Mounted S E Cmd C A L)} {proxy : TrustedProxyConfig}
    {trailingSlash : TrailingSlashPolicy} {cors : Option Cors.Config}
    {rateLimit : Option RateLimitPolicy} {liveCheckSession : Option (String → Db.QueryM S E Bool)}
    {P : MountedEndpoint S E Cmd C A L → Prop}
    (hsubs : ∀ sub ∈ subs, ∀ ep ∈ sub.endpoints, P ep) :
    ∀ ep ∈ (Router.of subs proxy trailingSlash cors rateLimit liveCheckSession).endpoints, P ep := by
  intro ep hmem
  obtain ⟨sub, hsub, hep⟩ := (mem_of ..).mp hmem
  exact hsubs sub hsub ep hep

/-- When no CORS preflight or trailing-slash redirect applies and `router.findEndpoint req` matches
`(ep, prog)`, `router.decide req` runs `prog` wrapped in `router.cors` (if any). -/
theorem decide_of_findEndpoint (router : Router S E Cmd C A L) (req : Request)
    {ep : MountedEndpoint S E Cmd C A L} {prog : RouteM.Of S E Cmd C A L (RouteResult S E Cmd C A L)}
    (hf : router.findEndpoint req = some (ep, prog))
    (hnotPre : router.cors.bind (·.preflight? req) = none := by rfl)
    (hnotRedir : router.trailingSlash.redirectTarget? req = none := by rfl)
    (hnotSubPre : router.subPreflight? req = none := by rfl) :
    router.decide req =
      match router.cors with
      | none => prog
      | some cfg => prog.mapResponse (fun _ => cfg.apply req) := by
  simp only [Router.decide, Router.route, hnotPre, hnotRedir, hnotSubPre, hf]
  cases router.cors <;> rfl

/-- Every endpoint returned by `Router.findEndpoint` belongs to `router.endpoints` and
matched either `router.normalizeReq req` or its `HEAD → GET` fallback on an `allowHead` endpoint. -/
theorem findEndpoint_mem (router : Router S E Cmd C A L) (req : Request)
    {ep : MountedEndpoint S E Cmd C A L} {eff : RouteM.Of S E Cmd C A L (RouteResult S E Cmd C A L)}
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
(such as `Endpoint.writeGet`). -/
theorem findEndpoint_head_allowHead (router : Router S E Cmd C A L) (req : Request)
    {ep : MountedEndpoint S E Cmd C A L} {eff : RouteM.Of S E Cmd C A L (RouteResult S E Cmd C A L)}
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
immediate `.done (.response resp)`, is preserved by `RouteM.mapResponse`, and holds on every
matched endpoint's effect across all mounted sub-routers, then `P (router.decide req)` holds. -/
theorem forall_routes (router : Router S E Cmd C A L) (req : Request)
    (P : RouteM.Of S E Cmd C A L (RouteResult S E Cmd C A L) → Prop)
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
        | some cfg => exact hmap (fun _ => cfg.apply req) _ hbody

/-- **Auth-guard theorem across all mounted sub-routers**: when a non-preflight, non-redirect
request directly matches a mounted endpoint with `auth = .required` and `verifyOk = false`
(within `body_max`), `router.decide req` returns `.done (.response ...)` without touching DB,
crypto, HTTP, or outside calls. -/
theorem decide_requires_auth (router : Router S E Cmd C A L) (req : Request)
    {ep : MountedEndpoint S E Cmd C A L} {eff : RouteM.Of S E Cmd C A L (RouteResult S E Cmd C A L)}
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
theorem decide_enforces_csrf (router : Router S E Cmd C A L) (req : Request)
    {ep : MountedEndpoint S E Cmd C A L} {eff : RouteM.Of S E Cmd C A L (RouteResult S E Cmd C A L)}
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
theorem decide_enforces_maxBody (router : Router S E Cmd C A L) (req : Request)
    {ep : MountedEndpoint S E Cmd C A L} {eff : RouteM.Of S E Cmd C A L (RouteResult S E Cmd C A L)} {limit : Nat}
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
theorem decide_enforces_authz (router : Router S E Cmd C A L) (req : Request)
    {ep : MountedEndpoint S E Cmd C A L} {eff : RouteM.Of S E Cmd C A L (RouteResult S E Cmd C A L)}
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
and `503`/`504` on store `.failed`/`.unknown` but on a route that writes nothing
(`auth = .anyRead`), never running the handler or any write command. On such a route a store that
fails runs the handler as no one. -/
theorem decide_enforces_authz_checkDb (router : Router S E Cmd C A L) (req : Request)
    {ep : MountedEndpoint S E Cmd C A L} {eff : RouteM.Of S E Cmd C A L (RouteResult S E Cmd C A L)}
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
      (k : Db.Outcome E β → RouteM.Of S E Cmd C A L (RouteResult S E Cmd C A L)),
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
      (ep.auth ≠ .anyRead →
        ∀ why, k (.failed why) = .done (.response (Cors.applyOpt router.cors req
        (ep.postProcess (router.normalizeReq req) (ep.onDbFailed (router.normalizeReq req)))))) ∧
      (ep.auth ≠ .anyRead →
        ∀ why, k (.unknown why) = .done (.response (Cors.applyOpt router.cors req
        (ep.postProcess (router.normalizeReq req) (ep.onDbUnknown (router.normalizeReq req)))))) := by
  have hm : ep.matchesReq (router.normalizeReq req) = true := by
    rw [← ep.run_some_iff router.proxy, hdirect]; rfl
  obtain ⟨β, q, k₀, hrun, hforb, hrev, hfail, hunk⟩ :=
    ep.run_enforces_authz_checkDb router.proxy (router.normalizeReq req) hm hdb hv hbody hcsrf
  rw [hdirect] at hrun
  cases hrun
  refine ⟨β, q, fun o => match router.cors with
      | none => k₀ o
      | some cfg => (k₀ o).mapResponse (fun _ => cfg.apply req),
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
  · intro hreq why
    dsimp only; rw [hfail hreq why]; cases router.cors <;> rfl
  · intro hreq why
    dsimp only; rw [hunk hreq why]; cases router.cors <;> rfl

/-- **Principal → command write authorization across all mounted sub-routers (`Router.commands_allowed`).**
If every mounted endpoint in `router` produces an effect satisfying `RouteM.CommandsHold Allowed`
(which holds vacuously for every `Endpoint.read` and `Endpoint.static` route), then every write
command `.txn c` reachable in `router.decide req` satisfies `Allowed c`. -/
theorem commands_allowed (router : Router S E Cmd C A L) (req : Request)
    (Allowed : ∀ {β : Type}, Cmd β → Prop)
    (hroutes : ∀ ep ∈ router.endpoints, ∀ eff,
      (ep.run router.proxy (router.normalizeReq req) = some eff ∨
        (req.method = .head ∧
          ep.run router.proxy { router.normalizeReq req with method := .get } = some eff)) →
      RouteM.CommandsHold Allowed eff) :
    RouteM.CommandsHold Allowed (router.decide req) :=
  forall_routes router req (RouteM.CommandsHold Allowed)
    (fun _ => trivial) (fun _ _ h => RouteM.CommandsHold.mapResponse _ h) hroutes

/-- **Principal → command write authorization across both HTTP routes and `Endpoint.ws`
`onMessage` handlers (`Router.commands_allowed_all`).** -/
theorem commands_allowed_all (router : Router S E Cmd C A L) (req : Request)
    (Allowed : ∀ {β : Type}, Cmd β → Prop)
    (hroutes : ∀ ep ∈ router.endpoints, ∀ eff,
      (ep.run router.proxy (router.normalizeReq req) = some eff ∨
        (req.method = .head ∧
          ep.run router.proxy { router.normalizeReq req with method := .get } = some eff)) →
      RouteM.ResultCommandsHold Allowed eff) :
    RouteM.ResultCommandsHold Allowed (router.decide req) :=
  forall_routes router req (RouteM.ResultCommandsHold Allowed)
    (fun _ => trivial) (fun _ _ h => RouteM.ResultCommandsHold.mapResponse _ h) hroutes

/-- A method is in `dedupMethods ms` exactly when it is in `ms`. -/
@[simp] theorem _root_.Lanes.Http.mem_dedupMethods {m : Method} {ms : List Method} :
    m ∈ dedupMethods ms ↔ m ∈ ms := by
  suffices h : ∀ acc : List Method, m ∈ ms.foldl (fun acc x =>
      if acc.contains x then acc else acc ++ [x]) acc ↔ m ∈ acc ∨ m ∈ ms by
    simpa [dedupMethods] using h []
  induction ms with
  | nil => simp
  | cons x xs ih =>
    intro acc
    rw [List.foldl_cons, ih]
    by_cases hx : x ∈ acc
    · simp only [List.contains_iff_mem, hx, ↓reduceIte, List.mem_cons]
      constructor
      · rintro (h | h) <;> simp [h]
      · rintro (h | h | h)
        · exact .inl h
        · exact .inl (h ▸ hx)
        · exact .inr h
    · simp only [List.contains_iff_mem, hx, ↓reduceIte, List.mem_append, List.mem_cons,
        List.not_mem_nil, or_false, or_assoc]

/-- An endpoint of `router` whose path matches `segs` (after the trailing-slash policy) puts its
method among those `router.allowedMethods segs` lists. -/
theorem method_mem_allowedMethods (router : Router S E Cmd C A L) {segs : List String}
    {ep : MountedEndpoint S E Cmd C A L} (hep : ep ∈ router.endpoints)
    (hpath : ep.matchPath (router.trailingSlash.normalize segs) = true) :
    ep.method ∈ router.allowedMethods segs := by
  simp only [Router.allowedMethods, mem_dedupMethods, List.mem_flatMap, List.mem_filter]
  refine ⟨ep, ⟨hep, hpath⟩, ?_⟩
  split
  · rename_i h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    simp [h.2]
  · simp

/-- An `allowHead` `GET` endpoint of `router` whose path matches `segs` puts `HEAD` among the
methods `router.allowedMethods segs` lists. -/
theorem head_mem_allowedMethods (router : Router S E Cmd C A L) {segs : List String}
    {ep : MountedEndpoint S E Cmd C A L} (hep : ep ∈ router.endpoints)
    (hpath : ep.matchPath (router.trailingSlash.normalize segs) = true)
    (hhead : ep.allowHead = true) (hget : ep.method = .get) :
    Method.head ∈ router.allowedMethods segs := by
  simp only [Router.allowedMethods, mem_dedupMethods, List.mem_flatMap, List.mem_filter]
  exact ⟨ep, ⟨hep, hpath⟩, by simp [hhead, hget]⟩

/-- **No endpoint answers a method its path does not allow (`Router.findEndpoint_eq_none`).** A
request whose method `router.allowedMethods` does not list for its path is matched by no
endpoint, directly or by the `HEAD → GET` fallback. -/
theorem findEndpoint_eq_none (router : Router S E Cmd C A L) (req : Request)
    (hnot : req.method ∉ router.allowedMethods req.path) :
    router.findEndpoint req = none := by
  cases hf : router.findEndpoint req with
  | none => rfl
  | some pair =>
    exfalso
    rcases pair with ⟨ep, eff⟩
    obtain ⟨hmem, hrun⟩ := findEndpoint_mem router req hf
    have hmatch : ∀ (r : Request) x, ep.run router.proxy r = some x →
        r.method = ep.method ∧ ep.matchPath r.path = true := fun r x h => by
      have hm : ep.matchesReq r = true := by rw [← ep.run_some_iff router.proxy, h]; rfl
      exact ⟨(ep.fitsPattern r hm).1, ep.matchPath_of_matchesReq r hm⟩
    rcases hrun with hdirect | ⟨hhead, hget⟩
    · obtain ⟨hmeth, hpath⟩ := hmatch _ _ hdirect
      exact hnot (hmeth ▸ method_mem_allowedMethods router hmem hpath)
    · obtain ⟨hmeth, hpath⟩ := hmatch _ _ hget
      cases hd : ep.run router.proxy (router.normalizeReq req) with
      | some _ =>
        have h := (hmatch _ _ hd).1
        rw [show (router.normalizeReq req).method = .head from hhead, ← hmeth] at h
        cases h
      | none =>
        obtain ⟨_, hallow⟩ := findEndpoint_head_allowHead router req hf hd
        exact hnot (hhead ▸ head_mem_allowedMethods router hmem hpath hallow hmeth.symm)

/-- **`405 Method Not Allowed` theorem**: when some endpoint matches the path of `req` (so
`router.allowedMethods` is not empty) but no endpoint allows its method, and no CORS preflight or
trailing-slash redirect applies, `router.decide req` answers `onMethodNotAllowed` with `Allow`
at once: no query, no transaction. Both premises are computed from the router for a concrete
path (`by decide` or `rfl`), so a proof of one application's 405 names none of its endpoints. -/
theorem methodNotAllowed_405 (router : Router S E Cmd C A L) (req : Request)
    (hnot : req.method ∉ router.allowedMethods req.path)
    (hallowed : (router.allowedMethods req.path).isEmpty = false)
    (hnotPre : router.cors.bind (·.preflight? req) = none := by rfl)
    (hnotRedir : router.trailingSlash.redirectTarget? req = none := by rfl)
    (hnotSubPre : router.subPreflight? req = none := by rfl) :
    router.decide req =
      .done (.response (Cors.applyOpt router.cors req
        (router.onMethodNotAllowed (router.allowedMethods req.path) req))) := by
  simp only [Router.decide, Router.route, hnotPre, hnotRedir, hnotSubPre,
    findEndpoint_eq_none router req hnot, hallowed, Bool.false_eq_true, ↓reduceIte]
  cases router.cors <;> rfl

/-- The default `405` answer has status `405`. -/
@[simp] theorem _root_.Lanes.Http.defaultMethodNotAllowed_status (allowed : List Method)
    (req : Request) : (defaultMethodNotAllowed allowed req).status = 405 := by
  unfold defaultMethodNotAllowed Http.formatError
  split <;> rfl

/-- **Trailing-slash redirect theorem**: under `trailingSlash = .redirect`, any non-preflight
request whose path has a trailing slash immediately receives `308` to the canonical target. -/
theorem trailingSlash_redirect_308 (router : Router S E Cmd C A L) (req : Request)
    {target : String} (hredir : router.trailingSlash.redirectTarget? req = some target)
    (hnotPre : router.cors.bind (·.preflight? req) = none := by rfl) :
    router.decide req = .done (.response (Cors.applyOpt router.cors req (Response.redirect target 308))) := by
  simp [Router.decide, Router.route, hnotPre, hredir]

/-- **Derived `forall_routes` combinator for anonymous-request isolation**: if every endpoint
capable of matching `req` (directly or via `HEAD → GET`) requires auth, rejects `req`'s
credentials, and accepts `req`'s body size, then `(router.decide req).isDone = true` (zero
DB/crypto/HTTP/streaming/outside-call effects). -/
theorem forall_routes_auth_pure (router : Router S E Cmd C A L) (req : Request)
    (hroutes : ∀ ep ∈ router.endpoints, ∀ r,
      (r = router.normalizeReq req ∨ (req.method = .head ∧ r = { router.normalizeReq req with method := .get })) →
      ep.matchesReq r = true →
      ep.auth = .required ∧
      ep.verifyOk r = false ∧
      (∀ limit, ep.policy.body_max = some limit → r.body.size ≤ limit)) :
    (router.decide req).isDone = true := by
  refine forall_routes router req (fun e => e.isDone = true) (fun _ => rfl)
    (fun f e h => by rw [RouteM.mapResponse_isDone]; exact h) ?_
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
theorem forall_protected_routes (router : Router S E Cmd C A L) (req : Request)
    (hroutes : ∀ ep ∈ router.endpoints, ∀ r,
      (r = router.normalizeReq req ∨ (req.method = .head ∧ r = { router.normalizeReq req with method := .get })) →
      ep.matchesReq r = true →
      ep.auth = .required ∧ ep.verifyOk r = false) :
    (router.decide req).isDone = true := by
  refine forall_routes router req (fun e => e.isDone = true) (fun _ => rfl)
    (fun f e h => by rw [RouteM.mapResponse_isDone]; exact h) ?_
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
theorem forall_mutating_routes (router : Router S E Cmd C A L) (req : Request)
    (hmut : req.method.isMutating = true)
    (hroutes : ∀ ep ∈ router.endpoints,
      ep.matchesReq (router.normalizeReq req) = true →
      (ep.auth = .required ∧ ep.verifyOk (router.normalizeReq req) = false) ∨
      (ep.policy.csrf = true ∧ ep.csrfOk (router.normalizeReq req) = false)) :
    (router.decide req).isDone = true := by
  refine forall_routes router req (fun e => e.isDone = true) (fun _ => rfl)
    (fun f e h => by rw [RouteM.mapResponse_isDone]; exact h) ?_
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

/-- **Multi-subrouter CSRF enforcement (`Router.enforces_csrf_of_subrouters`)**: for any
`Router.of subs` with strict trailing-slash normalization and any mutating request `req`,
if every endpoint of every sub-router in `subs` that matches `req` enforces CSRF and fails
`csrfOk` (use `SubRouter.csrf_of_mem_mount` for CSRF-checked sub-routers, or
`SubRouter.not_matchesReq_of_hasNoMutating` for read-only/static sub-routers), then
`(router.decide req).isDone = true` with zero database, crypto, or outside effects. -/
theorem enforces_csrf_of_subrouters
    {subs : List (Mounted S E Cmd C A L)} {proxy : TrustedProxyConfig}
    {trailingSlash : TrailingSlashPolicy} {cors : Option Cors.Config}
    {rateLimit : Option RateLimitPolicy} {liveCheckSession : Option (String → Db.QueryM S E Bool)}
    (req : Request) (hmut : req.method.isMutating = true)
    (hsubs : ∀ sub ∈ subs, ∀ ep ∈ sub.endpoints,
      ep.matchesReq req = true →
      ep.policy.csrf = true ∧ ep.csrfOk req = false)
    (hstrict : trailingSlash = .strict := by rfl) :
    ((Router.of subs proxy trailingSlash cors rateLimit liveCheckSession).decide req).isDone = true := by
  refine forall_mutating_routes _ req hmut (forall_mem_of fun sub hsub ep hep hm => ?_)
  rw [normalizeReq_strict _ req hstrict] at hm ⊢
  exact .inr (hsubs sub hsub ep hep hm)

end Router

/-! ## Shared CSRF, anonymous CSRF, prefix stripping, rate-limit, and non-shadowing dispatch soundness -/

section SharedPolicy

variable {U : Type}

/-- `defaultCheckCsrf` fails closed when `origin` is unset for anonymous or cookie-authenticated
requests. -/
theorem defaultCheckCsrf_none_origin (keys : Option Auth.Keys) (anonCsrf : Option AnonCsrf.Config)
    (csrf : CsrfNames) (req : Request) (auth : Option (AuthenticatedAs U))
    (hnotBearer : auth.all (·.viaCookie) = true) :
    defaultCheckCsrf keys none anonCsrf csrf req auth = false := by
  cases auth with
  | none => simp [defaultCheckCsrf]
  | some a =>
    simp only [Option.all_some, AuthenticatedAs.viaCookie] at hnotBearer
    cases hs : a.source with
    | header => simp [hs, Auth.Source.isCookie] at hnotBearer
    | cookie _ => simp [defaultCheckCsrf, hs]

/-- Non-cookie credentials (`viaCookie = false`, e.g. Bearer tokens) are not subject to browser
CSRF checks. -/
theorem defaultCheckCsrf_bearer (keys : Option Auth.Keys) (origin : Option String)
    (anonCsrf : Option AnonCsrf.Config) (csrf : CsrfNames) (req : Request)
    {a : AuthenticatedAs U} (hbearer : a.viaCookie = false) :
    defaultCheckCsrf keys origin anonCsrf csrf req (some a) = true := by
  cases hs : a.source with
  | header => simp [defaultCheckCsrf, hs]
  | cookie _ => simp [AuthenticatedAs.viaCookie, Auth.Source.isCookie, hs] at hbearer

/-- `defaultCheckCsrf` fails closed for cookie-authenticated requests when `keys` is unset. -/
theorem defaultCheckCsrf_cookie_none_keys (origin : Option String)
    (anonCsrf : Option AnonCsrf.Config) (csrf : CsrfNames) (req : Request)
    {a : AuthenticatedAs U} (hcookie : a.viaCookie = true) :
    defaultCheckCsrf none origin anonCsrf csrf req (some a) = false := by
  cases hs : a.source with
  | header => simp [AuthenticatedAs.viaCookie, Auth.Source.isCookie, hs] at hcookie
  | cookie _ => simp [defaultCheckCsrf, hs]

/-- `defaultCheckCsrf` fails closed for anonymous and cookie-authenticated requests when both
`Origin` and `Sec-Fetch-Site` headers are absent. -/
theorem defaultCheckCsrf_missing_origin_headers (keys : Option Auth.Keys) (origin : Option String)
    (anonCsrf : Option AnonCsrf.Config) (csrf : CsrfNames) (req : Request)
    (auth : Option (AuthenticatedAs U)) (hnotBearer : auth.all (·.viaCookie) = true)
    (ho : req.headerValues "origin" = []) (hs : req.headerValues "sec-fetch-site" = []) :
    defaultCheckCsrf keys origin anonCsrf csrf req auth = false := by
  have hsame : ∀ o, req.sameOrigin o = false := fun o => by
    simp [Request.sameOrigin, ho, hs]
  cases auth with
  | none => cases origin <;> simp [defaultCheckCsrf, hsame]
  | some a =>
    simp only [Option.all_some, AuthenticatedAs.viaCookie] at hnotBearer
    cases hsrc : a.source with
    | header => simp [hsrc, Auth.Source.isCookie] at hnotBearer
    | cookie _ => cases origin <;> simp [defaultCheckCsrf, hsrc, hsame]

/-- `defaultCheckCsrf` fails closed for anonymous requests when `anonCsrf` is configured without
signing `keys`. -/
theorem defaultCheckCsrf_anon_none_keys (origin : Option String) (cfg : AnonCsrf.Config)
    (csrf : CsrfNames) (req : Request) :
    defaultCheckCsrf (U := U) none origin (some cfg) csrf req none = false := by
  simp [defaultCheckCsrf]

/-- `defaultCheckCsrf` fails closed for anonymous requests when `anonCsrf` is configured and the
request lacks the anonymous CSRF cookie. -/
theorem defaultCheckCsrf_anon_missing_cookie (keys : Option Auth.Keys) (origin : Option String)
    (cfg : AnonCsrf.Config) (csrf : CsrfNames) (req : Request)
    (hnoCookie : req.cookie? (AnonCsrf.cookieName cfg) = none) :
    defaultCheckCsrf (U := U) keys origin (some cfg) csrf req none = false := by
  simp only [defaultCheckCsrf]
  cases keys with
  | none => simp
  | some keys =>
    simp only
    cases hsup : csrf.supplied? req with
    | none => simp
    | some tok => simp [AnonCsrf.verify, hnoCookie]

/-- **A request not of the origin fails the default CSRF check**, whoever it is made as, unless
its credential came in a header (an API token, which a browser does not send of itself). -/
theorem defaultCheckCsrf_cross_origin (keys : Option Auth.Keys) {o : String}
    (anonCsrf : Option AnonCsrf.Config) (csrf : CsrfNames) {req : Request}
    {auth : Option (AuthenticatedAs U)} (hbad : req.sameOrigin o = false)
    (hnotBearer : auth.all (·.viaCookie) = true) :
    defaultCheckCsrf keys (some o) anonCsrf csrf req auth = false := by
  cases auth with
  | none => simp [defaultCheckCsrf, hbad]
  | some a =>
    simp only [Option.all_some, AuthenticatedAs.viaCookie] at hnotBearer
    cases hs : a.source with
    | header => simp [hs, Auth.Source.isCookie] at hnotBearer
    | cookie _ => simp [defaultCheckCsrf, hs, hbad]

/-- **A session's request without its session's form token fails the default CSRF check**: a
credential from the cookie of session `key` needs a supplied token (`CsrfNames.supplied?`) that
`Auth.checkForm` accepts for `key`, whatever the request's origin. -/
theorem defaultCheckCsrf_cookie_token {keys : Auth.Keys} (origin : Option String)
    (anonCsrf : Option AnonCsrf.Config) (csrf : CsrfNames) {req : Request}
    {a : AuthenticatedAs U} {key : String} (hsrc : a.source = .cookie key)
    (htok : ∀ tok, csrf.supplied? req = some tok → Auth.checkForm keys key tok = false) :
    defaultCheckCsrf (some keys) origin anonCsrf csrf req (some a) = false := by
  simp only [defaultCheckCsrf, hsrc]
  cases ht : csrf.supplied? req with
  | none => simp
  | some tok => simp [htok tok ht]

section Scheme

variable {Cred : Type} (scheme : AuthScheme S U E Cred) (req : Request)

/-- A scheme without `customCheckCsrf` checks CSRF with `defaultCheckCsrf` over its own fields. -/
theorem AuthScheme.checkCsrf_eq_default (hc : scheme.customCheckCsrf = none)
    (auth : Option (AuthenticatedAs Cred)) :
    scheme.checkCsrf req auth = defaultCheckCsrf scheme.keys scheme.origin scheme.anonCsrf
      scheme.csrf req auth := by
  simp [AuthScheme.checkCsrf, hc]

/-- `checkCsrf` fails closed when `AuthScheme.origin` is unset for anonymous or cookie-authenticated
requests. -/
theorem checkCsrf_none_origin (hc : scheme.customCheckCsrf = none) (h : scheme.origin = none)
    (auth : Option (AuthenticatedAs Cred)) (hnotBearer : auth.all (·.viaCookie) = true) :
    scheme.checkCsrf req auth = false := by
  rw [scheme.checkCsrf_eq_default req hc, h]
  exact defaultCheckCsrf_none_origin _ _ _ _ _ hnotBearer

/-- Non-cookie credentials (`viaCookie = false`, e.g. Bearer tokens) are not subject to browser
CSRF checks. -/
theorem checkCsrf_bearer (hc : scheme.customCheckCsrf = none) {a : AuthenticatedAs Cred}
    (hbearer : a.viaCookie = false) : scheme.checkCsrf req (some a) = true := by
  rw [scheme.checkCsrf_eq_default req hc]
  exact defaultCheckCsrf_bearer _ _ _ _ _ hbearer

/-- `checkCsrf` fails closed for cookie-authenticated requests when `AuthScheme.keys` is unset. -/
theorem checkCsrf_cookie_none_keys (hc : scheme.customCheckCsrf = none) {a : AuthenticatedAs Cred}
    (hcookie : a.viaCookie = true) (hk : scheme.keys = none) :
    scheme.checkCsrf req (some a) = false := by
  rw [scheme.checkCsrf_eq_default req hc, hk]
  exact defaultCheckCsrf_cookie_none_keys _ _ _ _ hcookie

/-- `checkCsrf` fails closed for anonymous and cookie-authenticated requests when both `Origin`
and `Sec-Fetch-Site` headers are absent. -/
theorem checkCsrf_missing_origin_headers (hc : scheme.customCheckCsrf = none)
    (auth : Option (AuthenticatedAs Cred)) (hnotBearer : auth.all (·.viaCookie) = true)
    (ho : req.headerValues "origin" = []) (hs : req.headerValues "sec-fetch-site" = []) :
    scheme.checkCsrf req auth = false := by
  rw [scheme.checkCsrf_eq_default req hc]
  exact defaultCheckCsrf_missing_origin_headers _ _ _ _ _ _ hnotBearer ho hs

/-- `checkCsrf` fails closed for anonymous requests when `anonCsrf` is configured without signing
`keys`. -/
theorem checkCsrf_anon_none_keys (hc : scheme.customCheckCsrf = none) {cfg : AnonCsrf.Config}
    (hcfg : scheme.anonCsrf = some cfg) (hk : scheme.keys = none) :
    scheme.checkCsrf req none = false := by
  rw [scheme.checkCsrf_eq_default req hc, hcfg, hk]
  exact defaultCheckCsrf_anon_none_keys _ _ _ _

/-- `checkCsrf` fails closed for anonymous requests when `anonCsrf` is configured and the request
lacks the anonymous CSRF cookie. -/
theorem checkCsrf_anon_missing_cookie (hc : scheme.customCheckCsrf = none) {cfg : AnonCsrf.Config}
    (hcfg : scheme.anonCsrf = some cfg)
    (hnoCookie : req.cookie? (AnonCsrf.cookieName cfg) = none) :
    scheme.checkCsrf req none = false := by
  rw [scheme.checkCsrf_eq_default req hc, hcfg]
  exact defaultCheckCsrf_anon_missing_cookie _ _ _ _ _ hnoCookie

/-- What a scheme extracts from a request is what its `verify` read, from where it read it. -/
theorem AuthScheme.extract_of_verify {v : Auth.Verified Cred}
    (h : scheme.verify (req.arrived_ms / 1000) req = some v) :
    ∃ a, scheme.extract req = some a ∧ a.user = v.cred ∧ a.source = v.source := by
  simp [AuthScheme.extract, h]

/-- What a scheme extracts is what its `verify` read, from where it read it, and nothing else. -/
theorem AuthScheme.extract_eq_some {a : AuthenticatedAs Cred} (h : scheme.extract req = some a) :
    ∃ v, scheme.verify (req.arrived_ms / 1000) req = some v ∧ a.user = v.cred ∧ a.source = v.source := by
  simp only [AuthScheme.extract, Option.map_eq_some_iff] at h
  obtain ⟨v, hv, rfl⟩ := h
  exact ⟨v, hv, rfl, rfl⟩

/-- A scheme whose `verify` reads credentials only from cookies extracts none from a header. -/
theorem AuthScheme.extract_viaCookie
    (hcookie : ∀ now_s r v, scheme.verify now_s r = some v → v.source.isCookie = true) :
    (scheme.extract req).all (·.viaCookie) = true := by
  cases h : scheme.verify (req.arrived_ms / 1000) req with
  | none => simp [AuthScheme.extract, h]
  | some v => simpa [AuthScheme.extract, h, AuthenticatedAs.viaCookie] using hcookie _ _ v h

/-- **A request not of the scheme's origin fails its CSRF check** (`defaultCheckCsrf_cross_origin`),
for a scheme with the default check and `origin`, unless its credential came in a header. -/
theorem AuthScheme.checkCsrf_cross_origin (hc : scheme.customCheckCsrf = none) {o : String}
    (horigin : scheme.origin = some o) (hbad : req.sameOrigin o = false)
    {auth : Option (AuthenticatedAs Cred)} (hnotBearer : auth.all (·.viaCookie) = true) :
    scheme.checkCsrf req auth = false := by
  rw [scheme.checkCsrf_eq_default req hc, horigin]
  exact defaultCheckCsrf_cross_origin _ _ _ hbad hnotBearer

/-- **A session's request without its session's form token fails the scheme's CSRF check**
(`defaultCheckCsrf_cookie_token`), for a scheme with the default check and signing `keys`. -/
theorem AuthScheme.checkCsrf_cookie_token (hc : scheme.customCheckCsrf = none) {keys : Auth.Keys}
    (hkeys : scheme.keys = some keys) {a : AuthenticatedAs Cred} {key : String}
    (hsrc : a.source = .cookie key)
    (htok : ∀ tok, scheme.csrf.supplied? req = some tok → Auth.checkForm keys key tok = false) :
    scheme.checkCsrf req (some a) = false := by
  rw [scheme.checkCsrf_eq_default req hc, hkeys]
  exact defaultCheckCsrf_cookie_token _ _ _ hsrc htok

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

/-! ## Decidable route disjointness and non-shadowing link dispatch -/

namespace MountedEndpoint

/-- Two `disjoint` mounted endpoints never match the same HTTP request. -/
theorem disjoint_sound {e₁ e₂ : MountedEndpoint S E Cmd C A L}
    (hd : e₁.disjoint e₂ = true) (req : Request) :
    e₁.matchesReq req = false ∨ e₂.matchesReq req = false := by
  cases hm₁ : e₁.matchesReq req with
  | false => left; rfl
  | true =>
    cases hm₂ : e₂.matchesReq req with
    | false => right; rfl
    | true =>
      obtain ⟨hmethod₁, hacc₁⟩ := e₁.fitsPattern req hm₁
      obtain ⟨hmethod₂, hacc₂⟩ := e₂.fitsPattern req hm₂
      simp only [disjoint, Bool.or_eq_true, bne_iff_ne] at hd
      rcases hd with hne | hpat
      · exact absurd (hmethod₁.symm.trans hmethod₂) hne
      · rcases PathPat.disjoint_sound hpat req.path with hno | hno
        · rw [hacc₁] at hno; cases hno
        · rw [hacc₂] at hno; cases hno

end MountedEndpoint

namespace Router

private theorem findSome?_of_pairwiseDisjoint (cfg : TrustedProxyConfig) (req : Request) :
    ∀ (eps : List (MountedEndpoint S E Cmd C A L)),
      MountedEndpoint.pairwiseDisjoint eps = true →
      ∀ {ep : MountedEndpoint S E Cmd C A L} {eff : RouteM.Of S E Cmd C A L (RouteResult S E Cmd C A L)},
        ep ∈ eps → ep.run cfg req = some eff →
        (eps.findSome? fun e => (e.run cfg req).map (e, ·)) = some (ep, eff)
  | [], _, _, _, hmem, _ => nomatch hmem
  | head :: tail, hpd, ep, eff, hmem, hrun => by
    simp only [MountedEndpoint.pairwiseDisjoint, Bool.and_eq_true, List.all_eq_true] at hpd
    obtain ⟨hheadAll, htailPd⟩ := hpd
    rcases List.mem_cons.mp hmem with rfl | hmemTail
    · simp [hrun]
    · have hdisj : head.disjoint ep = true := hheadAll ep hmemTail
      have hmEp : ep.matchesReq req = true := by
        rw [← ep.run_some_iff cfg req, hrun]; rfl
      rcases MountedEndpoint.disjoint_sound hdisj req with hmHead | hmEpFalse
      · have hheadNone : head.run cfg req = none := by
          cases hr : head.run cfg req with
          | none => rfl
          | some _ =>
            have hiff := head.run_some_iff cfg req
            rw [hr] at hiff
            simp [hmHead] at hiff
        simp [List.findSome?, hheadNone,
          findSome?_of_pairwiseDisjoint cfg req tail htailPd hmemTail hrun]
      · rw [hmEp] at hmEpFalse; cases hmEpFalse

/-- **No-shadowing endpoint lookup (`Router.findEndpoint_of_mem`)**: in any router satisfying
`router.routesDisjoint = true`, a matching mounted endpoint `ep ∈ router.endpoints` is always
selected by `router.findEndpoint`, regardless of how many endpoints precede it. -/
theorem findEndpoint_of_mem (router : Router S E Cmd C A L) (req : Request)
    (hdisj : router.routesDisjoint = true)
    {ep : MountedEndpoint S E Cmd C A L} {eff : RouteM.Of S E Cmd C A L (RouteResult S E Cmd C A L)}
    (hmem : ep ∈ router.endpoints)
    (hrun : ep.run router.proxy (router.normalizeReq req) = some eff) :
    router.findEndpoint req = some (ep, eff) := by
  simp only [Router.routesDisjoint, Bool.and_eq_true] at hdisj
  unfold Router.findEndpoint
  dsimp only
  rw [findSome?_of_pairwiseDisjoint router.proxy (router.normalizeReq req) router.endpoints hdisj.2 hmem hrun]

private theorem preflight?_none_of_ne_options (cfg : Option Cors.Config) (req : Request)
    (hne : req.method ≠ .options) :
    cfg.bind (·.preflight? req) = none := by
  cases cfg with
  | none => rfl
  | some c =>
    have hbeq : (req.method == .options) = false := beq_eq_false_iff_ne.mpr hne
    simp [Cors.Config.preflight?, Cors.isPreflight, hbeq]

/-- No sub-router answers a CORS preflight to a request that is not `OPTIONS`. -/
theorem subPreflight?_none_of_ne_options (router : Router S E Cmd C A L) (req : Request)
    (hne : req.method ≠ .options) :
    router.subPreflight? req = none := by
  unfold Router.subPreflight?
  rw [List.findSome?_eq_none_iff]
  intro ep _
  split
  · exact preflight?_none_of_ne_options ep.cors req hne
  · rfl

/-- No sub-router answers a CORS preflight in a router none of whose endpoints configures CORS: a
fact of the router's data, computed (`rfl`), for any request. -/
theorem subPreflight?_eq_none (router : Router S E Cmd C A L) (req : Request)
    (hcors : router.endpoints.all (·.cors.isNone) = true) :
    router.subPreflight? req = none := by
  unfold Router.subPreflight?
  rw [List.findSome?_eq_none_iff]
  intro ep hep
  have hnone := List.all_eq_true.mp hcors ep hep
  cases hc : ep.cors with
  | none => simp
  | some _ => simp [hc] at hnone

/-- A strict router with the default method error and no CORS preflights
answers a served path under a disallowed method immediately. -/
theorem default_405 (router : Router S E Cmd C A L) (req : Request)
    (served : router.allowedMethods req.path ≠ [])
    (wrong : req.method ∉ router.allowedMethods req.path)
    (strict : router.trailingSlash = .strict := by rfl)
    (cors : router.cors = none := by rfl)
    (subs : router.endpoints.all (·.cors.isNone) = true := by rfl)
    (standard : router.onMethodNotAllowed = defaultMethodNotAllowed := by rfl) :
    ∃ resp, router.decide req = .done (.response resp) ∧ resp.status = 405 := by
  refine ⟨_, methodNotAllowed_405 router req wrong (by simpa using served)
    (by rw [cors]; rfl) (by rw [strict]; exact TrailingSlashPolicy.redirectTarget?_strict req)
    (subPreflight?_eq_none router req subs), ?_⟩
  simp [cors, standard, Cors.applyOpt]

private theorem findSome?_of_unique (cfg : TrustedProxyConfig) (req : Request) :
    ∀ (eps : List (MountedEndpoint S E Cmd C A L))
      {ep : MountedEndpoint S E Cmd C A L} {eff : RouteM.Of S E Cmd C A L (RouteResult S E Cmd C A L)},
      ep ∈ eps → ep.run cfg req = some eff →
      (∀ e ∈ eps, e.matchesReq req = true → e = ep) →
      (eps.findSome? fun e => (e.run cfg req).map (e, ·)) = some (ep, eff)
  | [], _, _, hmem, _, _ => nomatch hmem
  | head :: tail, ep, eff, hmem, hrun, huniq => by
    cases hr : head.run cfg req with
    | some eff' =>
      have hm : head.matchesReq req = true := by
        rw [← head.run_some_iff cfg req, hr]; rfl
      have heq : head = ep := huniq head List.mem_cons_self hm
      subst heq
      rw [hrun, Option.some.injEq] at hr
      subst hr
      simp [List.findSome?, hrun]
    | none =>
      have hne : ep ≠ head := fun h => by subst h; rw [hrun] at hr; cases hr
      have htail : ep ∈ tail := (List.mem_cons.mp hmem).resolve_left hne
      simp [List.findSome?, hr,
        findSome?_of_unique cfg req tail htail hrun
          (fun e he hm => huniq e (List.mem_cons_of_mem _ he) hm)]

/-- **Unique-endpoint lookup (`Router.findEndpoint_of_unique`)**: when `ep ∈ router.endpoints`
runs on `router.normalizeReq req` and every endpoint in `router.endpoints` matching
`router.normalizeReq req` equals `ep` (no sibling matches), `router.findEndpoint req` selects
`(ep, eff)` directly, without requiring a global `routesDisjoint` check or a `Route` witness. -/
theorem findEndpoint_of_unique (router : Router S E Cmd C A L) (req : Request)
    {ep : MountedEndpoint S E Cmd C A L} {eff : RouteM.Of S E Cmd C A L (RouteResult S E Cmd C A L)}
    (hmem : ep ∈ router.endpoints)
    (hrun : ep.run router.proxy (router.normalizeReq req) = some eff)
    (huniq : ∀ e ∈ router.endpoints, e.matchesReq (router.normalizeReq req) = true → e = ep) :
    router.findEndpoint req = some (ep, eff) := by
  unfold Router.findEndpoint
  dsimp only
  rw [findSome?_of_unique router.proxy (router.normalizeReq req) router.endpoints hmem hrun huniq]

/-- Unfolding `(sub.mountEndpoint e).run cfg req` to `guard` on `e` when `req` strips `sub`'s
prefix and matches non-WebSocket endpoint `e`. -/
theorem _root_.Lanes.Http.SubRouter.mountEndpoint_run_eq {U Env Cred : Type}
    (sub : SubRouter S E Cmd U Env C A Cred L) (e : Endpoint S E Cmd U Env C A L)
    (cfg : TrustedProxyConfig) (req : Request) {rest : List String}
    {fn : (Request → Nat → String → Response) → Ctx Env → Option (AuthenticatedAs U) →
      RouteM.Of S E Cmd C A L (RouteResult S E Cmd C A L)}
    (hstrip : Endpoint.stripPrefix sub.prefixSegs req.path = some rest)
    (hmatch : e.match? { req with path := rest } = some fn)
    (hnotWs : (e.kind == .ws) = false := by rfl) :
    (sub.mountEndpoint e).run cfg req =
      some ((guard sub.auth e.auth ((e.policy.or sub.defaultPolicy).getD {}) e.authz
        sub.formatError (sub.auth.context cfg req sub.env) (sub.auth.extract req)
        (fn sub.formatError (sub.auth.context cfg req sub.env))).mapResponse
        (fun part resp => Cache.respond e.auth ((e.policy.or sub.defaultPolicy).getD {}).cache req part
          (Cors.applyOpt sub.cors req (sub.middleware req resp)))) := by
  simp [SubRouter.mountEndpoint, hstrip, hmatch, hnotWs]

/-- **Unique-endpoint dispatch (`Router.decide_eq_of_unique`)**: when a non-preflight,
non-redirect request matches a unique mounted endpoint `sub.mountEndpoint e ∈ router.endpoints`
(after trailing-slash normalization, with no other endpoint in `router.endpoints` matching),
`router.decide req` reduces directly to `guard` on `e`, wrapped in `sub`'s middleware/CORS and
`router.cors` (if any). -/
theorem decide_eq_of_unique {U Env Cred : Type}
    (router : Router S E Cmd C A L)
    (sub : SubRouter S E Cmd U Env C A Cred L)
    (e : Endpoint S E Cmd U Env C A L) (req : Request)
    {rest : List String}
    {fn : (Request → Nat → String → Response) → Ctx Env → Option (AuthenticatedAs U) →
      RouteM.Of S E Cmd C A L (RouteResult S E Cmd C A L)}
    (hmem : sub.mountEndpoint e ∈ router.endpoints)
    (hstrip : Endpoint.stripPrefix sub.prefixSegs (router.normalizeReq req).path = some rest)
    (hmatch : e.match? { router.normalizeReq req with path := rest } = some fn)
    (huniq : ∀ ep ∈ router.endpoints,
      ep.matchesReq (router.normalizeReq req) = true → ep = sub.mountEndpoint e)
    (hnotWs : (e.kind == .ws) = false := by rfl)
    (hnotPre : router.cors.bind (·.preflight? req) = none := by rfl)
    (hnotRedir : router.trailingSlash.redirectTarget? req = none := by rfl)
    (hnotSubPre : router.subPreflight? req = none := by rfl) :
    router.decide req =
      let normReq := router.normalizeReq req
      let effPolicy := (e.policy.or sub.defaultPolicy).getD {}
      let ctx := sub.auth.context router.proxy normReq sub.env
      let prog :=
        (guard sub.auth e.auth effPolicy e.authz sub.formatError ctx (sub.auth.extract normReq)
          (fn sub.formatError ctx)).mapResponse
          (fun part resp => Cache.respond e.auth effPolicy.cache normReq part
            (Cors.applyOpt sub.cors normReq (sub.middleware normReq resp)))
      match router.cors with
      | none => prog
      | some cfg => prog.mapResponse (fun _ => cfg.apply req) := by
  have hrun := sub.mountEndpoint_run_eq e router.proxy (router.normalizeReq req) hstrip hmatch hnotWs
  have hfind := router.findEndpoint_of_unique req hmem hrun huniq
  exact router.decide_of_findEndpoint req hfind hnotPre hnotRedir hnotSubPre

/-- **End-to-end non-shadowing link dispatch (`Router.decide_link`)**: in a `routesDisjoint` router,
any request targeting a mounted route `(sub.under route).link a` (with `route.method ≠ .options`,
under *any* `TrailingSlashPolicy` and *any* CORS configuration) bypasses shadowing and dispatches
directly to `ep`'s guarded handler. -/
theorem decide_link {U Env Cred α β : Type}
    (router : Router S E Cmd C A L)
    (sub : SubRouter S E Cmd U Env C A Cred L)
    (ep : Endpoint S E Cmd U Env C A L) (route : Route α β) (a : α) (req : Request)
    (hdisj : router.routesDisjoint = true)
    (hmem : sub.mountEndpoint ep ∈ router.endpoints)
    (hmethod : req.method = route.method)
    (hpath : req.path = (sub.under route).path.print a)
    (hnotOpt : route.method ≠ .options := by decide)
    {fn : (Request → Nat → String → Response) → Ctx Env → Option (AuthenticatedAs U) →
      RouteM.Of S E Cmd C A L (RouteResult S E Cmd C A L)}
    (hmatch : ep.match? { req with path := route.path.print a } = some fn)
    (hnotWs : (ep.kind == .ws) = false := by rfl) :
    router.decide req =
      let effPolicy := (ep.policy.or sub.defaultPolicy).getD {}
      let ctx := sub.auth.context router.proxy req sub.env
      let prog :=
        (guard sub.auth ep.auth effPolicy ep.authz sub.formatError ctx (sub.auth.extract req)
          (fn sub.formatError ctx)).mapResponse
          (fun part resp => Cache.respond ep.auth effPolicy.cache req part
            (Cors.applyOpt sub.cors req (sub.middleware req resp)))
      match router.cors with
      | none => prog
      | some cfg => prog.mapResponse (fun _ => cfg.apply req) := by
  have hprint : (sub.under route).path.print a = sub.prefixSegs ++ route.path.print a := by
    simp [SubRouter.under, Route.under, RoutePath.prefixList_print]
  have hclean : ∀ s ∈ req.path, Segment.Clean s := by
    rw [hpath, hprint]
    intro s hs
    rcases List.mem_append.mp hs with hpre | hrp
    · exact sub.prefixClean s hpre
    · exact route.path.clean a s hrp
  have hnorm : router.normalizeReq req = req := by
    cases req
    simp only [Router.normalizeReq]
    congr 1
    exact TrailingSlashPolicy.normalize_of_clean router.trailingSlash _ hclean
  have hredir : router.trailingSlash.redirectTarget? req = none :=
    TrailingSlashPolicy.redirectTarget?_of_clean router.trailingSlash req hclean
  have hreqNotOpt : req.method ≠ .options := hmethod ▸ hnotOpt
  have hpre : router.cors.bind (·.preflight? req) = none :=
    preflight?_none_of_ne_options router.cors req hreqNotOpt
  have hsubPre : router.subPreflight? req = none :=
    subPreflight?_none_of_ne_options router req hreqNotOpt
  have hstrip : Endpoint.stripPrefix sub.prefixSegs req.path = some (route.path.print a) :=
    (stripPrefix_eq_some sub.prefixSegs req.path (route.path.print a)).mpr (hpath.trans hprint)
  have hrun := sub.mountEndpoint_run_eq ep router.proxy req hstrip hmatch hnotWs
  rw [← hnorm] at hrun
  have hfind := router.findEndpoint_of_mem req hdisj hmem hrun
  rw [hnorm] at hfind
  exact router.decide_of_findEndpoint req hfind hpre hredir hsubPre

/-- `Router.decide_link` for `Endpoint.read`: a request for the route's link decides to the
guard around the handler's own program, with a `StoreFault` answered by `sub.formatError`. -/
theorem decide_read_link {U Env Cred α β : Type} {R : Type r_u} [RouteEnd S E Cmd C A L R]
    (router : Router S E Cmd C A L)
    (sub : SubRouter S E Cmd U Env C A Cred L)
    (name : String) (route : Route α β) (access : Access U)
    (handle : In U Env α β access → ReadHandlerM.Of S E C A L R)
    (policy : Option RoutePolicy)
    (hmethodOk : route.method = .get ∨ route.method = .head)
    (a : α) (req : Request)
    (hdisj : router.routesDisjoint = true)
    (hmem : sub.mountEndpoint (Endpoint.read name route access handle policy hmethodOk) ∈
      router.endpoints)
    (hmethod : req.method = route.method)
    (hpath : req.path = (sub.under route).path.print a) :
    router.decide req =
      let effPolicy := (policy.or sub.defaultPolicy).getD {}
      let ctx := sub.auth.context router.proxy req sub.env
      let prog :=
        (guard sub.auth access.readMode effPolicy access.authz sub.formatError ctx (sub.auth.extract req)
          fun auth =>
            match access.resolve auth, route.query.parse req.query with
            | .ok cap, .ok b =>
              (HandlerM.answer (Cmd := Cmd) sub.formatError ctx.request
                (handle { ctx with captures := a, params := b, me := cap })).mapCmd
                (fun c => nomatch c)
            | .ok _, .error msg => .done (.response (sub.formatError ctx.request 400 msg))
            | .error (st, msg), _ => .done (.response (sub.formatError ctx.request st msg))).mapResponse
          (fun part resp => Cache.respond access.readMode effPolicy.cache req part
            (Cors.applyOpt sub.cors req (sub.middleware req resp)))
      match router.cors with
      | none => prog
      | some cfg => prog.mapResponse (fun _ => cfg.apply req) := by
  have hnotOpt : route.method ≠ .options := by
    rcases hmethodOk with h | h <;> rw [h] <;> decide
  have hrm : route.match? { req with path := route.path.print a } =
      some (a, route.query.parse req.query) :=
    route.match?_link a { req with path := route.path.print a } hmethod rfl
  have hmatch : (Endpoint.read (S := S) (E := E) (Cmd := Cmd) name route access handle policy
      hmethodOk).match? { req with path := route.path.print a } =
      some fun formatErr ctx auth =>
        match access.resolve auth, route.query.parse req.query with
        | .ok cap, .ok b =>
          (HandlerM.answer (Cmd := Cmd) formatErr ctx.request
            (handle { ctx with captures := a, params := b, me := cap })).mapCmd (fun c => nomatch c)
        | .ok _, .error msg => .done (.response (formatErr ctx.request 400 msg))
        | .error (st, msg), _ => .done (.response (formatErr ctx.request st msg)) := by
    simp only [Endpoint.read, hrm, Option.map_some, Option.some.injEq]
    funext formatErr ctx auth
    cases access.resolve auth with
    | ok _ => cases route.query.parse req.query <;> rfl
    | error err => rcases err with ⟨_, _⟩; rfl
  exact router.decide_link sub _ route a req hdisj hmem hmethod hpath hnotOpt hmatch

/-! ### `Router.of`: what it gives, for `simp` -/

section Of

variable (subs : List (Mounted S E Cmd C A L)) (proxy : TrustedProxyConfig)
  (trailingSlash : TrailingSlashPolicy) (cors : Option Cors.Config)
  (rateLimit : Option RateLimitPolicy) (liveCheckSession : Option (String → Db.QueryM S E Bool))

/-- The endpoints of `Router.of subs` are those of `subs`, in the order listed. -/
@[simp] theorem of_endpoints :
    (Router.of subs proxy trailingSlash cors rateLimit liveCheckSession).endpoints
      = subs.flatMap (·.endpoints) := rfl

/-- The sub-routers' names of `Router.of subs` are those of `subs`, in the order listed. -/
@[simp] theorem of_subRouters :
    (Router.of subs proxy trailingSlash cors rateLimit liveCheckSession).subRouters
      = subs.map (·.name) := rfl

@[simp] theorem of_proxy :
    (Router.of subs proxy trailingSlash cors rateLimit liveCheckSession).proxy = proxy := rfl

@[simp] theorem of_trailingSlash :
    (Router.of subs proxy trailingSlash cors rateLimit liveCheckSession).trailingSlash
      = trailingSlash := rfl

@[simp] theorem of_cors :
    (Router.of subs proxy trailingSlash cors rateLimit liveCheckSession).cors = cors := rfl

@[simp] theorem of_rateLimit :
    (Router.of subs proxy trailingSlash cors rateLimit liveCheckSession).rateLimit = rateLimit := rfl

@[simp] theorem of_liveCheckSession :
    (Router.of subs proxy trailingSlash cors rateLimit liveCheckSession).liveCheckSession
      = liveCheckSession := rfl

/-- The endpoints of a router of no sub-router: none. -/
theorem mem_of_nil (ep : MountedEndpoint S E Cmd C A L) :
    ep ∈ (Router.of [] proxy trailingSlash cors rateLimit liveCheckSession).endpoints ↔ False := by
  simp

/-- The endpoints of `Router.of (sub :: subs)`: the first sub-router's, then the rest's. With
`mem_of_nil` and `SubRouter.mem_mount`, `simp` turns membership in a router's endpoints into one
case for each sub-router, without unfolding `Router.of`. -/
theorem mem_of_cons (sub : Mounted S E Cmd C A L) (ep : MountedEndpoint S E Cmd C A L) :
    ep ∈ (Router.of (sub :: subs) proxy trailingSlash cors rateLimit liveCheckSession).endpoints ↔
      ep ∈ sub.endpoints ∨
        ep ∈ (Router.of subs proxy trailingSlash cors rateLimit liveCheckSession).endpoints := by
  simp

@[simp] theorem of_notFound :
    (Router.of subs proxy trailingSlash cors rateLimit liveCheckSession).notFound
      = fun req => Http.formatError req 404 "not found" := rfl

@[simp] theorem of_onMethodNotAllowed :
    (Router.of subs proxy trailingSlash cors rateLimit liveCheckSession).onMethodNotAllowed
      = defaultMethodNotAllowed := rfl

end Of

/-- What a server checks of a router before it starts, and `routesDisjoint` holds of: any two
sub-routers listed have different names, whatever their prefixes and their order. -/
theorem pairwise_of_subRoutersDistinct {router : Router S E Cmd C A L}
    (h : router.subRoutersDistinct = true) : router.subRouters.Pairwise (· ≠ ·) := by
  simp only [subRoutersDistinct] at h
  generalize router.subRouters = names at h
  induction names with
  | nil => exact .nil
  | cons name rest ih =>
    simp only [distinctNames, Bool.and_eq_true, List.all_eq_true, bne_iff_ne, ne_eq] at h
    exact .cons (fun b hb e => h.1 b hb e.symm) (ih h.2)

/-- **Each sub-router has a bucket of its own**: in a router that passes the check a server makes
before it starts, no endpoint of one sub-router has the bucket key of an endpoint of another. The
check reads the sub-routers the router holds, so this is of every router that passes it. -/
theorem subRouter_ne_of_subRoutersDistinct {router : Router S E Cmd C A L}
    (h : router.subRoutersDistinct = true) :
    router.subs.Pairwise fun a b =>
      ∀ ea ∈ a.endpoints, ∀ eb ∈ b.endpoints, ea.subRouter ≠ eb.subRouter := by
  have hnames : (router.subs.map (·.name)).Pairwise (· ≠ ·) := pairwise_of_subRoutersDistinct h
  rw [List.pairwise_map] at hnames
  have hown : ∀ a ∈ router.subs, ∀ ea ∈ a.endpoints, ea.subRouter = a.name :=
    fun a _ => a.endpoints_under
  have hmem : router.subs.Pairwise fun a b => a ∈ router.subs ∧ b ∈ router.subs ∧ a.name ≠ b.name :=
    List.pairwise_iff_forall_sublist.mpr fun {a b} hab =>
      ⟨hab.subset (by simp), hab.subset (by simp), List.pairwise_iff_forall_sublist.mp hnames hab⟩
  exact hmem.imp fun {a b} ⟨ha, hb, hne⟩ ea hea eb heb heq =>
    hne ((hown a ha ea hea).symm.trans (heq.trans (hown b hb eb heb)))

private theorem exists_repeat_of_distinctNames_false :
    ∀ {names : List String}, distinctNames names = false → ∃ n ∈ names, 1 < names.count n
  | [], h => by simp [distinctNames] at h
  | n :: rest, h => by
    simp only [distinctNames, Bool.and_eq_false_iff] at h
    rcases h with h | h
    · simp only [List.all_eq_false, bne_iff_ne, ne_eq, Decidable.not_not] at h
      obtain ⟨m, hm, rfl⟩ := h
      exact ⟨m, List.mem_cons_self .., by
        simp only [List.count_cons_self]; have := List.count_pos_iff.mpr hm; omega⟩
    · obtain ⟨m, hm, hc⟩ := exists_repeat_of_distinctNames_false h
      exact ⟨m, List.mem_cons_of_mem _ hm, by
        have : rest.count m ≤ (n :: rest).count m := List.count_le_count_cons; omega⟩

/-- **A router a server does not start on names a sub-router that repeats**: the refusal of
`Http.Site.serveBackend` and `Http.Loopback.send` lists at least one name. -/
theorem repeatedSubRouters_ne_nil {router : Router S E Cmd C A L}
    (h : router.subRoutersDistinct = false) : router.repeatedSubRouters ≠ [] := by
  obtain ⟨n, hn, hc⟩ := exists_repeat_of_distinctNames_false h
  have hf : n ∈ router.subRouters.filter fun name => 1 < router.subRouters.count name := by
    simp [hn, hc]
  unfold repeatedSubRouters
  intro hnil
  have := (List.mem_eraseDups (l := router.subRouters.filter _)).mpr hf
  rw [hnil] at this
  simp at this

theorem subRoutersDistinct_of_routesDisjoint {router : Router S E Cmd C A L}
    (h : router.routesDisjoint = true) : router.subRoutersDistinct = true := by
  simp only [routesDisjoint, Bool.and_eq_true] at h
  exact h.1.1

end Router

/-- Every endpoint of a sub-router mounted is under its name, whatever its prefix: its rate
limit's bucket is the sub-router's. -/
theorem SubRouter.mount_subRouter {U Env Cred : Type} (sub : SubRouter S E Cmd U Env C A Cred L) :
    sub.mount.name = sub.name ∧ ∀ ep ∈ sub.mount.endpoints, ep.subRouter = sub.name :=
  ⟨rfl, sub.mount.endpoints_under⟩

/-! ## An endpoint of a router, without unfolding `SubRouter.mountEndpoint`

Facts a proof about one application's router asks of its endpoints: which requests one can match,
with which scheme it verifies and checks CSRF, and the routes that require a logged-in user as a
check computed from the router. With these, a proof neither unfolds the mounting nor splits the
endpoint list by position, so adding or reordering a route changes no proof. -/

/-- Under the prefix `pre`, every path `Endpoint.stripPrefix pre` strips is accepted by the pattern
of all paths under `pre`. -/
theorem PathPat.accepts_prefixWild {pre path : List String}
    (h : (Endpoint.stripPrefix pre path).isSome = true) :
    (PathPat.prefixWild (pre.map .lit)).accepts path = true := by
  obtain ⟨rest, hrest⟩ := Option.isSome_iff_exists.mp h
  rw [(stripPrefix_eq_some pre path rest).mp hrest]
  have hpre : ∀ pre : List String,
      SegPat.acceptsPrefix (pre.map .lit) (pre ++ rest) = some rest := by
    intro pre
    induction pre with
    | nil => rfl
    | cons s pre ih => simp [SegPat.acceptsPrefix, SegPat.accepts, ih]
  simp [PathPat.accepts, hpre]

/-- An exact literal path pattern accepts `segs` iff `segs = lits`. -/
@[simp] theorem PathPat.accepts_exact_lit (lits segs : List String) :
    (PathPat.exact (lits.map .lit)).accepts segs = true ↔ segs = lits := by
  have h : ∀ lits segs : List String,
      SegPat.acceptsPrefix (lits.map .lit) segs = some [] ↔ segs = lits := by
    intro lits
    induction lits with
    | nil =>
      intro segs
      cases segs <;> simp [SegPat.acceptsPrefix]
    | cons l lits ih =>
      intro segs
      cases segs with
      | nil => simp [SegPat.acceptsPrefix]
      | cons s segs =>
        simp only [List.map_cons, SegPat.acceptsPrefix, SegPat.accepts, List.cons.injEq]
        by_cases hs : s = l
        · subst hs; simp [ih]
        · have hbeq : (s == l) = false := beq_eq_false_iff_ne.mpr hs
          simp [hbeq, hs]
  simp [PathPat.accepts, h]

namespace MountedEndpoint

/-- An endpoint matches only requests of its own method. -/
theorem method_of_matchesReq {ep : MountedEndpoint S E Cmd C A L} {req : Request}
    (h : ep.matchesReq req = true) : req.method = ep.method :=
  (ep.fitsPattern req h).1

/-- An endpoint whose path pattern is `PathPat.disjoint` from `pat` matches no request whose path
`pat` accepts: with `pat := .prefixWild (pre.map .lit)` (`PathPat.accepts_prefixWild`), no request
under the prefix `pre`. -/
theorem matchesReq_eq_false_of_disjoint {ep : MountedEndpoint S E Cmd C A L} {pat : PathPat}
    (hd : ep.pathPattern.disjoint pat = true) {req : Request} (hacc : pat.accepts req.path = true) :
    ep.matchesReq req = false := by
  cases hm : ep.matchesReq req with
  | false => rfl
  | true =>
    rcases PathPat.disjoint_sound hd req.path with h | h
    · rw [(ep.fitsPattern req hm).2] at h; cases h
    · rw [hacc] at h; cases h

end MountedEndpoint

namespace SubRouter

variable {U Env Cred : Type} (sub : SubRouter S E Cmd U Env C A Cred L)

/-- An endpoint of a sub-router mounted in `Router.of subs` is one of the router's endpoints. -/
theorem mountEndpoint_mem_of {subs : List (Mounted S E Cmd C A L)} {proxy : TrustedProxyConfig}
    {trailingSlash : TrailingSlashPolicy} {cors : Option Cors.Config}
    {rateLimit : Option RateLimitPolicy} {liveCheckSession : Option (String → Db.QueryM S E Bool)}
    {e : Endpoint S E Cmd U Env C A L} (hsub : sub.mount ∈ subs) (he : e ∈ sub.endpoints) :
    sub.mountEndpoint e ∈
      (Router.of subs proxy trailingSlash cors rateLimit liveCheckSession).endpoints :=
  (Router.mem_of ..).mpr ⟨_, hsub, (SubRouter.mem_mount ..).mpr ⟨e, he, rfl⟩⟩

/-- A mounted endpoint of `sub` matches only requests under `sub`'s prefix. -/
theorem stripPrefix_of_matchesReq {e : Endpoint S E Cmd U Env C A L} {req : Request}
    (h : (sub.mountEndpoint e).matchesReq req = true) :
    (Endpoint.stripPrefix sub.prefixSegs req.path).isSome = true := by
  cases hs : Endpoint.stripPrefix sub.prefixSegs req.path with
  | none => simp [hs] at h
  | some _ => rfl

/-- **A mounted endpoint issues the commands of its handler and no other**, the handler run on
the request's own context: when the handler's program holds `Allowed` as run under `sub`'s
prefix, on the `Ctx` `sub`'s scheme makes of the request (`AuthScheme.context`: its request, the
time it arrived), as whoever the scheme authenticates the request as (for a scheme resolved by a
query, a user that query answers for the request's credential, `AuthScheme.Resolves`), so does
what the mounted endpoint runs. For a guard the handler checks on the request itself, as a
signature. -/
theorem mountEndpoint_commandsHold_ctx (e : Endpoint S E Cmd U Env C A L)
    (Allowed : ∀ {β : Type}, Cmd β → Prop) {cfg : TrustedProxyConfig} {r : Request}
    {eff : RouteM.Of S E Cmd C A L (RouteResult S E Cmd C A L)}
    (hrun : (sub.mountEndpoint e).run cfg r = some eff)
    (hfn : ∀ rest fn auth',
      Endpoint.stripPrefix sub.prefixSegs r.path = some rest →
      (sub.auth.resolve.isDb = false → auth' = sub.auth.authenticate r) →
      (∀ q a, sub.auth.resolve = .db q → auth' = some a →
        AuthScheme.Resolves q (sub.auth.extract r) a) →
      e.match? { r with path := rest } = some fn →
      RouteM.CommandsHold Allowed (fn sub.formatError (sub.auth.context cfg r sub.env) auth')) :
    RouteM.CommandsHold Allowed eff := by
  unfold SubRouter.mountEndpoint at hrun
  simp only [Option.map_eq_some_iff, Option.bind_eq_some_iff] at hrun
  obtain ⟨fn, ⟨r', ⟨rest, hstrip, rfl⟩, hm⟩, rfl⟩ := hrun
  exact RouteM.CommandsHold.mapResponse _
    (guard_commandsHold _ _ _ _ _ _ _ _ Allowed fun auth' hdb _ _ hres => by
      split
      · trivial
      · exact hfn rest fn auth' hstrip hdb hres hm)

/-- **A mounted endpoint issues the commands of its handler and no other**: when the handler's
program holds `Allowed` as run under `sub`'s prefix as whoever `sub`'s scheme authenticates the
request as (for a scheme resolved by a query, a user that query answers for the request's
credential, `AuthScheme.Resolves`), on any context, so does what the mounted endpoint runs
(`mountEndpoint_commandsHold_ctx`, which gives the handler the request's own context). -/
theorem mountEndpoint_commandsHold (e : Endpoint S E Cmd U Env C A L)
    (Allowed : ∀ {β : Type}, Cmd β → Prop) {cfg : TrustedProxyConfig} {r : Request}
    {eff : RouteM.Of S E Cmd C A L (RouteResult S E Cmd C A L)}
    (hrun : (sub.mountEndpoint e).run cfg r = some eff)
    (hfn : ∀ rest fn ctx auth',
      Endpoint.stripPrefix sub.prefixSegs r.path = some rest →
      (sub.auth.resolve.isDb = false → auth' = sub.auth.authenticate r) →
      (∀ q a, sub.auth.resolve = .db q → auth' = some a →
        AuthScheme.Resolves q (sub.auth.extract r) a) →
      e.match? { r with path := rest } = some fn →
      RouteM.CommandsHold Allowed (fn sub.formatError ctx auth')) :
    RouteM.CommandsHold Allowed eff :=
  mountEndpoint_commandsHold_ctx sub e Allowed hrun fun rest fn auth' => hfn rest fn _ auth'

/-- Any property `P` closed under `.done (.response _)`, `mapResponse`, and `.query` holds of a
mounted endpoint's program whenever it holds of the underlying endpoint's matched handler. -/
theorem mountEndpoint_holds (e : Endpoint S E Cmd U Env C A L)
    (P : RouteM.Of S E Cmd C A L (RouteResult S E Cmd C A L) → Prop)
    (hd : ∀ resp, P (.done (.response resp)))
    (hmap : ∀ f p, P p → P (p.mapResponse f))
    (hquery : ∀ {β} (q : Db.QueryM S E β) k, (∀ o, P (k o)) → P (.query q k))
    {cfg : TrustedProxyConfig} {r : Request}
    {eff : RouteM.Of S E Cmd C A L (RouteResult S E Cmd C A L)}
    (hrun : (sub.mountEndpoint e).run cfg r = some eff)
    (hfn : ∀ rest fn ctx auth',
      e.match? { r with path := rest } = some fn → P (fn sub.formatError ctx auth')) :
    P eff := by
  unfold SubRouter.mountEndpoint at hrun
  simp only [Option.map_eq_some_iff, Option.bind_eq_some_iff] at hrun
  obtain ⟨fn, ⟨r', ⟨rest, _, rfl⟩, hm⟩, rfl⟩ := hrun
  refine hmap _ _ ?_
  have hrun' : ∀ auth', P (if (e.kind == .ws && !checkWsOrigin sub.auth ((e.policy.or sub.defaultPolicy).getD {}) r auth') = true
      then .done (.response (sub.auth.onForbidden r))
      else fn sub.formatError (sub.auth.context cfg r sub.env) auth') := fun auth' => by
    split
    · exact hd _
    · exact hfn rest fn _ auth' hm
  have hfin : ∀ auth', P (guard.finalize sub.auth ((e.policy.or sub.defaultPolicy).getD {})
      (sub.auth.context cfg r sub.env)
      (if (e.kind == .ws && !checkWsOrigin sub.auth ((e.policy.or sub.defaultPolicy).getD {}) r auth') = true
        then .done (.response (sub.auth.onForbidden r))
        else fn sub.formatError (sub.auth.context cfg r sub.env) auth')) := fun auth' =>
    hmap _ _ (hrun' auth')
  have hcheck : P (guard.checkAuth sub.auth e.auth ((e.policy.or sub.defaultPolicy).getD {}) e.authz
      sub.formatError (sub.auth.context cfg r sub.env) (sub.auth.extract r)
      fun auth' =>
        if (e.kind == .ws && !checkWsOrigin sub.auth ((e.policy.or sub.defaultPolicy).getD {}) r auth') = true
        then .done (.response (sub.auth.onForbidden r))
        else fn sub.formatError (sub.auth.context cfg r sub.env) auth') := by
    unfold guard.checkAuth
    split
    · exact hd _
    · split
      · exact hd _
      · cases sub.auth.resolve with
        | pure toUser =>
          dsimp only
          cases (sub.auth.extract r).bind (fun x => x.narrow toUser) with
          | none => exact hfin none
          | some a =>
            dsimp only
            split
            · exact hfin (some a)
            · exact hd _
        | db q =>
          dsimp only
          split
          · exact hfin none
          · cases sub.auth.extract r with
            | none => exact hfin none
            | some raw =>
              dsimp only
              refine hquery _ _ fun o => ?_
              unfold guard.afterDbCheck
              cases o with
              | ok res =>
                cases res with
                | none => dsimp only; cases e.auth <;> first | exact hd _ | exact hfin none
                | some u =>
                  dsimp only
                  split
                  · exact hfin _
                  · exact hd _
              | aborted _ => dsimp only; cases e.auth <;> first | exact hd _ | exact hfin none
              | failed _ => dsimp only; cases e.auth <;> first | exact hd _ | exact hfin none
              | unknown _ => dsimp only; cases e.auth <;> first | exact hd _ | exact hfin none
  unfold guard
  split
  · split
    · exact hd _
    · exact hcheck
  · exact hcheck

/-- A mounted endpoint of `sub` verifies a request's credentials with `sub`'s scheme. -/
@[simp] theorem verifyOk_mountEndpoint (e : Endpoint S E Cmd U Env C A L) :
    (sub.mountEndpoint e).verifyOk = sub.auth.verifyOk := rfl

/-- What the endpoints of `sub` reached by a mutating method check: each such endpoint's policy,
its own or the sub-router's default, has `csrf` on. A fact of the sub-router's data, computed
(`by decide` or `rfl`), not proved endpoint by endpoint. -/
def mutatingChecksCsrf : Bool :=
  sub.endpoints.all fun e => !e.method.isMutating || ((e.policy.or sub.defaultPolicy).getD {}).csrf

/-- **CSRF on a mutating request, for every endpoint of a sub-router.** When each endpoint of
`sub` a mutating method reaches checks CSRF (`mutatingChecksCsrf`), a mutating request that one
of them matches and that `sub`'s scheme refuses (`AuthScheme.checkCsrf`) fails that endpoint's
check: the second case `Router.forall_mutating_routes` asks of each endpoint. -/
theorem csrf_of_mem_mount (hcsrf : sub.mutatingChecksCsrf = true)
    {ep : MountedEndpoint S E Cmd C A L} (hep : ep ∈ sub.mount.endpoints) {req : Request}
    (hmut : req.method.isMutating = true) (hm : ep.matchesReq req = true)
    (hfail : sub.auth.checkCsrf req (sub.auth.extract req) = false) :
    ep.policy.csrf = true ∧ ep.csrfOk req = false := by
  obtain ⟨e, he, rfl⟩ := (mem_mount sub ep).mp hep
  have hmeth : req.method = e.method := MountedEndpoint.method_of_matchesReq hm
  have hall := List.all_eq_true.mp hcsrf e he
  rw [← hmeth, hmut] at hall
  exact ⟨by simpa using hall, hfail⟩

/-- Whether `sub` has no endpoints reached by a mutating HTTP method (e.g. a static-asset or
read-only sub-router). Computed by `rfl` / `decide`. -/
def hasNoMutating : Bool :=
  sub.endpoints.all fun e => !e.method.isMutating

/-- A mutating request never matches any endpoint of a sub-router with `hasNoMutating = true`. -/
theorem not_matchesReq_of_hasNoMutating (hno : sub.hasNoMutating = true)
    {ep : MountedEndpoint S E Cmd C A L} (hep : ep ∈ sub.mount.endpoints) {req : Request}
    (hmut : req.method.isMutating = true) (hm : ep.matchesReq req = true) : False := by
  obtain ⟨e, he, rfl⟩ := (mem_mount sub ep).mp hep
  have hmeth : req.method = e.method := MountedEndpoint.method_of_matchesReq hm
  have hall := List.all_eq_true.mp hno e he
  rw [← hmeth, hmut] at hall
  cases hall

end SubRouter

namespace AuthScheme

variable {U Cred : Type} (scheme : AuthScheme S U E Cred)

/-- The context a handler is given holds the request it answers. -/
@[simp] theorem context_request {Env : Type} (proxy : TrustedProxyConfig) (req : Request)
    (env : Env) : (scheme.context proxy req env).request = req := rfl

/-- The context a handler is given holds its sub-router's environment. -/
@[simp] theorem context_env {Env : Type} (proxy : TrustedProxyConfig) (req : Request) (env : Env) :
    (scheme.context proxy req env).env = env := rfl

/-- A scheme that resolves each credential to itself (`resolve := .pure some`, the default)
authenticates a request as it extracts it. -/
theorem authenticate_eq_extract {scheme : AuthScheme S U E U} (h : scheme.resolve = .pure some)
    (req : Request) : scheme.authenticate req = scheme.extract req := by
  unfold authenticate resolvePure
  rw [h]
  cases scheme.extract req with
  | none => rfl
  | some a => cases a; rfl

/-- A request the scheme's `verify` refuses is not verified, whatever the scheme resolves. -/
theorem verifyOk_of_verify_none {req : Request}
    (h : scheme.verify (req.arrived_ms / 1000) req = none) : scheme.verifyOk req = false := by
  unfold verifyOk verifyExtracted extract
  rw [h]
  cases scheme.resolve <;> rfl

/-- Two requests the scheme's `verify` reads alike are verified alike: a scheme that reads only
headers verifies a `HEAD` request as the `GET` it falls back to. -/
theorem verifyOk_congr {r r' : Request}
    (h : scheme.verify (r.arrived_ms / 1000) r = scheme.verify (r'.arrived_ms / 1000) r') :
    scheme.verifyOk r = scheme.verifyOk r' := by
  unfold verifyOk extract
  rw [h]

/-- Two requests the scheme's `verify` reads alike authenticate alike: a scheme that reads only
headers authenticates a `HEAD` request as the `GET` it falls back to. -/
theorem authenticate_congr {r r' : Request}
    (h : scheme.verify (r.arrived_ms / 1000) r = scheme.verify (r'.arrived_ms / 1000) r') :
    scheme.authenticate r = scheme.authenticate r' := by
  unfold authenticate extract
  rw [h]

end AuthScheme

namespace Router

/-- **The routes that require a logged-in user, by name (`Router.auth_required_iff`).** When
`router.requiresExactly names` computes `true`, an endpoint requires a logged-in user exactly when
`names` lists its name. The check is computed from the router (`by decide` or `rfl`): adding or
reordering a route changes no proof, and a new protected route changes `names` alone. -/
theorem auth_required_iff (router : Router S E Cmd C A L) (names : List String)
    (h : router.requiresExactly names = true) :
    ∀ ep ∈ router.endpoints, ep.auth = .required ↔ ep.name ∈ names := by
  intro ep hep
  have hall := List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).1 ep hep
  rw [← List.contains_iff_mem, ← beq_iff_eq (a := ep.auth)]
  revert hall
  cases ep.auth == .required <;> cases names.contains ep.name <;> decide

end Router

end Lanes.Http
