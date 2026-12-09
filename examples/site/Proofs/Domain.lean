import Lanes.Proofs
import Site.Web

/-! Theorems for `Site.Web`: AEAD preference cookie round-trip, same-origin CSRF enforcement, and `Loopback.ofUnit` rendering. -/

namespace Site.Web

open Lanes Lanes.Http

/-- Encrypting `SessionPrefs` with `boxPrefs` and decrypting with `unboxPrefs?` before expiry
recovers the exact preferences. -/
theorem prefs_roundtrip (keys : Auth.Keys) (now_s : Nat) (prefs : SessionPrefs) :
    unboxPrefs? keys now_s (boxPrefs keys now_s prefs) = some prefs := by
  have hlt : now_s < now_s + prefsTtl_s := by unfold prefsTtl_s; omega
  have hdec : SessionPrefs.decode? prefs.encode = some prefs := by
    rcases prefs with ⟨_ | _⟩ <;> decide
  rw [unboxPrefs?, boxPrefs, Auth.unbox?_box keys prefsPurpose hlt prefs.encode prefsScope]
  exact hdec

/-- Every state-changing request failing `sameOrigin origin` is answered immediately without
invoking any handler. -/
theorem router_enforces_csrf (keys : Auth.Keys) (origin : String) (req : Request)
    (hmut : req.method.isMutating = true) (hbad : req.sameOrigin origin = false) :
    ((router keys origin).decide req).isDone = true := by
  refine Router.forall_mutating_routes _ req hmut fun ep hmem hmatch => ?_
  have hnorm : (router keys origin).normalizeReq req = req := by
    simp [router, Router.of, Router.normalizeReq, TrailingSlashPolicy.normalize]
  rw [hnorm] at hmatch ⊢
  simp only [router, Router.of, subRouter, SubRouter.mount,
    List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hmem
  have hne : req.method ≠ .get := fun hg => by simp [hg, Method.isMutating] at hmut
  rcases hmem with rfl | rfl | rfl | rfl
  · simp [Endpoint.read, Endpoint.stripPrefix, TypedRoute.match?, Routes.home, TypedRoute.get, hne] at hmatch
  · simp [Endpoint.read, Endpoint.stripPrefix, TypedRoute.match?, Routes.guide, TypedRoute.get, hne] at hmatch
  · exact .inr ⟨rfl, by simp [AuthScheme.authenticate, defaultCheckCsrf, hbad]⟩
  · simp [Endpoint.static, Endpoint.stripPrefix, Static.serve_non_get _ _ hne] at hmatch

private theorem finalizeResponse_status_body (scheme : AuthScheme Unit Unit String)
    (policy : RoutePolicy) (ctx : Ctx Unit) (r : Response) :
    (finalizeResponse scheme policy ctx r).status = r.status ∧
      (finalizeResponse scheme policy ctx r).body = r.body := by
  let Pres (r' : Response) : Prop := r'.status = r.status ∧ r'.body = r.body
  have hif : ∀ {c : Bool} {a b : Response}, Pres a → Pres b → Pres (if c then a else b) := by
    intro c _ _ ha hb; cases c <;> assumption
  have hclr : ∀ (cfg : Flash.Config) {r₀ : Response}, Pres r₀ → Pres (Flash.clear cfg r₀) := by
    intro cfg r₀ h
    unfold Flash.clear Response.clearCookie Response.setCookie
    exact hif h h
  have h0 : Pres r := ⟨rfl, rfl⟩
  let r1 := if (r.header? "x-content-type-options").isNone then r.noSniff else r
  have hr1 : Pres r1 := hif h0 h0
  let r2 := if (r1.header? "referrer-policy").isNone then r1.sameOriginReferrer else r1
  have hr2 : Pres r2 := hif hr1 hr1
  let r3 := if (r2.header? "content-security-policy").isNone then r2.noFraming else r2
  have hr3 : Pres r3 := hif hr2 hr2
  have hresp :
      Pres (if policy.securityHeaders &&
          (r.header? "content-type").any (·.toLower.startsWith "text/html") then r3 else r) :=
    hif hr3 h0
  unfold finalizeResponse
  dsimp only
  cases ctx.flash <;> cases scheme.flash <;> dsimp only
  · exact hresp
  · exact hresp
  · exact hresp
  · exact hif (hclr _ hresp) hresp

private theorem prepareRequest_get (r : Request) (hm : r.method = .get) :
    (Router.prepareRequest r).method = .get ∧
      (Router.prepareRequest r).path = r.path ∧
      (Router.prepareRequest r).query = r.query ∧
      (Router.prepareRequest r).arrived_ms = r.arrived_ms := by
  have hmp : ∀ r₀ : Request, r₀.method = .get →
      r₀.parseMultipart.method = .get ∧ r₀.parseMultipart.path = r₀.path ∧
        r₀.parseMultipart.query = r₀.query ∧ r₀.parseMultipart.arrived_ms = r₀.arrived_ms := by
    intro r₀ h₀
    unfold Request.parseMultipart
    repeat' (first | exact ⟨h₀, rfl, rfl, rfl⟩ | exact ⟨rfl, rfl, rfl, rfl⟩ | split)
  unfold Router.prepareRequest
  dsimp only
  obtain ⟨h1, h2, h3, h4⟩ := hmp { r with headers := r.headers.map fun (k, v) => (k.toLower, v) } hm
  refine ⟨?_, h2, h3, h4⟩
  unfold Lanes.Form.overrideMethod
  simp [h1]

/-- Running `GET /` in `Loopback.ofUnit` with a valid encrypted preference cookie answers `200` and
renders `HomePage` for those preferences. -/
theorem home_renders (keys : Auth.Keys) (origin : String) (req : Request) (prefs : SessionPrefs)
    (hm : req.method = .get) (hp : req.path = []) (hq : req.query = []) (ha : req.arrived_ms = 0)
    (hcookie :
      let lb := Loopback.ofUnit (router keys origin)
      (Router.prepareRequest { req with arrived_ms := lb.now_ms }).cookie? prefsCookieName =
        some (boxPrefs keys (lb.now_ms / 1000) prefs)) :
    let lb := Loopback.ofUnit (router keys origin)
    (lb.send req).2.status = 200 ∧
      (lb.send req).2.body = (HomePage prefs).document.toUTF8 := by
  dsimp only at hcookie ⊢
  let lb := Loopback.ofUnit (router keys origin)
  let base : Request := { req with arrived_ms := lb.now_ms }
  have hbase :
      { req with arrived_ms := if req.arrived_ms == 0 then lb.now_ms else req.arrived_ms } = base := by
    simp [ha, base]
  have hget := prepareRequest_get base hm
  unfold Loopback.send
  dsimp only
  rw [hbase]
  generalize Router.prepareRequest base = req' at hget hcookie ⊢
  rcases req' with ⟨m, p, q, hdrs, body, arr, peer, mp⟩
  dsimp only [base] at hget
  rw [hp, hq] at hget
  rcases hget with ⟨rfl, rfl, rfl, rfl⟩
  let req₀ : Request :=
    { method := .get, path := [], query := [], headers := hdrs, body, arrived_ms := lb.now_ms,
      peerAddr := peer, parsedMultipart := mp }
  have hread : readPrefs keys (lb.now_ms / 1000) req₀ = prefs := by
    unfold readPrefs
    rw [hcookie, Option.bind_some, prefs_roundtrip, Option.getD_some]
  have heff :
      (lb.execEff ((lb.router.route req₀).eff)).2 =
        finalizeResponse ({ origin := some origin } : AuthScheme Unit Unit String)
          { auth := .any }
          (({ origin := some origin } : AuthScheme Unit Unit String).context {} req₀ ())
          (.html (HomePage prefs).document) := by
    rw [← hread]
    rfl
  change (lb.execEff ((lb.router.route req₀).eff)).2.status = 200 ∧
    (lb.execEff ((lb.router.route req₀).eff)).2.body = (HomePage prefs).document.toUTF8
  rw [heff]
  exact finalizeResponse_status_body _ _ _ _

end Site.Web
