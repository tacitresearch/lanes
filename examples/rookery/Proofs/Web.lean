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
  cases req with | mk method path query headers body arrived =>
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
  cases req with | mk method path query headers body arrived =>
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
  cases req with | mk method path query headers body arrived =>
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
  cases req with | mk method path query headers body arrived =>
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

end Rookery
