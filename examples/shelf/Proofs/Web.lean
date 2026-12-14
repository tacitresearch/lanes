import Lanes.Proofs
import Shelf.Web
import Proofs.Invariants

/-!
The shelf's router: every command its own routes issue is made as the member signed in.
Nothing executable imports this file.
-/

namespace Shelf.Web

open Lanes Lanes.Db Lanes.Http

/-- Each handler of the shelf's own routes, run as the member `a`, issues commands made as `a`
alone: a page issues none, and each write names the caller. -/
private theorem handlers_as_caller (config : Config) (s : Settings) (a : AuthenticatedAs Member) :
    ∀ e ∈ (shelfSub config s).endpoints, ∀ (r : Http.Request) fn ctx,
      e.match? r = some fn →
      RouteM.CommandsHold (fun c => c.OnlyAs a.user) (fn (shelfSub config s).formatError ctx (some a)) := by
  simp only [shelfSub, List.forall_mem_cons, List.not_mem_nil, false_implies,
    implies_true, and_true]
  and_intros <;> intro r fn ctx hm
  all_goals first
    | exact Endpoint.read_commandsHold _ _ _ _ _ _ _ hm _ _ _
    | exact Endpoint.static_commandsHold _ _ _ hm _ _ _
    | exact Endpoint.write_commandsHold _ _ _ _ _ _ _ hm _ ctx (some a) fun _ _ _ hres => by
        cases hres
        repeat (first
          | exact HandlerM.commandsHold_pure _
          | exact HandlerM.commandsHold_fail _
          | exact HandlerM.commandsHold_call _ _
          | exact HandlerM.commandsHold_total _
          | exact HandlerM.commandsHold_cmd (by simp [ShelfCmd.OnlyAs, ShelfCmd.MadeAs])
          | apply HandlerM.commandsHold_bind
          | split
          | intro _)

/-- **Every command the shelf's own routes issue is made as the member signed in.** For any request
outside the sign-in (`Routes.signInAt`) that `shelfAuth s` authenticates as `a`, every command
`Shelf.Web.router` issues for it, past every answer a store may give a read (`RouteM.Answers`), is
made as no one but `a.user` (`ShelfCmd.OnlyAs`): so the member a
`begin`, `seen` or `delete` is made as, which `commands_isolated` and `begin_stores` speak of,
is the caller, never a member named by the request. -/
theorem commands_as_caller (config : Config) (s : Settings) (signIn : OAuth.SignIn.Config)
    (req : Http.Request) (houtside : Http.Endpoint.stripPrefix Routes.signInAt req.path = none)
    {a : AuthenticatedAs Member} (hauth : (shelfAuth s).authenticate req = some a) :
    RouteM.CommandsHold (fun c => c.OnlyAs a.user) ((router config s signIn).decide req) := by
  refine Router.commands_allowed (router config s signIn) req _ fun ep hmem eff hrun => ?_
  rw [Router.normalizeReq_strict (router config s signIn) req] at hrun
  obtain ⟨r, hrpath, hrauth, hrun⟩ : ∃ r : Http.Request, r.path = req.path ∧
      (shelfAuth s).authenticate r = some a ∧
      ep.run (router config s signIn).proxy r = some eff := by
    rcases hrun with h | ⟨_, h⟩
    · exact ⟨req, rfl, hauth, h⟩
    · exact ⟨{ req with method := .get }, rfl, (AuthScheme.authenticate_congr _ rfl).trans hauth, h⟩
  revert hrun
  refine Router.forall_mem_of (P := fun ep => ep.run _ r = some eff → _) (fun sub hsub ep hep => ?_)
    ep hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hsub
  rcases hsub with rfl | rfl <;> obtain ⟨e, he, rfl⟩ := (SubRouter.mem_mount _ ep).mp hep <;>
    intro hrun
  · refine SubRouter.mountEndpoint_commandsHold _ e _ hrun fun _ fn ctx auth' _ hdb _ hm => ?_
    rw [(hdb rfl).trans hrauth]
    exact handlers_as_caller config s a e he _ fn ctx hm
  · -- No route of the sign-in lives outside `Routes.signInAt`.
    have hm : ((signInSub config s signIn).mountEndpoint e).matchesReq r = true := by
      rw [← MountedEndpoint.run_some_iff _ (router config s signIn).proxy, hrun]; rfl
    have hpre := SubRouter.stripPrefix_of_matchesReq _ hm
    rw [hrpath] at hpre
    simp [signInSub, SubRouter.mapCall, OAuth.subRouter, houtside] at hpre

/-- **No two routes answer one request or share a name, and each sub-router's name is its own**
(the sign-in's included): what a server checks before it starts, proved. -/
theorem router_routesDisjoint (config : Config) (s : Settings) (signIn : OAuth.SignIn.Config) :
    (router config s signIn).routesDisjoint = true := rfl

/-- **Every state-changing request needs the shelf's origin and its session's form token**:
whatever its path, a request of a mutating method that fails `sameOrigin s.origin`, or that
carries a member's session but no form token that checks against it (`Auth.checkForm`), is
answered without a query, a transaction or a call. -/
theorem router_enforces_csrf (config : Config) (s : Settings) (signIn : OAuth.SignIn.Config)
    (req : Request) (hmut : req.method.isMutating = true)
    (hbad : req.sameOrigin s.origin = false ∨
      ∃ who, s.session? (req.arrived_ms / 1000) req = some who ∧
        ∀ tok, (shelfAuth s).csrf.supplied? req = some tok → Auth.checkForm s.keys who.key tok = false) :
    ((router config s signIn).decide req).isDone = true := by
  refine Router.forall_mutating_routes _ req hmut (Router.forall_mem_of fun sub hsub ep hep hm => ?_)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hsub
  rw [Router.normalizeReq_strict (router config s signIn) req] at hm ⊢
  rcases hsub with rfl | rfl
  · refine .inr (SubRouter.csrf_of_mem_mount _ rfl hep hmut hm ?_)
    rcases hbad with hbad | ⟨who, hses, htok⟩
    · exact AuthScheme.checkCsrf_cross_origin _ req rfl rfl hbad
        (AuthScheme.extract_viaCookie _ req fun _ _ v h => by
          simp only [shelfSub, shelfAuth, Option.map_eq_some_iff] at h
          obtain ⟨_, -, rfl⟩ := h
          rfl)
    · obtain ⟨a, hx, -, hsrc⟩ := AuthScheme.extract_of_verify (shelfSub config s).auth req
        (v := { cred := who, source := .cookie who.key }) (by simp [shelfSub, shelfAuth, hses])
      rw [hx]
      exact AuthScheme.checkCsrf_cookie_token _ req rfl rfl hsrc htok
  · -- The sign-in names no origin, so its scheme refuses every mutating request.
    exact .inr (SubRouter.csrf_of_mem_mount _ rfl hep hmut hm
      (checkCsrf_none_origin _ req rfl rfl _ rfl))

/-- **A wrong HTTP method on a route of the shelf's is answered `405 Method Not Allowed`**, naming
the methods the path allows, without a query, a transaction or a call: whatever the path, when
some route answers it and none with the request's method. -/
theorem router_405_on_wrong_method (config : Config) (s : Settings) (signIn : OAuth.SignIn.Config)
    (req : Request) (hallowed : (router config s signIn).allowedMethods req.path ≠ [])
    (hne : req.method ∉ (router config s signIn).allowedMethods req.path) :
    ∃ resp, (router config s signIn).decide req = .done (.response resp) ∧ resp.status = 405 := by
  refine ⟨_, Router.methodNotAllowed_405 _ req hne (by simpa using hallowed)
    (hnotRedir := TrailingSlashPolicy.redirectTarget?_strict req)
    (hnotSubPre := Router.subPreflight?_eq_none _ req rfl), ?_⟩
  simp [router, Cors.applyOpt]

/-- **Every state-changing request needs a session**: whatever its path, a request of a mutating
method whose session cookie seals no member at its arrival (`Settings.session?`) is answered
without a query, a transaction or a call. -/
theorem router_requires_session (config : Config) (s : Settings) (signIn : OAuth.SignIn.Config)
    (req : Request) (hmut : req.method.isMutating = true)
    (hnone : s.session? (req.arrived_ms / 1000) req = none) :
    ((router config s signIn).decide req).isDone = true := by
  refine Router.forall_mutating_routes _ req hmut (Router.forall_mem_of fun sub hsub ep hep hm => ?_)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hsub
  rw [Router.normalizeReq_strict (router config s signIn) req] at hm ⊢
  rcases hsub with rfl | rfl
  · -- Each route of the shelf's a mutating method reaches needs a session: a fact of its data.
    obtain ⟨e, he, rfl⟩ := (SubRouter.mem_mount _ ep).mp hep
    have hall : (shelfSub config s).endpoints.all
        (fun e => !e.method.isMutating || e.auth == .required) = true := rfl
    have hreq := List.all_eq_true.mp hall e he
    have hmeth : req.method = e.method := MountedEndpoint.method_of_matchesReq hm
    rw [← hmeth, hmut] at hreq
    refine .inl ⟨by simpa [SubRouter.mountEndpoint] using hreq, ?_⟩
    simp only [SubRouter.verifyOk_mountEndpoint]
    exact AuthScheme.verifyOk_of_verify_none (shelfSub config s).auth
      (show (s.session? (req.arrived_ms / 1000) req).map _ = none by rw [hnone]; rfl)
  · refine .inr (SubRouter.csrf_of_mem_mount _ rfl hep hmut hm ?_)
    simp [signInSub, SubRouter.mapCall, OAuth.subRouter, AuthScheme.checkCsrf, AuthScheme.extract,
      defaultCheckCsrf]

/-- **The page shows every file the store holds**: run in `Loopback` on any database, the page's
handler for a member ends in a response, not a store fault, and that response is the shelf's
page for the member with the files `listed` reads for the member from the database. -/
theorem home_shows (config : Config) (s : Settings) (names : Http.CsrfNames) (db : ShelfDb)
    (me : AuthenticatedAs Member)
    (at_s : Nat) :
    let lb := Loopback.ofSchema
      (Http.Router.of [] : Http.Router ShelfDb ShelfError Db.NoCmd ShelfCall ShelfReply)
      (fun c => nomatch c) db
    ∃ files, (listed me.user).runQuery lb.moment db = .ok files ∧
      (lb.runProgram (HandlerM.run (home config s names (some me) at_s))).2 =
        .ok (page (ShelfPage config s names me files at_s)).noStore := by
  intro lb
  cases hq : (listed me.user).runQuery lb.moment db with
  | error e => exact nomatch e
  | ok files =>
    refine ⟨files, rfl, ?_⟩
    simp only [lb, home, Loopback.ofSchema] at hq ⊢
    simp [HandlerM.run_total, Loopback.runProgram_query, hq, Db.Workflow.Of.bind, Except.mapError]

/-! ## Members and their sessions -/

/-- **One member is one identity**: two identities are one member only when both their issuers
and their subjects are equal, so one provider's user never signs in as another's of the same
subject. -/
theorem memberOf_inj (a b : OAuth.Identity) :
    memberOf a = memberOf b ↔ a.issuer = b.issuer ∧ a.subject = b.subject := by
  simp [memberOf]

/-- **An identity that is not a member gets no session**: signing in as one that `admits` does not
admit (with `SHELF_MEMBERS` unset, anyone: `admits_nil`) answers `notMember`, which sets no cookie. -/
theorem signedIn_refuses (config : Config) (s : Settings) (who : OAuth.Identity) (arrived_s : Nat)
    (hout : admits config.members who = false) :
    signedIn config s who arrived_s = notMember ∧
      notMember.headers.all (fun h => h.1 != "set-cookie") = true := by
  refine ⟨by simp [signedIn, hout], ?_⟩
  simp [notMember, page, Http.Response.html, Http.Response.ofText]

/-- **A member's sign-in seals the member in the session's cookie**: signing in as an identity
`admits` admits sets the session's cookie (`Settings.session`) that seals its member, good for
`Config.session_s`, and sends it to the shelf (unless the member is too long for a cookie). -/
theorem signedIn_admits (config : Config) (s : Settings) (who : OAuth.Identity) (arrived_s : Nat)
    (hin : admits config.members who = true) {cookie : Cookie}
    (hmake : s.session.make s.keys arrived_s config.session_s.val (memberOf who) = some cookie) :
    signedIn config s who arrived_s =
      (Http.Response.redirect (Routes.home.link ())).setCookie cookie := by
  simp [signedIn, hin, hmake]

end Shelf.Web
