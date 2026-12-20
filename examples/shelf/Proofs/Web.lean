import Lanes.Proofs
import Shelf.Web
import Proofs.Domain
import Proofs.Invariants

/-!
The shelf's router: every command its own routes issue is made as the member signed in, every
session is checked against `ShelfDb.sessions`, and signing out revokes the session row so a copied
cookie is immediately rejected. Nothing executable imports this file.
-/

namespace Shelf.Web

open Lanes Lanes.Db Lanes.Http

/-! ## Session resolution lemmas -/

private theorem shelfAuth_resolve (config : Config) (s : Settings) :
    (shelfAuth config s).resolve =
      .db fun c _ => (sessionUserQuery config c).mapError nofun := rfl

private theorem sessionUserQuery_ok (config : Config) (c : SessionCred) {m : Moment}
    {db : ShelfDb} {u : SessionUser}
    (h : (sessionUserQuery config c).runQuery m db = .ok (some u)) :
    u = c.user ∧ ∃ r, db.sessions.get c.user.session.val = some r ∧ r.user = c.user.member.key ∧
      Auth.Rows.Sessions.SessionRow.live config.sessions r (max c.at_s r.used_s) = true := by
  simp only [sessionUserQuery, Auth.Rows.Sessions.Bound.holder, Config.sessionTable] at h
  rw [DbM.runQuery_map, Auth.Rows.Sessions.holder_runQuery] at h
  cases hr : db.sessions.get c.user.session.val with
  | none => simp [hr, Except.map] at h
  | some r =>
    by_cases hlive : Auth.Rows.Sessions.SessionRow.live config.sessions r (max c.at_s r.used_s) = true
    · by_cases hu : r.user = c.user.member.key
      · simp [hr, hlive, hu, Except.map] at h
        exact ⟨h.symm, r, rfl, hu, hlive⟩
      · simp [hr, hlive, hu, Except.map] at h
    · simp [hr, hlive, Except.map] at h

private theorem sessionAuth_names (config : Config) :
    ∀ (c : SessionCred) (_src : Auth.Source) (m : Moment) (db : ShelfDb) (u : SessionUser),
      ((sessionUserQuery config c).mapError nofun : QueryM ShelfDb ShelfError (Option SessionUser)).runQuery
        m db = .ok (some u) → u = c.user := by
  intro c _ m db u h
  rw [DbM.runQuery_mapError] at h
  cases hq : (sessionUserQuery config c).runQuery m db with
  | error e => exact e.elim
  | ok v =>
    rw [hq] at h
    cases v with
    | none => cases h
    | some u' =>
      cases h
      exact (sessionUserQuery_ok config c hq).1

private theorem shelfAuth_extract_at (config : Config) (s : Settings) {req : Http.Request}
    {raw : AuthenticatedAs SessionCred} (h : (shelfAuth config s).extract req = some raw) :
    raw.user.at_s = Int64.ofNat (req.arrived_ms / 1000) := by
  obtain ⟨v, hv, hu, -⟩ := AuthScheme.extract_eq_some _ _ h
  simp only [shelfAuth, Auth.cookieScheme_verify, Option.map_eq_some_iff] at hv
  obtain ⟨c, _, rfl⟩ := hv
  rw [hu]

/-! ## Caller isolation and session authorization -/

/-- **Every command the shelf's own routes issue is made as the member signed in, and closes no
other session.** For any request outside the sign-in (`Routes.signInAt`), every command
`Shelf.Web.router` issues for it, past every answer a store may give a read (`RouteM.Answers`),
comes from a verified session cookie (`shelfAuth.extract`), is made as no one but that cookie's
member (`ShelfCmd.OnlyAs`), and closes no session other than that cookie's (`ShelfCmd.OnlySession`). -/
theorem commands_as_caller (config : Config) (s : Settings) (signIn : OAuth.SignIn.Config)
    (req : Http.Request) (houtside : Http.Endpoint.stripPrefix Routes.signInAt req.path = none) :
    RouteM.CommandsHold (fun c => ∃ raw, (shelfAuth config s).extract req = some raw ∧
      c.OnlyAs raw.user.user.member ∧ c.OnlySession raw.user.user.session)
      ((router config s signIn).decide req) := by
  refine Router.commands_allowed (router config s signIn) req _ fun ep hmem eff hrun => ?_
  rw [Router.normalizeReq_strict (router config s signIn) req] at hrun
  have hstep : ∀ r, (r = req ∨ r = { req with method := .get }) →
      ep.run (router config s signIn).proxy r = some eff →
      RouteM.CommandsHold (fun c => ∃ raw, (shelfAuth config s).extract req = some raw ∧
        c.OnlyAs raw.user.user.member ∧ c.OnlySession raw.user.user.session) eff := by
    intro r hr hrun'
    revert hrun'
    refine Router.forall_mem_of (P := fun ep => ep.run _ r = some eff → _) (fun sub hsub ep hep => ?_)
      ep hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hsub
    rcases hsub with rfl | rfl <;> obtain ⟨e, he, rfl⟩ := (SubRouter.mem_mount _ ep).mp hep <;>
      intro hrun'
    · have hmat : ((shelfSub config s).mountEndpoint e).matchesReq r = true := by
        rw [← ((shelfSub config s).mountEndpoint e).run_some_iff (router config s signIn).proxy r,
          hrun']; rfl
      have hfit := ((shelfSub config s).mountEndpoint e).fitsPattern r hmat
      refine SubRouter.mountEndpoint_commandsHold _ e _ hrun' fun _ fn ctx auth' _ _ hres hm => ?_
      simp only [shelfSub, List.mem_cons, List.not_mem_nil, or_false] at he
      repeat' rcases he with rfl | he
      all_goals first
        | exact Endpoint.read_commandsHold _ _ _ _ _ _ _ hm _ _ _
        | exact Endpoint.static_commandsHold _ _ _ hm _ _ _
        | (have hreq : r = req := by
             rcases hr with rfl | rfl
             · rfl
             · cases hfit.1
           subst hreq
           refine Endpoint.write_commandsHold _ _ _ _ _ _ _ hm _ ctx auth' fun _ _ cap hcap => ?_
           have hauth : auth' = some cap := by
             cases auth' with
             | none => cases hcap
             | some a => exact (Access.resolve_required _ cap).mp hcap
           obtain ⟨raw, hex, hu⟩ :=
             (hres _ cap (shelfAuth_resolve config s) hauth).names
               (Names := fun c u => u = c.user) (sessionAuth_names config)
           change (shelfAuth config s).extract r = some raw at hex
           try unfold signOut
           repeat (first
             | exact HandlerM.commandsHold_pure _
             | exact HandlerM.commandsHold_fail _
             | exact HandlerM.commandsHold_call _ _
             | exact HandlerM.commandsHold_total _
             | exact HandlerM.commandsHold_cmd ⟨raw, hex, by simp [ShelfCmd.OnlyAs, ShelfCmd.MadeAs, hu],
                 by simp [ShelfCmd.OnlySession, hu]⟩
             | apply HandlerM.commandsHold_bind
             | apply HandlerM.commandsHold_andThen
             | split
             | intro _))
    · have hm : ((signInSub config s signIn).mountEndpoint e).matchesReq r = true := by
        rw [← MountedEndpoint.run_some_iff _ (router config s signIn).proxy, hrun']; rfl
      have hpre := SubRouter.stripPrefix_of_matchesReq _ hm
      have hpath : r.path = req.path := by rcases hr with rfl | rfl <;> rfl
      rw [hpath] at hpre
      simp [signInSub, houtside] at hpre
  rcases hrun with hd | ⟨_, hg⟩
  · exact hstep req (.inl rfl) hd
  · exact hstep { req with method := .get } (.inr rfl) hg

/-- **No two routes answer one request or share a name, and each sub-router's name is its own**
(the sign-in's included): what a server checks before it starts, proved. -/
theorem router_routesDisjoint (config : Config) (s : Settings) (signIn : OAuth.SignIn.Config) :
    (router config s signIn).routesDisjoint = true := rfl

/-- **Every state-changing request needs the shelf's origin and its session's form token**:
whatever its path, a request of a mutating method that fails `sameOrigin s.origin`, or that
carries a session cookie but no form token that checks against it (`Auth.checkForm`), is
answered without a query, a transaction or a call. -/
theorem router_enforces_csrf (config : Config) (s : Settings) (signIn : OAuth.SignIn.Config)
    (req : Request) (hmut : req.method.isMutating = true)
    (hbad : req.sameOrigin s.origin = false ∨
      ∃ claim, s.session.read s.keys (req.arrived_ms / 1000) req = some claim ∧
        ∀ tok, (shelfAuth config s).csrf.supplied? req = some tok →
          Auth.checkForm s.keys claim.key tok = false) :
    ((router config s signIn).decide req).isDone = true :=
  Router.enforces_csrf_of_subrouters req hmut fun sub hsub ep hep hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hsub
    rcases hsub with rfl | rfl
    · refine SubRouter.csrf_of_mem_mount _ rfl hep hmut hm ?_
      rcases hbad with hbad | ⟨claim, hses, htok⟩
      · exact AuthScheme.checkCsrf_cross_origin _ req rfl rfl hbad
          (AuthScheme.extract_viaCookie _ req fun _ _ _ => Auth.cookieScheme_viaCookie)
      · obtain ⟨a, hx, -, hsrc⟩ := AuthScheme.extract_of_verify (shelfSub config s).auth req
          (v := { cred := { user := { member := claim.member, session := claim.session },
                            at_s := Int64.ofNat (req.arrived_ms / 1000) },
                  source := .cookie claim.key })
          (by simp [shelfSub, shelfAuth]; exact ⟨claim, hses, ⟨rfl, rfl⟩, rfl⟩)
        rw [hx]
        exact AuthScheme.checkCsrf_cookie_token _ req rfl rfl hsrc htok
    · -- The sign-in names no origin, so its scheme refuses every mutating request.
      exact SubRouter.csrf_of_mem_mount _ rfl hep hmut hm
        (checkCsrf_none_origin _ req rfl rfl _ rfl)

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
  simp [router]

/-- **Every state-changing request needs a session cookie**: whatever its path, a request of a
mutating method whose session cookie seals no claim at its arrival (`Settings.session`) is
answered without a query, a transaction or a call. -/
theorem router_requires_session (config : Config) (s : Settings) (signIn : OAuth.SignIn.Config)
    (req : Request) (hmut : req.method.isMutating = true)
    (hnone : s.session.read s.keys (req.arrived_ms / 1000) req = none) :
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
      (show (s.session.read s.keys (req.arrived_ms / 1000) req).map _ = none by rw [hnone]; rfl)
  · -- The sign-in names no origin, so its scheme refuses every mutating request.
    exact .inr (SubRouter.csrf_of_mem_mount _ rfl hep hmut hm
      (checkCsrf_none_origin _ req rfl rfl _ rfl))

/-- **Every admitted request has an open, live session row in the database.** Whoever
`shelfAuth config s` admits on any route, by a store that may fail or not answer a read
(`Loopback.FaultsBy`), is the member and session the request's cookie names, read at the request's
arrival time, and that session's row is present in `db.sessions`, belongs to that member, and is
live at that time. -/
theorem shelfAuth_session_open (config : Config) (s : Settings)
    {lb : Loopback ShelfDb ShelfError ShelfCmd ShelfCall ShelfReply}
    {rule : Loopback.FaultRule ShelfDb ShelfError}
    (faults : lb.FaultsBy rule) (req : Http.Request) {me : AuthenticatedAs SessionUser}
    (h : (shelfAuth config s).admittedBy (fun q => lb.runQuery lb.moment lb.db q) req = some me) :
    ∃ raw, (shelfAuth config s).extract req = some raw ∧ me.user = raw.user.user ∧
      raw.user.at_s = Int64.ofNat (req.arrived_ms / 1000) ∧
      ∃ r, lb.db.sessions.get me.user.session.val = some r ∧ r.user = me.user.member.key ∧
        Auth.Rows.Sessions.SessionRow.live config.sessions r (max raw.user.at_s r.used_s) = true := by
  rw [AuthScheme.admittedBy_db (shelfAuth_resolve config s)] at h
  obtain ⟨raw, hraw, hres⟩ := Option.bind_eq_some_iff.mp h
  refine ⟨raw, hraw, ?_⟩
  obtain ⟨u, hok, rfl⟩ := (AuthenticatedAs.resolved_eq_some _ _ _).mp hres
  have hq := faults.ok hok
  rw [DbM.runQuery_mapError] at hq
  cases hq' : (sessionUserQuery config raw.user).runQuery lb.moment lb.db with
  | error e => exact e.elim
  | ok v =>
    rw [hq'] at hq
    cases v with
    | none => cases hq
    | some u' =>
      cases hq
      obtain ⟨rfl, r, hget, huser, hlive⟩ := sessionUserQuery_ok config raw.user hq'
      exact ⟨rfl, shelfAuth_extract_at config s hraw, r, hget, huser, hlive⟩

/-- **Signing out immediately revokes a copied session cookie.** After `closeSession sid` commits
on `db` yielding `db'`, `shelfAuth config s` refuses any request `req` whose sealed cookie names
`sid`, at any arrival time, even when the cookie itself is still cryptographically valid and
unexpired. -/
theorem signOut_revokes_cookie (config : Config) (s : Settings) (sid : SessionId)
    (m : Moment) (ids : Nat → Int64) (i i' : Nat) {db db' : ShelfDb}
    (hclose : (closeSession sid).run m ids i db = .ok ((), db', i'))
    {lb : Loopback ShelfDb ShelfError ShelfCmd ShelfCall ShelfReply}
    {rule : Loopback.FaultRule ShelfDb ShelfError}
    (faults : lb.FaultsBy rule) (hdb : lb.db = db')
    (req : Http.Request) {claim : SessionClaim}
    (hcookie : s.session.read s.keys (req.arrived_ms / 1000) req = some claim)
    (hsid : claim.session = sid) :
    (shelfAuth config s).admittedBy (fun q => lb.runQuery lb.moment lb.db q) req = none := by
  cases hadm : (shelfAuth config s).admittedBy (fun q => lb.runQuery lb.moment lb.db q) req with
  | none => rfl
  | some me =>
    obtain ⟨raw, hraw, huser, -, r, hget, -⟩ := shelfAuth_session_open config s faults req hadm
    obtain ⟨v, hv, hu, -⟩ := AuthScheme.extract_eq_some _ _ hraw
    simp only [shelfAuth, Auth.cookieScheme_verify, hcookie, Option.map_some, Option.some.injEq] at hv
    subst hv
    have hmeSid : me.user.session = sid := by rw [huser, hu, hsid]
    have hnone := (closeSession_revokes config sid 0 m m ids ids i i' 0 hclose).1
    rw [hdb, hmeSid, hnone] at hget
    cases hget

/-- **Signing out closes the caller's session in the database and clears the session cookie.**
`signOut` issues `ShelfCmd.closeSession me.user.session` before redirecting home with
`s.session.clear`. -/
theorem signOut_closes_session (s : Settings) (req : Http.Request)
    (me : AuthenticatedAs SessionUser) :
    ∃ k, HandlerM.run (signOut s req me) = .txn (.closeSession me.user.session) k ∧
      k (.ok ()) = .done (.ok ((Http.Response.redirectFor req Routes.home ()).setCookie s.session.clear)) := by
  simp only [signOut, HandlerM.bind_eq_andThen, HandlerM.run_andThen, HandlerM.run_cmd_eq]
  exact ⟨_, rfl, by simp [HandlerM.run_pure]⟩

/-- **The page shows every file the store holds**: run in `Loopback` on any database, the page's
handler for a member ends in a response, not a store fault, and that response is the shelf's
page for the member with the files `listed` reads for the member from the database. -/
theorem home_shows (config : Config) (s : Settings) (names : Http.CsrfNames) (db : ShelfDb)
    (me : AuthenticatedAs SessionUser)
    (at_s : Nat) :
    let lb := Loopback.ofSchema
      (Http.Router.of [] : Http.Router ShelfDb ShelfError Db.NoCmd ShelfCall ShelfReply)
      (fun c => nomatch c) db
    ∃ files, (listed me.user.member).runQuery lb.moment db = .ok files ∧
      (lb.runProgram (HandlerM.run (home config s names (some me) at_s))).2 =
        .ok (page (ShelfPage config s names me files at_s)).noStore := by
  intro lb
  cases hq : (listed me.user.member).runQuery lb.moment db with
  | error e => exact nomatch e
  | ok files =>
    refine ⟨files, rfl, ?_⟩
    simp only [lb, home] at hq ⊢
    simp [HandlerM.run_total, Loopback.runProgram_query, hq, Except.mapError]

/-! ## Members and their sessions -/

/-- **One member is one identity**: two identities are one member only when both their issuers
and their subjects are equal, so one provider's user never signs in as another's of the same
subject. -/
theorem memberOf_inj (a b : OAuth.Identity) :
    memberOf a = memberOf b ↔ a.issuer = b.issuer ∧ a.subject = b.subject := by
  simp [memberOf]

/-- **An identity that is not a member gets no session**: signing in as one that `admits` does not
admit (with `SHELF_MEMBERS` unset, anyone: `admits_nil`) writes no session row and answers
`notMember`, which sets no cookie. -/
theorem signedIn_refuses (config : Config) (s : Settings) (who : OAuth.Identity) (arrived_s : Nat)
    (hout : admits config.members who = false) :
    HandlerM.run (signedIn config s who arrived_s) = .done (.ok notMember) ∧
      notMember.headers.all (fun h => h.1 != "set-cookie") = true := by
  refine ⟨by simp [signedIn, hout, HandlerM.run_pure], ?_⟩
  simp [notMember, page]

/-- **A member's sign-in opens a session row and seals its id and member in the cookie**: signing
in as an identity `admits` admits issues `ShelfCmd.openSession` for that member at `arrived_s`,
and when it commits with `sid`, sets the session's cookie (`Settings.session`) sealing `sid` and
the member for `Config.session_s`, and sends them to the shelf. -/
theorem signedIn_admits (config : Config) (s : Settings) (who : OAuth.Identity) (arrived_s : Nat)
    (hin : admits config.members who = true) :
    ∃ k, HandlerM.run (signedIn config s who arrived_s) =
      .txn (.openSession (memberOf who) (Int64.ofNat arrived_s)) k ∧
      ∀ (sid : SessionId) (cookie : Cookie),
        s.session.make s.keys arrived_s config.session_s.val { session := sid, member := memberOf who } =
          some cookie →
        k (.ok sid) = .done (.ok ((Http.Response.redirect (Routes.home.link ())).setCookie cookie)) := by
  simp only [signedIn, hin, ↓reduceIte, HandlerM.bind_eq_andThen, HandlerM.run_andThen,
    HandlerM.run_cmd_eq]
  refine ⟨_, rfl, fun sid cookie hmake => ?_⟩
  simp [hmake, HandlerM.run_pure]

end Shelf.Web
