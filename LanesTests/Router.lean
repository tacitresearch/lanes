/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lanes
import Lanes.Testing
import Lanes.Proofs

/-!
Tests of the route-centric typed web layer (`Lanes/Web/Http/Router.lean`,
`Lanes/Web/IO/Router.lean`), flash cookies (`Flash.lean`), static assets (`Static.lean`),
typed forms (`Form.lean`), `Dispatch.prepare` single-execution (`#698`), and live SSR hydration (`live.js`).
-/

namespace LanesTests.Router

open scoped Lanes.Testing.VacuousDb

open Lanes Lanes.Db Lanes.Http Std.Async
open scoped Lanes.Html

lanes_data structure Note where
  id : Int64
  author : String
  body : String
  deriving DecidableEq, Repr, Hashable
  table notes key id

lanes_data schema NotesDb where
  notes
  oauthStates : (Auth.Rows.OAuthStates.tableCodec {})

def schema : Sql.Schema := NotesDb.schema

def listQuery : QueryM NotesDb String (List Note) :=
  NotesDb.notesRef.scanWhere .true_ (limit := 50)

def addTxn (author body : String) : TxnM NotesDb String Note := do
  let id ← DbM.freshId
  let note : Note := { id, author, body }
  discard <| NotesDb.notesRef.upsert note
  return note

def testKeys : Auth.Keys := .of (.of "router-test-secret-key-0123456789".toUTF8)
def testOrigin : String := "http://router.test"
def flashCfg : Flash.Config := { secure := false }
def cssAsset : Static.Asset := Static.Asset.ofText ["static", "app.css"] "body{color:#111}"

namespace Routes
def home : Route Unit Unit := .get .root
def create : Route Unit Unit := .post (.seg "items")
def apiCreate : Route Unit Unit := .post ("api" /> .seg "items")
def userPosts : Route Slug Unit := .get ("u" /> .slug </ "posts")
def edgeAdd : Route Unit Unit := .post (.seg "edge-add")
def edgeSecret : Route Unit Unit := .get (.seg "edge-secret")
def flashGo : Route Unit Unit := .post (.seg "flash-go")
end Routes

local instance {S E : Type} [Db.DbState S] : Lanes.CmdKind (Db.TxnM S E) where
  cmdKind _ := "txn"

private structure MockAuthDb where
  users : List (String × String × Bool) := []
  sessions : List (String × String × Bool) := []

local instance : Db.DbState MockAuthDb := .vacuous MockAuthDb

private inductive SimStore where
  | ok | fail | unknown

local instance : Db.DbState SimStore := .vacuous SimStore

private def unstoredRead {S E β : Type} (f : S → β) : @Db.QueryM S (.vacuous S) E β :=
  @Db.DbM.read .read S (.vacuous S) E β β
    (Db.ReadOp.vacuous {
      sql := .count { table := notes.table, where_ := .true_, limit := 0 }
      decode := fun _ => .error "unstored"
      eval := f })
    (@Db.DbM.pure .read S (.vacuous S) E β)

private inductive ChildCall where
  | upper (s : String)

private inductive ParentCall where
  | child (c : ChildCall)
  | ping

private inductive ParentReply where
  | text (s : String)
  | pong

private inductive ChildCmd : Type → Type where
  | bump : ChildCmd Int64

private inductive ParentCmd : Type → Type where
  | bump : ParentCmd Int64
  | clear : ParentCmd Unit

/--
error: could not synthesize default value for parameter '_hmethod' using tactics
---
error: Tactic `decide` proved that the proposition
  Routes.create.method Unit = Method.get ∨ Routes.create.method Unit = Method.head
is false
-/
#guard_msgs in
example : Endpoint Unit String Db.NoCmd Unit :=
  Endpoint.read "reject-post" Routes.create .anon fun _ =>
    return Response.text "unreachable"

/--
error: could not synthesize default value for parameter '_hmethod' using tactics
---
error: Tactic `decide` proved that the proposition
  Routes.home.method Unit ≠ Method.get ∧ Routes.home.method Unit ≠ Method.head
is false
-/
#guard_msgs in
example : Endpoint Unit String (TxnM Unit String) Unit :=
  Endpoint.write "reject-get" Routes.home .anon fun _ =>
    return Response.text "unreachable"

def sessionCookie (user : String) (at_s : Nat := 100) : String :=
  Auth.sign testKeys { name := "session" } (at_s + 3600) user

def authScheme : AuthScheme NotesDb String where
  verify now_s req :=
    if let some tok := req.cookie? "sid" then
      (Auth.verify testKeys { name := "session" } now_s tok).map fun u =>
        { cred := u, source := .cookie u }
    else if let some auth := req.header? "authorization" then
      if auth == "Bearer bot-secret" then
        some { cred := "bot", source := .header }
      else none
    else none
  keys := some testKeys
  origin := some testOrigin
  flash := some flashCfg
  onUnauthenticated req := Response.redirectFor req Routes.home ()

def Page (title : String) (body : Html) : Html :=
  <html lang="en"><head><title>{title}</title></head><body>{body}</body></html>

inductive RouterCall where
  | edgeCompute
  | oauth (c : OAuth.Call)

inductive RouterReply where
  | edgeCompute (tag : String)
  | oauth (r : OAuth.CallReply)

def appSub (scheme : AuthScheme NotesDb String := authScheme) :
    SubRouter NotesDb String (TxnM NotesDb String) String Unit RouterCall RouterReply where
  name := "main"
  auth := scheme
  endpoints := [
    Endpoint.static "css" [cssAsset],
    Endpoint.read "home" Routes.home .anon fun r =>
      HandlerM.live r.request listQuery fun
      | .ok (ns, live) =>
        let content : Html :=
          <div>
            {match r.flash with | some f => <p class="flash">{f}</p> | none => Html.empty}
            <Live of={live} id={.lit "items"} tag="ul">
              {ns.map fun n => <li id={(Html.Id.lit "n").index n.id.toInt}>{n.author}": "{n.body}</li>}
            </Live>
          </div>
        return Response.view r.request (Page "Home") content
      | .error e => return Response.text e 500,
    Endpoint.write "create" Routes.create .required (policy := some { body_max := some 256 })
      fun r =>
      let parse : Form.Parser String := do
        let body ← Form.required "body" "body is required"
        let _ ← Form.check "body" (body.length ≤ 40) "too long"
        return body
      match Form.run parse r.request with
      | .error data =>
        return Response.html (<p>{Form.fieldError data "body"}"|"{data.value "body"}</p>).render 422
      | .ok body => do
        match ← HandlerM.cmd (addTxn r.me.user body) with
        | .ok n =>
          let resp := Response.redirectFor r.request Routes.home ()
          return (Flash.set testKeys flashCfg r.arrived_s s!"Added #{n.id.toInt}" resp).getD resp
        | .error e => return Response.text e 500,
    Endpoint.write "api-create" Routes.apiCreate .required (policy := RoutePolicy.api) fun r =>
      match r.request.text? with
      | some body => do
        match ← HandlerM.cmd (addTxn r.me.user body) with
        | .ok n => return Response.json s!"\{\"id\":{n.id.toInt},\"author\":\"{n.author}\"}" 201
        | .error e => return Response.text e 500
      | none => return Response.text "bad utf8" 400,
    Endpoint.read "user-posts" Routes.userPosts .anon fun r =>
      return Response.text s!"posts:{r.captures.text}",
    Endpoint.write "flash-go" Routes.flashGo .anon (policy := some { csrf := false }) fun r =>
      let to := Response.redirectFor r.request Routes.home ()
      return (Flash.set testKeys flashCfg r.arrived_s "Saved!" to).getD to,
    Endpoint.write "edge-add" Routes.edgeAdd .anon (policy := some { csrf := false }) fun _ => do
      let tag ← match ← HandlerM.call RouterCall.edgeCompute 5000 with
        | .answer (.edgeCompute t) => pure t
        | .answer (.oauth _) | .unknown => pure "unknown"
      match ← HandlerM.cmd (addTxn "edge" tag) with
      | .ok n => return Response.text s!"edge:{n.author}:{n.body}" 201
      | .error e => return Response.text e 500,
    Endpoint.read "edge-secret" Routes.edgeSecret .required fun _ =>
      return Response.text "secret"
  ]

def appRouter : Router NotesDb String (TxnM NotesDb String) RouterCall RouterReply :=
  Router.of [((appSub authScheme)).mount]

def runQueryNotes (m : Moment) (db : NotesDb) (q : QueryM NotesDb String β) : Db.Outcome String β :=
  match q.runQuery m db with
  | .ok a => .ok a
  | .error e => .aborted e

def runCmdNotes (m : Moment) (ids : Nat → Int64) (db : NotesDb) (t : TxnM NotesDb String R) :
    Db.Outcome String (R × NotesDb × Nat) :=
  match t.run m ids 0 db with
  | .ok (r, db', used) => .ok (r, db', used)
  | .error e => .aborted e

def mockRouterCall (_callId : Nat) (req : RouterCall) (_deadline_ms : Nat) : Rpc.Reply RouterReply :=
  match req with
  | .edgeCompute => .answer (.edgeCompute "mock-edge")
  | .oauth _ => .answer (.oauth (.error .unknownProvider))

abbrev NotesLoopback := Loopback NotesDb String (TxnM NotesDb String) RouterCall RouterReply

def startNotesLb (router : Router NotesDb String (TxnM NotesDb String) RouterCall RouterReply)
    (now_ms : Nat := 200_000) : NotesLoopback :=
  { router
    runQuery := fun m db q => runQueryNotes m db q
    runCmd := fun m ids db t => runCmdNotes m ids db t
    outside := Mem.held (Rpc.Fake.stateless fun c => mockRouterCall c.id c.request c.deadline_ms)
    db := NotesDb.empty
    now_ms }

/-! ## A router built by `Router.of`, and a send as the run of its handler -/

/-- A fact about every endpoint of `appRouter`, from `Router.forall_mem_of` and
`SubRouter.mem_mount`: no unfolding of `Router.of` or `SubRouter.mountEndpoint`, and no position
in the list. -/
theorem appRouter_noRateLimit :
    ∀ ep ∈ appRouter.endpoints, ep.rateLimit = none :=
  Router.forall_mem_of fun sub hsub ep hep => by
    obtain rfl : sub = (appSub authScheme).mount := by simpa using hsub
    obtain ⟨_, -, rfl⟩ := (SubRouter.mem_mount _ ep).mp hep
    rfl

/-- The same endpoints, one by one (`Router.mem_of`): each is under its sub-router's name. -/
theorem appRouter_mem {ep : MountedEndpoint NotesDb String (TxnM NotesDb String) RouterCall RouterReply}
    (h : ep ∈ appRouter.endpoints) : ep.subRouter = (appSub authScheme).name := by
  simp only [appRouter, Router.mem_of, List.mem_singleton, exists_eq_left, SubRouter.mem_mount] at h
  obtain ⟨_, -, rfl⟩ := h
  rfl

theorem appRouter_normalizeReq (req : Request) : appRouter.normalizeReq req = req :=
  Router.normalizeReq_strict appRouter req

/-- A request sent to `appRouter` in a loopback is the run of the router's handler for the
prepared request (`Loopback.send_eq_execProgram`). -/
theorem appRouter_send (req : Request) :
    (startNotesLb appRouter).send req = (startNotesLb appRouter).execProgram
      (appRouter.decide (Router.prepareRequest
        { req with arrived_ms := if req.arrived_ms == 0 then 200_000 else req.arrived_ms })) :=
  Loopback.send_eq_execProgram _ req rfl rfl appRouter_noRateLimit

def lbGet (lb : NotesLoopback) (r : Route α Unit) (a : α)
    (headers : List (String × String) := []) : NotesLoopback × Response :=
  lb.send { method := .get, path := r.path.print a, headers }

def lbPostForm (lb : NotesLoopback) (r : Route α Unit) (a : α)
    (fields : List (String × String)) (headers : List (String × String) := []) :
    NotesLoopback × Response :=
  lb.send {
    method := .post, path := r.path.print a
    headers := ("content-type", "application/x-www-form-urlencoded") :: headers
    body := (encodeForm fields).toUTF8 }

def bodyText (r : Response) : String := (String.fromUTF8? r.body).getD ""

/-! ## Proof-kit theorem checks (`decide_enforces_authz_checkDb`, `commands_allowed`,
`Loopback.runProgram_read_congr`, `Check.Service.ofApp_invariant`) -/

inductive CheckDbStore where
  | active (user : String) (isAdmin : Bool)
  | noneSession
  | abortSession
  deriving DecidableEq, Repr

local instance : Db.DbState CheckDbStore := .vacuous CheckDbStore

private def checkDbQuery :
    (String × Bool) → Auth.Source → QueryM CheckDbStore String (Option (String × Bool)) :=
  fun _ _ => do
    match ← unstoredRead (S := CheckDbStore) (E := String) id with
    | .active u adm => return some (u, adm)
    | .noneSession => return none
    | .abortSession => DbM.abort "revoked"

private def checkDbAdminRoute : Route Unit Unit := .get (.seg "db-admin")

private def checkDbAuth : AuthScheme CheckDbStore (String × Bool) where
  verify _ req :=
    if req.headers.any (· == ("authorization", "Bearer s1")) then
      some { cred := ("bob", false), source := .header }
    else none
  resolve := .db checkDbQuery

private def checkDbSub : SubRouter CheckDbStore String Db.NoCmd (String × Bool) where
  name := "checkDb"
  auth := checkDbAuth
  endpoints := [
    Endpoint.read "db-admin" checkDbAdminRoute
      (.role fun (u, adm) => if adm then some u else none)
      (fun r => return Response.text s!"admin:{r.me.user}") (policy := RoutePolicy.api)
  ]

private def checkDbRouter : Router CheckDbStore String Db.NoCmd :=
  Router.of [checkDbSub.mount]

private def checkDbEp : MountedEndpoint CheckDbStore String Db.NoCmd :=
  checkDbSub.mount.endpoints.head (by decide)

private def checkDbReq : Request :=
  { method := .get, path := ["db-admin"], headers := [("authorization", "Bearer s1")] }

theorem checkDbRouter_enforces_authz_checkDb :
    ∃ (β : Type) (q : Db.QueryM CheckDbStore String β)
      (k : Db.Outcome String β →
        RouteM.Of CheckDbStore String Db.NoCmd Empty Empty Mem.None (RouteResult CheckDbStore String Db.NoCmd Empty Empty)),
      checkDbRouter.decide checkDbReq = .query q k ∧
      (∀ m, match q.runQuery m (.active "bob" false) with
        | .ok b =>
          k (.ok b) = .done (.response (checkDbEp.postProcess checkDbReq (checkDbEp.onForbidden checkDbReq)))
        | .error e =>
          k (.aborted e) = .done (.response (checkDbEp.postProcess checkDbReq (checkDbEp.onForbidden checkDbReq)))) ∧
      (∀ m, match q.runQuery m .noneSession with
        | .ok b =>
          k (.ok b) = .done (.response (checkDbEp.postProcess checkDbReq (checkDbEp.onUnauthenticated checkDbReq)))
        | .error e =>
          k (.aborted e) = .done (.response (checkDbEp.postProcess checkDbReq (checkDbEp.onUnauthenticated checkDbReq)))) ∧
      (∀ m, match q.runQuery m .abortSession with
        | .ok b =>
          k (.ok b) = .done (.response (checkDbEp.postProcess checkDbReq (checkDbEp.onUnauthenticated checkDbReq)))
        | .error e =>
          k (.aborted e) = .done (.response (checkDbEp.postProcess checkDbReq (checkDbEp.onUnauthenticated checkDbReq)))) ∧
      (∀ why, k (.failed why) =
        .done (.response (checkDbEp.postProcess checkDbReq (checkDbEp.onDbFailed checkDbReq)))) ∧
      (∀ why, k (.unknown why) =
        .done (.response (checkDbEp.postProcess checkDbReq (checkDbEp.onDbUnknown checkDbReq)))) := by
  have hextract : checkDbAuth.extract checkDbReq = some ⟨("bob", false), .header, ""⟩ := by
    decide
  have hhit : ∃ eff, checkDbRouter.findEndpoint checkDbReq = some (checkDbEp, eff) ∧
      checkDbEp.run checkDbRouter.proxy (checkDbRouter.normalizeReq checkDbReq) = some eff :=
    ⟨_, rfl, rfl⟩
  obtain ⟨eff, hf, hdirect⟩ := hhit
  have hv : checkDbEp.verifyOk (checkDbRouter.normalizeReq checkDbReq) = true := by
    dsimp only [checkDbEp, checkDbSub, SubRouter.mount, SubRouter.mountEndpoint, List.map, List.head,
      checkDbRouter, Router.of, Router.normalizeReq, TrailingSlashPolicy.normalize,
      AuthScheme.verifyOk, AuthScheme.verifyExtracted]
    rw [hextract]
    rfl
  obtain ⟨β, q, k, hdec, hforb, hrev, hfail, hunk⟩ :=
    Router.decide_enforces_authz_checkDb checkDbRouter checkDbReq hf hdirect rfl hv
      (fun _ h => nomatch h) (fun _ h => nomatch h)
  have hres : checkDbAuth.resolve = .db checkDbQuery := rfl
  have hvForb : ∀ m, checkDbEp.checkDbVerdict (.active "bob" false) m checkDbReq = .forbidden := by
    intro m
    dsimp only [checkDbEp, checkDbSub, SubRouter.mount, SubRouter.mountEndpoint, List.map, List.head]
    rw [hres, hextract]
    rfl
  have hvNone : ∀ m, checkDbEp.checkDbVerdict .noneSession m checkDbReq = .revoked := by
    intro m
    dsimp only [checkDbEp, checkDbSub, SubRouter.mount, SubRouter.mountEndpoint, List.map, List.head]
    rw [hres, hextract]
    rfl
  have hvAbort : ∀ m, checkDbEp.checkDbVerdict .abortSession m checkDbReq = .revoked := by
    intro m
    dsimp only [checkDbEp, checkDbSub, SubRouter.mount, SubRouter.mountEndpoint, List.map, List.head]
    rw [hres, hextract]
    rfl
  have hcors : checkDbRouter.cors = none := rfl
  have hnorm : checkDbRouter.normalizeReq checkDbReq = checkDbReq := rfl
  simp only [hcors, hnorm, Cors.applyOpt] at hforb hrev hfail hunk
  refine ⟨β, q, k, hdec, ?_, ?_, ?_, hfail (fun h => nomatch h), hunk (fun h => nomatch h)⟩
  · intro m
    have h := hforb (.active "bob" false) m (hvForb m)
    cases hq : q.runQuery m (.active "bob" false) <;> simpa [hq] using h
  · intro m
    have h := hrev .noneSession m rfl (hvNone m)
    cases hq : q.runQuery m .noneSession <;> simpa [hq] using h
  · intro m
    have h := hrev .abortSession m rfl (hvAbort m)
    cases hq : q.runQuery m .abortSession <;> simpa [hq] using h

lanes_data inductive OwnedCmd : Type → Type where
  | addNote (author body : String) : OwnedCmd Note
  deriving CmdKind

def OwnedBy (caller : Option String) : ∀ {β : Type}, OwnedCmd β → Prop
  | _, .addNote author _ => caller = some author

private def ownedAuth : AuthScheme NotesDb String where
  verify _ req := (req.header? "x-caller").map fun u =>
    { cred := u, source := .header }

private def ownedSub : SubRouter NotesDb String OwnedCmd String where
  name := "owned"
  auth := ownedAuth
  endpoints := [
    Endpoint.static "css" [cssAsset],
    Endpoint.read "home" Routes.home .anon fun _ => do
      let _ ← HandlerM.query listQuery
      return Response.text "home",
    Endpoint.write "create" Routes.create .required (policy := RoutePolicy.api) fun r => do
      let _ ← HandlerM.cmd (.addNote r.me.user (r.request.text?.getD ""))
      return Response.text "ok" 201
  ]

private def ownedRouter : Router NotesDb String OwnedCmd :=
  Router.of [ownedSub.mount]

theorem ownedRouter_commands_allowed (req : Request) :
    RouteM.CommandsHold
      (OwnedBy ((ownedAuth.authenticate req).map (·.user)))
      (ownedRouter.decide req) := by
  refine Router.commands_allowed ownedRouter req _ ?_
  have hnorm : ownedRouter.normalizeReq req = req := by cases req; rfl
  have hstrip : ∀ (x : Request),
      (Endpoint.stripPrefix ([] : List String) x.path).map (fun rest => { x with path := rest }) = some x :=
    fun x => by cases x; rfl
  intro ep hmem eff hrun
  rw [hnorm] at hrun
  simp only [ownedRouter, Router.mem_of, exists_eq_left, SubRouter.mem_mount, ownedSub,
    List.mem_cons, List.not_mem_nil, or_false] at hmem
  obtain ⟨e, he, rfl⟩ := hmem
  rcases he with rfl | rfl | rfl
  · rcases hrun with hd | ⟨_, hd⟩
    · dsimp only [SubRouter.mountEndpoint] at hd
      rw [hstrip req] at hd
      simp only [Option.bind_some, Option.map_eq_some_iff] at hd
      obtain ⟨fn, hm, rfl⟩ := hd
      exact RouteM.CommandsHold.mapResponse _
        (guard_commandsHold _ _ _ _ _ _ _ _ _ fun auth' _ _ _ _ =>
          Endpoint.static_commandsHold "css" [cssAsset] _ hm _ _ auth')
    · dsimp only [SubRouter.mountEndpoint] at hd
      rw [hstrip { req with method := .get }] at hd
      simp only [Option.bind_some, Option.map_eq_some_iff] at hd
      obtain ⟨fn, hm, rfl⟩ := hd
      exact RouteM.CommandsHold.mapResponse _
        (guard_commandsHold _ _ _ _ _ _ _ _ _ fun auth' _ _ _ _ =>
          Endpoint.static_commandsHold "css" [cssAsset] _ hm _ _ auth')
  · rcases hrun with hd | ⟨_, hd⟩
    · dsimp only [SubRouter.mountEndpoint] at hd
      rw [hstrip req] at hd
      simp only [Option.bind_some, Option.map_eq_some_iff] at hd
      obtain ⟨fn, hm, rfl⟩ := hd
      exact RouteM.CommandsHold.mapResponse _
        (guard_commandsHold _ _ _ _ _ _ _ _ _ fun auth' _ _ _ _ =>
          Endpoint.read_commandsHold _ _ _ _ _ _ _ hm _ _ auth')
    · dsimp only [SubRouter.mountEndpoint] at hd
      rw [hstrip { req with method := .get }] at hd
      simp only [Option.bind_some, Option.map_eq_some_iff] at hd
      obtain ⟨fn, hm, rfl⟩ := hd
      exact RouteM.CommandsHold.mapResponse _
        (guard_commandsHold _ _ _ _ _ _ _ _ _ fun auth' _ _ _ _ =>
          Endpoint.read_commandsHold _ _ _ _ _ _ _ hm _ _ auth')
  · rcases hrun with hd | ⟨_, hget⟩
    · dsimp only [SubRouter.mountEndpoint] at hd
      rw [hstrip req] at hd
      simp only [Option.bind_some, Option.map_eq_some_iff] at hd
      obtain ⟨fn, hm, rfl⟩ := hd
      refine RouteM.CommandsHold.mapResponse _
        (guard_commandsHold _ _ _ _ _ _ _ _ _ fun auth' hnoDb hreq _ _ => ?_)
      have hauthEq : auth' = ownedAuth.authenticate req := hnoDb rfl
      obtain ⟨a, ha, _⟩ := hreq rfl
      have hreqAuth : ownedAuth.authenticate req = some a := hauthEq.symm.trans ha
      subst ha
      exact Endpoint.write_commandsHold _ _ _ _ _ _ _ hm _ _ _ fun _ _ cap hcap => by
        cases hcap
        rw [hreqAuth]
        exact HandlerM.commandsHold_bind (HandlerM.commandsHold_cmd rfl)
          fun _ => HandlerM.commandsHold_pure _
    · dsimp only [SubRouter.mountEndpoint] at hget
      rw [hstrip { req with method := .get }] at hget
      simp only [Option.bind_some, Option.map_eq_some_iff] at hget
      obtain ⟨_, hm, _⟩ := hget
      simp [Endpoint.write, Route.match?, Routes.create, Route.post] at hm

/-- A read of note `0`: on the empty database, which the empty store stores, it answers `none`. -/
private def noteZero : QueryM NotesDb String (Option Note) := NotesDb.notesRef.get 0

/-- **`CommandsHold` still sees past a read**: a route that reads note `0` and then adds a note for
`"mallory"` does not hold `OwnedBy none`, since the read's answer on the empty database is one a
store may give (`RouteM.Answers`), whatever `DbState` the schema has. -/
theorem commandsHold_past_read_refuses :
    ¬ RouteM.CommandsHold (S := NotesDb) (E := String) (C := Empty) (A := Empty) (L := Mem.None)
      (α := Unit)
      (OwnedBy none)
      (.query noteZero fun _ =>
        .txn (OwnedCmd.addNote "mallory" "hi") fun (_ : Db.Outcome String Note) => .done ()) := by
  intro h
  have hans : RouteM.Answers noteZero (.ok none) :=
    ⟨{}, NotesDb.empty, rfl⟩
  exact nomatch (h _ hans).1

/-! ### Commands as whom a query-resolved scheme admits (`AuthScheme.Resolves.names`) -/

/-- A scheme resolved by the database: the `x-session` header names a sign-in row, and the scheme
admits the credential's user while that row is there. -/
private def sessionAuth : AuthScheme NotesDb String where
  verify _ req := (req.header? "x-session").map fun s => { cred := s, source := .header }
  resolve := .db fun s _ => (·.map fun _ => s) <$> NotesDb.oauthStatesRef.get s

private def sessionSub : SubRouter NotesDb String OwnedCmd String :=
  { ownedSub with name := "sessions", auth := sessionAuth }

private def sessionRouter : Router NotesDb String OwnedCmd :=
  Router.of [sessionSub.mount]

/-- `sessionAuth`'s query answers, on every state, only the user its credential names. -/
private theorem sessionAuth_names (c : String) (_src : Auth.Source) (m : Moment) (db : NotesDb)
    (u : String)
    (h : ((·.map fun _ => c) <$> NotesDb.oauthStatesRef.get (E := String) c).runQuery m db =
      .ok (some u)) : c = u := by
  rw [DbM.runQuery_map, TableRef.get_runQuery] at h
  cases hg : (NotesDb.oauthStatesRef.getMap db).get c with
  | none =>
    have hg' : db.oauthStates.get c = none := hg
    simp [hg', Except.map] at h
  | some row =>
    simp only [Except.map, Except.ok.injEq, hg, Option.map_some, Option.some.injEq] at h
    exact h

/-- **Commands run as whom the session names, under a scheme resolved by the database.** Every
command `sessionRouter` runs for `req`, past every answer a store may give a read, is the caller's
own: `OwnedBy` the user the request's session names. -/
theorem sessionRouter_commands_as_session (req : Request) :
    RouteM.CommandsHold (OwnedBy ((sessionAuth.extract req).map (·.user)))
      (sessionRouter.decide req) := by
  refine Router.commands_allowed sessionRouter req _ fun ep hmem eff hrun => ?_
  rw [Router.normalizeReq_strict sessionRouter req] at hrun
  obtain ⟨r, hrx, hrun⟩ : ∃ r : Request, sessionAuth.extract r = sessionAuth.extract req ∧
      ep.run sessionRouter.proxy r = some eff := by
    rcases hrun with h | ⟨_, h⟩
    · exact ⟨req, rfl, h⟩
    · exact ⟨{ req with method := .get }, rfl, h⟩
  simp only [sessionRouter, Router.mem_of, List.mem_cons, List.not_mem_nil, or_false,
    exists_eq_left, SubRouter.mem_mount] at hmem
  obtain ⟨e, he, rfl⟩ := hmem
  refine SubRouter.mountEndpoint_commandsHold _ e _ hrun fun _ fn ctx auth' _ _ hres hm => ?_
  simp only [sessionSub, ownedSub, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl
  · exact Endpoint.static_commandsHold _ _ _ hm _ _ _
  · exact Endpoint.read_commandsHold _ _ _ _ _ _ _ hm _ _ _
  · refine Endpoint.write_commandsHold _ _ _ _ _ _ _ hm _ _ _ fun _ _ cap hcap => ?_
    have hauth : auth' = some cap := by
      cases auth' with
      | none => cases hcap
      | some a => simp only [Access.resolve, Except.ok.injEq] at hcap; rw [hcap]
    obtain ⟨raw, hex, hname⟩ := (hres _ cap rfl hauth).names sessionAuth_names
    refine HandlerM.commandsHold_bind (HandlerM.commandsHold_cmd ?_)
      fun _ => HandlerM.commandsHold_pure _
    show (sessionAuth.extract req).map (·.user) = some cap.user
    have hex' : sessionAuth.extract r = some raw := hex
    rw [← hrx, hex', ← hname]
    rfl

def viewerNotesProg (viewer : String) : ReadRouteM NotesDb String Response := do
  let rnd ← RouteM.randomBytes 8
  match ← RouteM.runQuery
      (NotesDb.notesRef.scanWhere (Column.eq notes.col.author viewer) (limit := 20)) with
  | .ok ns => return Response.text s!"{viewer}:{ns.length}:{Bytes.hex rnd.val}"
  | .aborted e | .unknown e => return Response.text e 500
  | .failed e => return Response.text e.describe 503

def viewerNotesLb (db : NotesDb) (commits : Nat) (nextId : Int64) (now_ms : Nat := 5_000) :
    Loopback NotesDb String (TxnM NotesDb String) :=
  { Loopback.ofSchema (Router.of []) id db with commits, nextId, now_ms }

theorem viewerNotesProg_read_congr (viewer : String) (db₁ db₂ : NotesDb)
    (c₁ c₂ : Nat) (id₁ id₂ : Int64) (now_ms : Nat)
    (hvis : db₁.notes.filter (fun n => n.author == viewer) =
            db₂.notes.filter (fun n => n.author == viewer)) :
    ((viewerNotesLb db₁ c₁ id₁ now_ms).runProgram ((viewerNotesProg viewer).mapCmd fun c => nomatch c)).2 =
      ((viewerNotesLb db₂ c₂ id₂ now_ms).runProgram ((viewerNotesProg viewer).mapCmd fun c => nomatch c)).2 :=
  Loopback.runProgram_read_congr
    (viewerNotesLb db₁ c₁ id₁ now_ms) (viewerNotesLb db₂ c₂ id₂ now_ms)
    rfl rfl rfl rfl rfl rfl (viewerNotesProg viewer)
    (fun _ o => by cases o <;> trivial)
    (fun _ => ⟨congrArg Outcome.ok
      (TableMap.scanInOrder_eq_of_filter_eq (OrderBy.pk (t := notes)).before 20 hvis), trivial⟩)

def OfAppInv (s : NotesDb) : Prop :=
  s.notes.Every fun n => n.body.length ≤ 40

instance : DecidablePred OfAppInv :=
  fun s => inferInstanceAs (Decidable (s.notes.Every _))

lanes_data inductive OfAppCmd : Type → Type where
  | addTagged (tag body : String) : OfAppCmd Note
  deriving CmdKind

def runOfAppCmd : ∀ {R : Type}, OfAppCmd R → TxnM NotesDb String R
  | _, .addTagged tag body =>
    let full := tag ++ ":" ++ body
    if full.length ≤ 40 then addTxn "svc" full
    else DbM.abort "too long"

def ofAppWrites : App.Writes NotesDb String OfAppCmd where
  commands := { run := runOfAppCmd }

theorem ofAppWrites_preserves : ofAppWrites.Preserves OfAppInv := by
  refine App.Writes.Preserves.of_commands rfl rfl ?_
  intro _ cmd m db hinv
  cases cmd with
  | addTagged tag body =>
    unfold ofAppWrites runOfAppCmd addTxn
    db_wp
    intro hlen id
    exact TableMap.every_upsert hinv hlen

private def ofAppSub : SubRouter NotesDb String OfAppCmd Unit Unit String String where
  name := "ofApp"
  endpoints := [
    Endpoint.read "count" (.get (.seg "count")) .anon (policy := RoutePolicy.api) fun _ => do
      match ← HandlerM.query (NotesDb.notesRef.countWhere .true_) with
      | .ok n => return Response.text s!"{n}"
      | .error _ => return Response.text "err" 500,
    Endpoint.write "tagged" (.post (.seg "tagged")) .anon (policy := RoutePolicy.api) fun r => do
      let tag ← match ← HandlerM.call "tag?" 500 with
        | .answer t => pure t
        | .unknown => pure "fallback"
      match ← HandlerM.cmd (.addTagged tag (r.request.text?.getD "")) with
      | .ok _ => return Response.text "saved" 201
      | .error msg => return Response.text msg 422
  ]

private def ofAppRouter : Router NotesDb String OfAppCmd String String :=
  Router.of [ofAppSub.mount]

def ofAppSetup (requests : List Request) (faults : Check.Service.Faults := {}) :=
  let C := String
  let A := String
  Check.Service.ofApp (C := C) (A := A) ofAppWrites ofAppRouter NotesDb.empty requests (·.status)
    { faults } (answers := fun _ _ => [.route "v1"])

theorem ofAppSetup_invariant (requests : List Request) (faults : Check.Service.Faults) :
    (Check.Service.model (ofAppSetup requests faults)).toSpec.Invariant (fun s => OfAppInv s.db) :=
  Check.Service.ofApp_invariant ofAppWrites ofAppRouter NotesDb.empty requests (·.status)
    { faults } (Model.Rpc.Server.any _ _) (fun _ _ => [.route "v1"])
    (TableMap.every_empty _) ofAppWrites_preserves

abbrev OfAppState := Check.Service.State
  (Check.Service.AppTask ofAppWrites) NotesDb
  (Check.Service.AppReply ofAppWrites String)
  (Check.Service.AppResult ofAppWrites Nat) Unit
local instance : BEq OfAppState := instBEqOfDecidableEq

private def handlerSub : SubRouter NotesDb String OfAppCmd where
  name := "handler"
  formatError := fun _ st msg => Response.text s!"fmt:{msg}" st
  endpoints := [
    .read "h-count" (.get (.seg "h-count")) .anon fun _ => do
      match ← HandlerM.query (NotesDb.notesRef.countWhere .true_) with
      | .ok n => return Response.text s!"{n}"
      | .error e => return Response.text e 422,
    .read "h-total" (.get (.seg "h-total")) .anon fun _ => do
      let n ← HandlerM.total (NotesDb.notesRef.countWhere .true_)
      return Response.text s!"total:{n}",
    -- A program written out, not by `do`: it commits, then ends in a fault said as `.failed`.
    .write "h-raw" (.post (.seg "h-raw")) .anon (policy := RoutePolicy.api) fun _ =>
      HandlerM.mk (.txn (.addTagged "t" "raw") fun _ => .done (.error .failed)),
    .write "h-twice" (.post (.seg "h-twice")) .anon (policy := RoutePolicy.api) fun _ => do
      let _ ← HandlerM.cmd (.addTagged "t" "first")
      let _ ← HandlerM.cmd (.addTagged "t" "second")
      return Response.text "both" 201,
    .read "h-live" (.get (.seg "h-live")) .anon fun r =>
      HandlerM.live r.request (NotesDb.notesRef.countWhere .true_) fun
        | .ok (n, live) => return Response.text s!"live:{n}:{live.versionHeader.isSome}:{live.route}"
        | .error e => return Response.text s!"{e}" 422,
    .read "h-live-total" (.get (.seg "h-live-total")) .anon fun r =>
      HandlerM.liveTotal r.request (NotesDb.notesRef.countWhere .true_) fun n live =>
        return Response.text s!"live-total:{n}:{live.versionHeader.isSome}",
    .write "h-tagged" (.post (.seg "h-tagged")) .anon (policy := RoutePolicy.api) fun r => do
      match ← HandlerM.cmd (.addTagged "t" (r.request.text?.getD "")) with
      | .ok note => return Response.text s!"saved:{note.body}:{r.params}:{r.captures}" 201
      | .error msg => return Response.text msg 422
  ]

/-- A `do` block's steps are taken by the `andThen` rules alone: its bind is `andThen`. -/
example (fmt : Request → Nat → String → Response) (req : Request) (q : QueryM NotesDb String Nat)
    (f : Except String Nat → ReadHandlerM NotesDb String Response) :
    ∃ k, HandlerM.answer (Cmd := OfAppCmd) fmt req (HandlerM.query q >>= f) = .query q k :=
  ⟨_, by simp only [HandlerM.bind_eq_andThen, HandlerM.answer_eq_answerAfter, HandlerM.answerAfter_andThen_query]; exact rfl⟩

/-- A handler given as one record (`Endpoint.read`, `Endpoint.write`) has its rows or its
abort from `HandlerM`'s helpers, and a store fault is answered by the endpoint with the
sub-router's formatter: `503` when nothing was done, `504` when the outcome is unknown. -/
def handlerTests : List (String × Bool) :=
  let router : Router NotesDb String OfAppCmd := Router.of [handlerSub.mount]
  let lb : Loopback NotesDb String OfAppCmd := Loopback.ofSchema router runOfAppCmd NotesDb.empty
  let count : Request := { method := .get, path := ["h-count"] }
  let total : Request := { method := .get, path := ["h-total"] }
  let tagged (body : String) : Request := { method := .post, path := ["h-tagged"], body := body.toUTF8 }
  let sent (lb : Loopback NotesDb String OfAppCmd) (req : Request) := (lb.send req).2
  let is (resp : Response) (status : Nat) (body : String) := resp.status == status && bodyText resp == body
  let queryFails : Loopback NotesDb String OfAppCmd := { lb with runQuery := fun _ _ _ => .failed .unavailable }
  let queryUnknown : Loopback NotesDb String OfAppCmd := { lb with runQuery := fun _ _ _ => .unknown "timeout" }
  let queryAborts : Loopback NotesDb String OfAppCmd := { lb with runQuery := fun _ _ _ => .aborted "refused" }
  let cmdFails : Loopback NotesDb String OfAppCmd := { lb with runCmd := fun _ _ _ _ => .failed .unavailable }
  let cmdUnknown : Loopback NotesDb String OfAppCmd := { lb with runCmd := fun _ _ _ _ => .unknown "timeout" }
  [ ("handler: a read handler has its rows, and a write handler its command's result and the request's record",
      is (sent lb count) 200 "0" && is (sent lb total) 200 "total:0"
        && is (sent lb (tagged "hi")) 201 "saved:t:hi:():()"
        && is (sent (lb.send (tagged "hi")).1 count) 200 "1"),
    ("handler: an abort is the handler's to answer, from a query and from a command",
      is (sent queryAborts count) 422 "refused"
        && is (sent lb (tagged (String.ofList (List.replicate 50 'x')))) 422 "too long"),
    ("handler: a store that fails is answered 503 by the sub-router's formatter, on a query, a total query and a command",
      is (sent queryFails count) 503 "fmt:temporary error: the request changed nothing; try again"
        && is (sent queryFails total) 503 "fmt:temporary error: the request changed nothing; try again"
        && is (sent cmdFails (tagged "hi")) 503 "fmt:temporary error: the request changed nothing; try again"),
    ("handler: an unknown outcome is answered 504 by the sub-router's formatter, never as saved or refused",
      is (sent queryUnknown count) 504 "fmt:outcome unknown: the request may have taken effect; check before retrying"
        && is (sent queryUnknown total) 504 "fmt:outcome unknown: the request may have taken effect; check before retrying"
        && is (sent cmdUnknown (tagged "hi")) 504 "fmt:outcome unknown: the request may have taken effect; check before retrying"),
    ("handler: a total query whose run aborts all the same is answered 503, not as rows",
      is (sent queryAborts total) 503 "fmt:temporary error: the request changed nothing; try again"),
    ("handler: a live query's answer carries its token's headers, an abort has no token, and a fault is the endpoint's to answer",
      let live : Request := { method := .get, path := ["h-live"] }
      let tok := lb.mint "/h-live" (Version.ofCount lb.commits) []
      is (sent lb live) 200 "live:0:true:/h-live"
        && (sent lb live).headers.length > (sent lb count).headers.length
        && (sent lb live) == tok.applyHeaders (Response.text "live:0:true:/h-live")
        && is (sent queryAborts live) 422 "refused"
        && (sent queryAborts live).headers.length == (sent lb count).headers.length
        && is (sent queryFails live) 503 "fmt:temporary error: the request changed nothing; try again"
        && is (sent queryUnknown live) 504 "fmt:outcome unknown: the request may have taken effect; check before retrying"),
    ("handler: a live query that cannot abort hands its rows on with its token's headers, and its run aborting all the same or a fault is the endpoint's to answer",
      let liveTotal : Request := { method := .get, path := ["h-live-total"] }
      let tok := lb.mint "/h-live-total" (Version.ofCount lb.commits) []
      (sent lb liveTotal) == tok.applyHeaders (Response.text "live-total:0:true")
        && is (sent queryAborts liveTotal) 503 "fmt:temporary error: the request changed nothing; try again"
        && (sent queryAborts liveTotal).headers.length == (sent lb count).headers.length
        && is (sent queryFails liveTotal) 503 "fmt:temporary error: the request changed nothing; try again"
        && is (sent queryUnknown liveTotal) 504 "fmt:outcome unknown: the request may have taken effect; check before retrying"),
    ("handler: a fault after a command committed is answered 504, never as safe to repeat: the command stays committed, and nothing after the fault runs",
      let twice : Request := { method := .post, path := ["h-twice"] }
      let secondFails : Loopback NotesDb String OfAppCmd := { lb with
        runCmd := fun m ids db c =>
          if db.notes.entries.isEmpty then lb.runCmd m ids db c else .failed .unavailable }
      let firstFails : Loopback NotesDb String OfAppCmd := { lb with
        runCmd := fun m ids db c =>
          if db.notes.entries.isEmpty then .failed .unavailable else lb.runCmd m ids db c }
      let (after, resp) := secondFails.send twice
      let (afterFirst, respFirst) := firstFails.send twice
      is (sent lb twice) 201 "both" && (lb.send twice).1.db.notes.entries.length == 2
        && is resp 504 "fmt:outcome unknown: the request may have taken effect; check before retrying"
        && after.db.notes.entries.map (·.2.body) == ["t:first"]
        && is respFirst 503 "fmt:temporary error: the request changed nothing; try again"
        && afterFirst.db.notes.entries.isEmpty),
    ("handler: a program written out that commits and then ends in .failed is answered 504, and its command stays committed",
      let (after, resp) := lb.send { method := .post, path := ["h-raw"] }
      is resp 504 "fmt:outcome unknown: the request may have taken effect; check before retrying"
        && after.db.notes.entries.map (·.2.body) == ["t:raw"]
        && is (sent cmdFails { method := .post, path := ["h-raw"] }) 503
          "fmt:temporary error: the request changed nothing; try again"),
    ("handler: a fault after an outside call is answered 504, never as safe to repeat",
      let post : Request := { method := .post, path := ["tagged"], body := "hi".toUTF8 }
      let calls := Loopback.ofSchema ofAppRouter runOfAppCmd NotesDb.empty
        (outside := Mem.held (Rpc.Fake.stateless fun _ => .answer "t"))
      let callThenFail := { calls with runCmd := fun _ _ _ _ => .failed .unavailable }
      let (_, ok) := calls.send post
      let (afterFail, failed) := callThenFail.send post
      ok.status == 201 && afterFail.nextCall == 1 && failed.status == 504
        && (bodyText failed).contains StoreFault.unknown.message) ]

def checkDbProofKitOk : Bool :=
  let mkLb (mode : CheckDbStore) : Loopback CheckDbStore String Db.NoCmd := {
    router := checkDbRouter
    db := mode
    runQuery := fun m db q =>
      match q.runQuery m db with
      | .ok a => .ok a
      | .error e => .aborted e
    runCmd := fun _ _ _ c => nomatch c }
  let (_, rAllowed) := (mkLb (.active "bob" true)).send checkDbReq
  let (_, rForbid) := (mkLb (.active "bob" false)).send checkDbReq
  let (_, rNone) := (mkLb .noneSession).send checkDbReq
  let (_, rAbort) := (mkLb .abortSession).send checkDbReq
  let lbFail : Loopback CheckDbStore String Db.NoCmd := {
    mkLb (.active "bob" true) with
    runQuery := fun _ _ _ => .failed .unavailable }
  let lbUnk : Loopback CheckDbStore String Db.NoCmd := {
    mkLb (.active "bob" true) with
    runQuery := fun _ _ _ => .unknown "timeout" }
  let (_, rFail) := lbFail.send checkDbReq
  let (_, rUnk) := lbUnk.send checkDbReq
  rAllowed.status == 200 && bodyText rAllowed == "admin:bob"
    && rForbid.status == 403
    && rNone.status == 401
    && rAbort.status == 401
    && rFail.status == 503
    && rUnk.status == 504

def readCongrProofKitOk : Bool :=
  let adaNote : Note := { id := 1, author := "ada", body := "visible" }
  let bobSecret : Note := { id := 99, author := "bob", body := "invisible-secret" }
  let db1 : NotesDb := { notes := TableMap.ofList [(1, adaNote)] }
  let db2 : NotesDb := { notes := TableMap.ofList [(99, bobSecret), (1, adaNote)] }
  let (_, resp1) := (viewerNotesLb db1 1 2).runProgram ((viewerNotesProg "ada").mapCmd fun c => nomatch c)
  let (_, resp2) := (viewerNotesLb db2 77 900).runProgram ((viewerNotesProg "ada").mapCmd fun c => nomatch c)
  resp1 == resp2 && resp1.status == 200 && (bodyText resp1).startsWith "ada:1:"

def ofAppProofKitOk : Bool :=
  let reqs : List Request := [
    { method := .post, path := ["tagged"], body := "ok".toUTF8 },
    { method := .post, path := ["tagged"], body := (String.ofList (List.replicate 50 'x')).toUTF8 }
  ]
  let setup := ofAppSetup reqs { storeFails := 1, callUnknowns := 1 }
  let props : List (Check.Property OfAppState) := [
    .always "every stored note body is ≤ 40 chars" (fun s => decide (OfAppInv s.db)),
    .sometimes "tagged write commits with 201" (fun s => s.results.any (·.2 == .response 201)),
    .sometimes "oversized tagged write aborts with 422" (fun s => s.results.any (·.2 == .response 422)),
    -- Each write makes its outside call before its command: a store failure after it may follow
    -- an effect, so it is answered 504, never a 503 that says a retry is safe.
    .sometimes "store failure after the outside call returns 504" (fun s => s.results.any (·.2 == .response 504)),
    .always "no store failure after the outside call returns 503" (fun s => !s.results.any (·.2 == .response 503)),
    .sometimes "callUnknown fallback commits" (fun s => s.db.notes.entries.any (·.2.body == "fallback:ok"))
  ]
  let report := Check.search (Check.Service.model setup) props {} Check.Service.Label.kind
  report.ok

def redirectRateLimitOk : Bool :=
  let rl : RateLimitPolicy := {
    config := { bucket := { count := 1, period_ms := 60000, burst := 1 }, keys_max := 8, sweep_ms := 60000 }
    keyOf := fun _ _ => some "c1" }
  let sub : SubRouter Unit String (TxnM Unit String) Unit := {
    name := "sub"
    rateLimit := some rl
    endpoints := [Endpoint.read "items" (.get (.seg "items")) .anon (policy := RoutePolicy.api)
      fun _ => return Response.text "items"] }
  let r : Router Unit String (TxnM Unit String) := Router.of [sub.mount] (trailingSlash := .redirect)
  let slashReq : Request := { method := .get, path := ["items", ""], arrived_ms := 1000 }
  let cleanReq : Request := { method := .get, path := ["items"], arrived_ms := 1000 }
  let routedSlash := r.route slashReq
  let (lb1, r308a) := (Loopback.ofSchema r id ()).send slashReq
  let (lb2, r308b) := lb1.send slashReq
  let (lb3, r200) := lb2.send cleanReq
  let (_, r429) := lb3.send cleanReq
  routedSlash.endpoint.isNone && r308a.status == 308 && r308b.status == 308
    && r200.status == 200 && r429.status == 429

/-- Pure in-memory driver for `Serving.enter` that performs `.checkLimit` effects against a shared
`top` table and per-mount `mounts` map, mirroring `Serve.lean`'s `ShardedLimiter`. -/
private def driveServingEffects.{v} {S E : Type} [DbState S] {Cmd : Type → Type v} {C A : Type}
    (cfg : Serving.Config S E Cmd C A) (s : Serving.State)
    (top : RateLimit.Table String) (mounts : Std.HashMap String (RateLimit.Table String)) :
    Nat → List (Serving.Effect S E Cmd C A) →
    Serving.State × RateLimit.Table String × Std.HashMap String (RateLimit.Table String) ×
      List (Serving.Effect S E Cmd C A)
  | 0, effs => (s, top, mounts, effs)
  | _ + 1, [] => (s, top, mounts, [])
  | fuel + 1, .checkLimit id target rlCfg key now_ms cost :: rest =>
    let (ok, top, mounts) := match target with
      | .top =>
        let (ok, top') := RateLimit.Table.allow rlCfg top key now_ms cost
        (ok, top', mounts)
      | .mount name =>
        let tab := mounts[name]?.getD {}
        let (ok, tab') := RateLimit.Table.allow rlCfg tab key now_ms cost
        (ok, top, mounts.insert name tab')
    let (s', effs') := Serving.step cfg s (.limitChecked id ok)
    driveServingEffects cfg s' top mounts fuel (effs' ++ rest)
  | fuel + 1, e :: rest =>
    let (s', top', mounts', more) := driveServingEffects cfg s top mounts fuel rest
    (s', top', mounts', e :: more)

private def driveServingEnter.{v} {S E : Type} [DbState S] {Cmd : Type → Type v} {C A : Type}
    (cfg : Serving.Config S E Cmd C A) (s : Serving.State)
    (top : RateLimit.Table String) (mounts : Std.HashMap String (RateLimit.Table String))
    (id : Lanes.Runtime.ReqId) (req : Request) :
    Serving.State × RateLimit.Table String × Std.HashMap String (RateLimit.Table String) ×
      List (Serving.Effect S E Cmd C A) :=
  let (s1, effs1) := Serving.enter cfg s id req
  driveServingEffects cfg s1 top mounts 16 effs1

def servingTopRateLimitLiveOk : Bool :=
  let rl : RateLimitPolicy := {
    config := { bucket := { count := 1, period_ms := 60000, burst := 1 }, keys_max := 8, sweep_ms := 60000 }
    keyOf := fun _ _ => some "c-live" }
  let r : Router Unit String (TxnM Unit String) := Router.of [] (rateLimit := some rl)
  let cfg : Serving.Config Unit String (TxnM Unit String) := {
    router := r, live := true, liveOffCore := false
    script := fun _ => none, watches := true }
  let subReq : Request := { method := .post, path := Live.streamPath, arrived_ms := 1000 }
  let sseReq : Request := { method := .get, path := Live.streamPath, arrived_ms := 1000 }
  let (s1, top1, m1, eff1) := driveServingEnter cfg {} {} {} 1 subReq
  let (s2, _, _, eff2) := driveServingEnter cfg s1 top1 m1 2 sseReq
  let is429 : List (Serving.Effect Unit String (TxnM Unit String)) → Bool
    | [.answer _ resp] => resp.status == 429
    | _ => false
  (eff1.any fun | .subscribe .. => true | _ => false)
    && is429 eff2 && s2.streams.isEmpty

/-- The default rate-limit key (`Ip.Addr.clientKey`): two addresses of one IPv6 `/64` share one
bucket and the next `/64` has its own; an IPv4-mapped address shares its IPv4 address's. -/
def rateLimitDefaultKeyOk : Bool :=
  let sub : SubRouter Unit String Db.NoCmd Unit Unit := {
    name := "home"
    endpoints := [Endpoint.read "home" (.get .root) .anon fun _ => return Response.text "ok"] }
  let rl : RateLimitPolicy :=
    { config := { bucket := { count := 1, period_ms := 60000, burst := 1 }, keys_max := 8, sweep_ms := 60000 } }
  let lb := Loopback.ofUnit (Router.of [sub.mount] (rateLimit := some rl))
  let from_ (lb : Loopback Unit String Db.NoCmd) (addr : String) :=
    let (lb, r) := lb.send { method := .get, path := [], arrived_ms := 1000, peerAddr := Ip.parse addr }
    (lb, r.status)
  let (lb, a) := from_ lb "2001:db8::1"
  let (lb, b) := from_ lb "2001:db8::ffff:ffff:ffff:ffff"
  let (lb, c) := from_ lb "2001:db8:0:1::1"
  let (lb, d) := from_ lb "203.0.113.1"
  let (_, e) := from_ lb "::ffff:203.0.113.1"
  a == 200 && b == 429 && c == 200 && d == 200 && e == 429

def loopbackStreamAndNoopOk : Bool :=
  let src : StreamSource String String := {
    State := Nat
    init := 0
    step
      | 0 => .call "s1" 100 fun
        | .answer a => .yield a.toUTF8 1
        | .unknown => .done
      | 1 => .call "s2" 100 fun
        | .answer a => .yield a.toUTF8 2
        | .unknown => .done
      | _ => .done }
  let sub : SubRouter NotesDb String (TxnM NotesDb String) Unit Unit String String := {
    name := "sub"
    endpoints := [
      Endpoint.write "noop" (.post (.seg "noop")) .anon (policy := RoutePolicy.api) fun _ => do
        let _ ← HandlerM.cmd (pure () : TxnM NotesDb String Unit)
        return Response.text "noop",
      Endpoint.read "stream" (.get (.seg "stream")) .anon (policy := RoutePolicy.api) fun _ =>
        HandlerM.andThen (HandlerM.call "h0" 100) fun r =>
          let head := match r with | .answer a => a | .unknown => "?"
          HandlerM.streamPullResponse 200 [("x-head", head)] src
    ] }
  let r : Router NotesDb String (TxnM NotesDb String) String String := Router.of [sub.mount]
  let lb0 := Loopback.ofSchema r id NotesDb.empty
    (outside := Mem.held (Rpc.Fake.stateless fun c => .answer s!"{c.id}:{c.request};"))
  let (lb1, noopResp) := lb0.send { method := .post, path := ["noop"] }
  let (lb2, rStream) := ({ lb1 with streamChunks_max := 2 }).send { method := .get, path := ["stream"] }
  let (lbCap, rCapped) := ({ lb1 with streamChunks_max := 1 }).send { method := .get, path := ["stream"] }
  noopResp.status == 200 && lb1.commits == 0
    && rStream.header? "x-head" == some "0:h0;"
    && bodyText rStream == "1:s1;2:s2;"
    && lb2.nextCall == 3
    && bodyText rCapped == "1:s1;"
    && lbCap.nextCall == 2

def authCredNeqUserOk : Bool :=
  let sub : SubRouter Unit String Db.NoCmd Nat Unit Empty Empty String := {
    name := "sub"
    auth := {
      verify := fun _ req =>
        (req.header? "x-token").map fun tok =>
          { cred := tok, source := .header }
      resolve := .db fun tok _ =>
        pure (if tok == "opaque-42" then some 42 else if tok == "opaque-7" then some 7 else none) }
    endpoints := [
      Endpoint.read "whoami" (.get (.seg "whoami")) .required (policy := RoutePolicy.api)
        fun r => return Response.text s!"uid={r.me.user}",
      Endpoint.read "admin-only" (.get (.seg "admin-only"))
        (.role fun uid => if uid == 42 then some uid else none) (policy := RoutePolicy.api)
        fun r => return Response.text s!"admin={r.me.user}"

    ] }
  let lb := Loopback.ofUnit (Router.of [sub.mount])
  let (_, rOk) := lb.send { method := .get, path := ["whoami"], headers := [("x-token", "opaque-42")] }
  let (_, rBadTok) := lb.send { method := .get, path := ["whoami"], headers := [("x-token", "revoked")] }
  let (_, rMissing) := lb.send { method := .get, path := ["whoami"] }
  let (_, rForbid) := lb.send { method := .get, path := ["admin-only"], headers := [("x-token", "opaque-7")] }
  let (_, rAdm) := lb.send { method := .get, path := ["admin-only"], headers := [("x-token", "opaque-42")] }
  rOk.status == 200 && bodyText rOk == "uid=42"
    && rBadTok.status == 401 && rMissing.status == 401
    && rForbid.status == 403
    && rAdm.status == 200 && bodyText rAdm == "admin=42"

/-- What an audit of the edge found: a forwarded hop that is no address, and a `Range` under an
`If-Range` for another version. -/
def edgeTests : List (String × Bool) :=
  let fallbackCidr : Ip.Cidr := ⟨Ip.Addr.localhost, 32, by decide⟩
  let proxyCfg : TrustedProxyConfig :=
    { trustedCidrs := [(Ip.Prefix.parse "10.0.0.0/8").getD fallbackCidr] }
  let peerTrusted := (Ip.parse "10.2.3.4").getD Ip.Addr.localhost
  let forwarded (value : String) : Request :=
    { method := .get, path := [], peerAddr := some peerTrusted
      headers := [("x-forwarded-for", value)] }
  let resUnreadable := (forwarded "9.9.9.9, 203.0.113.9:51234").resolveClient proxyCfg
  let resUnknown := (forwarded "9.9.9.9, unknown, 198.51.100.7, 10.9.8.7").resolveClient proxyCfg
  let asset : Static.Asset :=
    (Static.Asset.ofBytes ["static", "app.bin"] "0123456789".toUTF8).withLastModifiedUnix 1767225600
  let date := (TimeFormat.printHttpDate? (Civil.DateTime.ofUnix 1767225600)).getD ""
  let ranged (ifRange : String) := Static.respond asset
    { method := .get, path := ["static", "app.bin"]
      headers := [("range", "bytes=2-5"), ("if-range", ifRange)] }
  [ ("trusted proxy: the walk stops at an X-Forwarded-For entry that is no address, and never \
      takes an entry left of it for the client",
      resUnreadable.clientIp == some peerTrusted
        && resUnknown.clientIp == Ip.parse "198.51.100.7"),
    ("static: a Range under an If-Range for another version is answered the whole body, and \
      under the asset's ETag or Last-Modified the range",
      (ranged "\"an-older-version\"").status == 200
        && bodyText (ranged "\"an-older-version\"") == "0123456789"
        && (ranged asset.etag).status == 206 && bodyText (ranged asset.etag) == "2345"
        && !date.isEmpty && (ranged date).status == 206) ]

/-- A sub-router's name is its identity: its rate limit's bucket is under it, whatever its prefix
and wherever it is listed, and a router does not take two of one name. -/
def subRouterNameTests : List (String × Bool) :=
  [ ("router: two sub-routers at one prefix and of different names each have a rate-limit bucket: at its limit a request is served, one past it refused",
    let rl : RateLimitPolicy := {
      config := { bucket := { count := 1, period_ms := 60000, burst := 1 }, keys_max := 8, sweep_ms := 60000 }
      keyOf := fun _ _ => some "same-client" }
    let sub1 : SubRouter Unit String (TxnM Unit String) Unit := {
      name := "sub1"
      prefixSegs := [], rateLimit := some rl
      endpoints := [Endpoint.read "one" (.get (.seg "one")) .anon (policy := RoutePolicy.api) fun _ => return Response.text "1"] }
    let sub2 : SubRouter Unit String (TxnM Unit String) Unit := {
      name := "sub2"
      prefixSegs := [], rateLimit := some rl
      endpoints := [Endpoint.read "two" (.get (.seg "two")) .anon (policy := RoutePolicy.api) fun _ => return Response.text "2"] }
    let r : Router Unit String (TxnM Unit String) := Router.of [sub1.mount, sub2.mount]
    let req1 : Request := { method := .get, path := ["one"], arrived_ms := 1000 }
    let req2 : Request := { method := .get, path := ["two"], arrived_ms := 1000 }
    let (lb1, a1) := (Loopback.ofSchema r id ()).send req1
    let (lb2, a2) := lb1.send req1
    let (lb3, b1) := lb2.send req2
    let (_, b2) := lb3.send req2
    let cfg : Serving.Config Unit String (TxnM Unit String) := {
      router := r, live := false, liveOffCore := false
      script := fun _ => none, watches := false }
    let servedStatus : List (Serving.Effect Unit String (TxnM Unit String)) → Option Nat
      | [.answer _ resp] => some resp.status
      | _ => none
    let (s1, t1, m1, e1) := driveServingEnter cfg {} {} {} 1 req1
    let (s2, t2, m2, e2) := driveServingEnter cfg s1 t1 m1 2 req1
    let (s3, t3, m3, e3) := driveServingEnter cfg s2 t2 m2 3 req2
    let (_, _, _, e4) := driveServingEnter cfg s3 t3 m3 4 req2
    a1.status == 200 && a2.status == 429 && b1.status == 200 && b2.status == 429
      && servedStatus e1 == some 200 && servedStatus e2 == some 429
      && servedStatus e3 == some 200 && servedStatus e4 == some 429
      && r.subRoutersDistinct && r.routesDisjoint),
  ("router: a sub-router's bucket is under its name wherever it is listed, and two of one name are refused",
    let rl : RateLimitPolicy := {
      config := { bucket := { count := 1, period_ms := 60000, burst := 1 }, keys_max := 8, sweep_ms := 60000 }
      keyOf := fun _ _ => some "same-client" }
    let one : Endpoint Unit String (TxnM Unit String) Unit :=
      Endpoint.read "one" (.get (.seg "one")) .anon (policy := RoutePolicy.api) fun _ => return Response.text "1"
    let two : Endpoint Unit String (TxnM Unit String) Unit :=
      Endpoint.read "two" (.get (.seg "two")) .anon (policy := RoutePolicy.api) fun _ => return Response.text "2"
    let sub (name : String) (ep : Endpoint Unit String (TxnM Unit String) Unit) :
        SubRouter Unit String (TxnM Unit String) Unit :=
      { name, rateLimit := some rl, endpoints := [ep] }
    let bucketsOf (r : Router Unit String (TxnM Unit String)) := r.endpoints.map fun ep => (ep.name, ep.subRouter)
    let statuses (r : Router Unit String (TxnM Unit String)) : List Nat :=
      let (lb1, a) := (Loopback.ofSchema r id ()).send { method := .get, path := ["one"], arrived_ms := 1000 }
      let (_, b) := lb1.send { method := .get, path := ["two"], arrived_ms := 1000 }
      [a.status, b.status]
    let listed : Router Unit String (TxnM Unit String) := Router.of [(sub "a" one).mount, (sub "b" two).mount]
    let swapped : Router Unit String (TxnM Unit String) := Router.of [(sub "b" two).mount, (sub "a" one).mount]
    let twice : Router Unit String (TxnM Unit String) := Router.of [(sub "a" one).mount, (sub "a" two).mount]
    bucketsOf listed == [("one", "a"), ("two", "b")] && bucketsOf swapped == [("two", "b"), ("one", "a")]
      && statuses listed == [200, 200] && statuses swapped == [200, 200]
      && listed.subRoutersDistinct && swapped.subRoutersDistinct
      -- Two of one name would share a bucket: no server starts on them, and Loopback serves nothing.
      && statuses twice == [500, 500] && twice.subRouters == ["a", "a"]
      && !twice.subRoutersDistinct && !twice.routesDisjoint
      && twice.repeatedSubRouters == ["a"] && listed.repeatedSubRouters == []
      && (Router.of [(sub "a" one).mount, (sub "b" two).mount, (sub "b" one).mount, (sub "a" two).mount,
            (sub "b" two).mount] : Router Unit String (TxnM Unit String)).repeatedSubRouters == ["a", "b"]
      && (Router.of [] : Router Unit String (TxnM Unit String)).subRoutersDistinct) ]

/-- A session scheme resolved against the database, and two routes where a login is optional: a
page, and a `GET` that writes (`Endpoint.writeGet`). -/
def sessionFaultSub : SubRouter NotesDb String (TxnM NotesDb String) String Unit where
  name := "sessions"
  auth := {
    verify := fun _ req => (req.header? "x-session").map fun s => { cred := s, source := .cookie s }
    resolve := .db fun s _ => pure (some s) }
  endpoints := [
    Endpoint.read "page" (.get (.seg "page")) .optional fun r =>
      return Response.text (match r.me with | some me => s!"as:{me.user}" | none => "as:none"),
    Endpoint.writeGet "callback" (.get (.seg "callback")) .optional fun r => do
      discard <| HandlerM.cmd (addTxn ((r.me.map (·.user)).getD "none") "via get")
      return Response.text "done" ]

/-- A store that fails the session read: the page is served as to no one, the `GET` that writes is
refused, not run as no one. -/
def sessionFaultTests : List (String × Bool) :=
  let r : Router NotesDb String (TxnM NotesDb String) := Router.of [sessionFaultSub.mount]
  let healthy := Loopback.ofSchema r id NotesDb.empty
  let failing : Loopback NotesDb String (TxnM NotesDb String) :=
    { healthy with runQuery := fun _ _ _ => .failed .unavailable }
  let withSession (p : String) : Request :=
    { method := .get, path := [p], headers := [("x-session", "ann")] }
  let (_, page) := failing.send (withSession "page")
  let (lbW, cb) := failing.send (withSession "callback")
  let (lbOk, cbOk) := healthy.send (withSession "callback")
  [ ("guard: with the session read failing, an optional-login page is served as to no one (200), and a GET that writes is answered 503 and commits nothing",
      page.status == 200 && bodyText page == "as:none" && cb.status == 503 && lbW.commits == 0
        && cbOk.status == 200 && lbOk.commits == 1
        && lbOk.db.notes.entries.map (·.2.author) == ["ann"]) ]

def tests : List (String × Bool) :=
  let lb0 := startNotesLb appRouter (now_ms := 200_000)
  let cookieHdr := [("cookie", s!"sid={sessionCookie "ada" 100}"), ("origin", testOrigin)]
  let csrf := Auth.formToken testKeys "ada"
  let (lb1, homeRes) := lbGet lb0 Routes.home ()
  let (_, unauthRes) := lbPostForm lb1 Routes.create () [("body", "hi")]
  let (_, unauthHtmx) := lbPostForm lb1 Routes.create () [("body", "hi")] [("hx-request", "true")]
  let (_, noCsrfRes) := lbPostForm lb1 Routes.create () [("body", "hi")] cookieHdr
  let (_, badOriginRes) := lbPostForm lb1 Routes.create () [("body", "hi"), ("csrf", csrf)]
    [("cookie", s!"sid={sessionCookie "ada" 100}"), ("origin", "http://evil.test")]
  let (_, tooBigRes) := lbPostForm lb1 Routes.create () [("body", String.ofList (List.replicate 300 'a')), ("csrf", csrf)] cookieHdr
  let (_, badFormRes) := lbPostForm lb1 Routes.create () [("body", "   "), ("csrf", csrf)] cookieHdr
  let (lb2, okCreate) := lbPostForm lb1 Routes.create () [("body", "hello"), ("csrf", csrf)] cookieHdr
  let (_, homeAfter) := lbGet lb2 Routes.home ()
  let (_, fragAfter) := lbGet lb2 Routes.home () [("hx-request", "true")]
  let (lb3, apiRes) := lb2.send {
    method := .post, path := ["api", "items"]
    headers := [("authorization", "Bearer bot-secret")], body := "from-bot".toUTF8 }
  let (_, css1) := lb3.send { method := .get, path := ["static", "app.css"] }
  let (_, css304) := lb3.send {
    method := .get, path := ["static", "app.css"]
    headers := [("if-none-match", cssAsset.etag)] }
  let (_, cssPost) := lb3.send { method := .post, path := ["static", "app.css"] }
  let slug : Slug := ⟨"ada", by decide⟩
  let (_, suffixRes) := lbGet lb3 Routes.userPosts slug
  let (_, flashSet) := lb3.send { method := .post, path := ["flash-go"] }
  let flashCookieVal :=
    match flashSet.header? "set-cookie" with
    | some hdr => (((hdr.splitOn ";").headD "").drop ((Flash.cookieName flashCfg).length + 1)).toString
    | none => ""
  let (_, withFlash) := lbGet lb3 Routes.home () [("cookie", s!"{Flash.cookieName flashCfg}={flashCookieVal}")]
  let (_, expiredFlash) := lbGet (lb3.atTime 900_000) Routes.home ()
    [("cookie", s!"{Flash.cookieName flashCfg}={flashCookieVal}")]
  let (_, cssWithFlash) := lb3.send {
    method := .get, path := ["static", "app.css"]
    headers := [("cookie", s!"{Flash.cookieName flashCfg}={flashCookieVal}")] }
  let (_, resetFlash) := lb3.send {
    method := .post, path := ["flash-go"]
    headers := [("cookie", s!"{Flash.cookieName flashCfg}={flashCookieVal}")] }
  let (_, apiWithFlash) := lb3.send {
    method := .post, path := ["api", "items"]
    headers := [("authorization", "Bearer bot-secret"),
      ("cookie", s!"{Flash.cookieName flashCfg}={flashCookieVal}")]
    body := "keep-flash".toUTF8 }
  let (_, upperCsrfRes) := lbPostForm lb1 Routes.create () [("body", "via-hdr")]
    [("cookie", s!"sid={sessionCookie "ada" 100}"), ("origin", testOrigin), ("X-Csrf-Token", csrf)]
  let noOriginRouter := Router.of [(appSub { authScheme with origin := none }).mount]
  let (_, noOriginRes) := lbPostForm (startNotesLb noOriginRouter 200_000)
    Routes.create () [("body", "hi"), ("csrf", csrf)] cookieHdr
  let noKeysRouter := Router.of [(appSub { authScheme with keys := none }).mount]
  let (_, noKeysRes) := lbPostForm (startNotesLb noKeysRouter 200_000)
    Routes.create () [("body", "hi"), ("csrf", csrf)] cookieHdr
  let formHtml := Form Routes.create (csrf := .token "tok123" {}) (htmx := true)
    (children := [<button>"Go"</button>])
  let corsAllowCfg : Cors.Config := {
    origins := .allowList ["https://app.example"] (credentials := true)
    allowMethods := [.get, .post]
    allowHeaders := ["content-type", "authorization"]
    exposeHeaders := ["x-request-id"]
    maxAge_s := some 600 }
  let corsRouter := { appRouter with cors := some corsAllowCfg }
  let lbCors := startNotesLb corsRouter (now_ms := 200_000)
  let (_, preOk) := lbCors.send {
    method := .options, path := ["api", "items"]
    headers := [("origin", "https://app.example"), ("access-control-request-method", "POST"),
      ("access-control-request-headers", "Authorization, Content-Type")] }
  let (_, preBadOrigin) := lbCors.send {
    method := .options, path := ["api", "items"]
    headers := [("origin", "https://evil.example"), ("access-control-request-method", "POST")] }
  let (_, preBadMethod) := lbCors.send {
    method := .options, path := ["api", "items"]
    headers := [("origin", "https://app.example"), ("access-control-request-method", "DELETE")] }
  let (_, preBadHdr) := lbCors.send {
    method := .options, path := ["api", "items"]
    headers := [("origin", "https://app.example"), ("access-control-request-method", "POST"),
      ("access-control-request-headers", "X-Evil")] }
  let (_, corsApiOk) := lbCors.send {
    method := .post, path := ["api", "items"]
    headers := [("origin", "https://app.example"), ("authorization", "Bearer bot-secret")]
    body := "cors-ok".toUTF8 }
  let (_, corsApiDisallowed) := lbCors.send {
    method := .post, path := ["api", "items"]
    headers := [("origin", "https://evil.example"), ("authorization", "Bearer bot-secret")]
    body := "cors-no".toUTF8 }
  let corsAnyRouter := { appRouter with cors := some { origins := .any } }
  let (_, corsAnyRes) := (startNotesLb corsAnyRouter 200_000).send {
    method := .get, path := [], headers := [("origin", "https://any.example")] }
  let (_, corsDupOrigin) := lbCors.send {
    method := .post, path := ["api", "items"]
    headers := [("origin", "https://app.example"), ("origin", "https://evil.example"),
      ("authorization", "Bearer bot-secret")]
    body := "dup-origin".toUTF8 }
  let (_, preDupOrigin) := lbCors.send {
    method := .options, path := ["api", "items"]
    headers := [("origin", "https://app.example"), ("origin", "https://evil.example"),
      ("access-control-request-method", "POST")] }
  let (_, noOriginHdrRes) := lbPostForm lb1 Routes.create () [("body", "hi"), ("csrf", csrf)]
    [("cookie", s!"sid={sessionCookie "ada" 100}")]
  let anonCfg : AnonCsrf.Config := { cookie := "csrf", ttl_s := 600, secure := false }
  let loginRoute : Route Unit Unit := .post (.seg "login")
  let anonSub : SubRouter NotesDb String (TxnM NotesDb String) String Unit RouterCall RouterReply := {
    name := "anon"
    auth := { authScheme with anonCsrf := some anonCfg }
    endpoints := [Endpoint.write "login" loginRoute .anon fun _ => return Response.text "logged in" 200] }
  let lbAnon := startNotesLb (Router.of [anonSub.mount]) (now_ms := 200_000)
  let (anonTok, anonSetResp) := AnonCsrf.issue testKeys anonCfg 200 "nonce-xyz" (Response.text "form" 200)
  let anonCookieVal := match anonSetResp.header? "set-cookie" with
    | some hdr => (((hdr.splitOn ";").headD "").drop ((AnonCsrf.cookieName anonCfg).length + 1)).toString
    | none => ""
  let (_, anonNoOrigin) := lbPostForm lbAnon loginRoute () [("csrf", anonTok)]
    [("cookie", s!"{AnonCsrf.cookieName anonCfg}={anonCookieVal}")]
  let (_, anonNoCookie) := lbPostForm lbAnon loginRoute () [("csrf", anonTok)] [("origin", testOrigin)]
  let (_, anonBadTok) := lbPostForm lbAnon loginRoute () [("csrf", "wrong")]
    [("origin", testOrigin), ("cookie", s!"{AnonCsrf.cookieName anonCfg}={anonCookieVal}")]
  let (_, anonOk) := lbPostForm lbAnon loginRoute () [("csrf", anonTok)]
    [("origin", testOrigin), ("cookie", s!"{AnonCsrf.cookieName anonCfg}={anonCookieVal}")]
  let (_, anonExpired) := lbPostForm (lbAnon.atTime 900_000) loginRoute () [("csrf", anonTok)]
    [("origin", testOrigin), ("cookie", s!"{AnonCsrf.cookieName anonCfg}={anonCookieVal}")]
  let (_, bearerMixedCsrf) := lbPostForm lb1 Routes.create () [("body", "via-bearer")]
    [("authorization", "Bearer bot-secret"), ("origin", "https://other.example")]
  let goodTp := "00-4bf92f3577b34da6a3ce929d0e0e4736-00f067aa0ba902b7-01"
  let ctxWithTrace : Ctx := {
    request := { method := .get, path := []
                 headers := [("x-request-id", "req-42"), ("traceparent", goodTp)] }
    client := { clientIp := none, proto := "http", host := none }, arrived_ms := 0 }
  let ctxBadTrace : Ctx := {
    request := { method := .get, path := []
                 headers := [("x-request-id", "bad space"), ("traceparent", "ff-4bf92f3577b34da6a3ce929d0e0e4736-00f067aa0ba902b7-01")] }
    client := { clientIp := none, proto := "http", host := none }, arrived_ms := 0 }
  [ ("router: full-SSR home page has doctype, Vary: HX-Request, and default security headers",
      homeRes.status == 200
        && (bodyText homeRes).startsWith "<!DOCTYPE html>"
        && homeRes.header? "vary" == some "HX-Request"
        && homeRes.header? "x-content-type-options" == some "nosniff"
        && homeRes.header? "referrer-policy" == some "same-origin"
        && homeRes.header? "content-security-policy" == some "frame-ancestors 'none'"),
    ("router: unauthenticated request to auth route is redirected (303 or HX-Redirect) without touching DB",
      unauthRes.status == 303 && unauthRes.header? "location" == some "/"
        && unauthHtmx.status == 200 && unauthHtmx.header? "hx-redirect" == some "/"
        && lb1.db.notes.rows.isEmpty),
    ("router: mutating browser route refuses missing CSRF token, cross-origin, and missing Origin/Sec-Fetch-Site with 403",
      noCsrfRes.status == 403 && badOriginRes.status == 403 && noOriginHdrRes.status == 403),
    ("router: pre-login AnonCsrf enforces signed cookie + form token + sameOrigin and rejects expired tokens",
      anonNoOrigin.status == 403 && anonNoCookie.status == 403 && anonBadTok.status == 403
        && anonOk.status == 200 && anonExpired.status == 403),
    ("router: CSRF fails closed when origin or keys are unset, matches header case-insensitively, and allows cross-origin Bearer",
      noOriginRes.status == 403 && noKeysRes.status == 403 && upperCsrfRes.status == 303
        && bearerMixedCsrf.status == 303),
    ("router: per-route body_max refuses oversized body with 413 before handler runs",
      tooBigRes.status == 413),
    ("router: Form.run collects field errors and preserves submitted values",
      badFormRes.status == 422 && (bodyText badFormRes).contains "body is required"),
    ("router: valid cookie + CSRF commits to DB, sets flash cookie, and Response.view negotiates htmx fragments",
      okCreate.status == 303 && (okCreate.header? "set-cookie").isSome
        && (bodyText homeAfter).contains "ada: hello"
        && (bodyText homeAfter).startsWith "<!DOCTYPE html>"
        && (bodyText fragAfter).contains "ada: hello"
        && !(bodyText fragAfter).startsWith "<!DOCTYPE html>"
        && fragAfter.header? "vary" == some "HX-Request"),
    ("router: Bearer API route skips cookie CSRF and omits HTML security headers",
      apiRes.status == 201 && (bodyText apiRes).contains "\"author\":\"bot\""
        && (apiRes.header? "content-security-policy").isNone),
    ("router: static asset returns ETag and 304 on If-None-Match, refuses POST with 405 Allow: GET, HEAD, and never sets cookies",
      css1.status == 200 && css1.header? "etag" == some cssAsset.etag
        && css1.header? "content-type" == some "text/css; charset=utf-8"
        && css1.header? "x-content-type-options" == some "nosniff"
        && css304.status == 304 && css304.body.isEmpty
        && cssPost.status == 405 && cssPost.header? "allow" == some "GET, HEAD"
        && (cssWithFlash.header? "set-cookie").isNone),
    ("router: Path.post (</) suffix combinator matches and links cleanly",
      Routes.userPosts.link slug == "/u/ada/posts"
        && suffixRes.status == 200 && bodyText suffixRes == "posts:ada"),
    ("router: encrypted flash cookie round-trips, clears only on 2xx HTML without new flash, and expires",
      flashSet.status == 303 && !flashCookieVal.contains "Saved!"
        && (bodyText withFlash).contains "Saved!"
        && (withFlash.header? "set-cookie").any (·.contains "Max-Age=0")
        && !(bodyText expiredFlash).contains "Saved!"
        && (resetFlash.headers.filter fun (k, v) => k.toLower == "set-cookie" && v.contains "Max-Age=0").isEmpty
        && (apiWithFlash.header? "set-cookie").isNone),
    ("router cors: preflight allows listed origin/method/headers with 204 and refuses unlisted or duplicate Origin with 403",
      preOk.status == 204
        && preOk.header? "access-control-allow-origin" == some "https://app.example"
        && preOk.header? "access-control-allow-credentials" == some "true"
        && preOk.header? "access-control-allow-methods" == some "GET, POST"
        && preOk.header? "access-control-max-age" == some "600"
        && preOk.header? "vary" == some "Origin"
        && preBadOrigin.status == 403 && (preBadOrigin.header? "access-control-allow-origin").isNone
        && preBadOrigin.header? "vary" == some "Origin"
        && preDupOrigin.status == 403 && (preDupOrigin.header? "access-control-allow-origin").isNone
        && preBadMethod.status == 403 && (preBadMethod.header? "access-control-allow-origin").isNone
        && preBadHdr.status == 403 && (preBadHdr.header? "access-control-allow-origin").isNone),
    ("router cors: actual responses attach allow-list/credentials/expose/Vary, keep Vary: Origin on disallowed/duplicate origins, and wildcard omits credentials",
      corsApiOk.status == 201
        && corsApiOk.header? "access-control-allow-origin" == some "https://app.example"
        && corsApiOk.header? "access-control-allow-credentials" == some "true"
        && corsApiOk.header? "access-control-expose-headers" == some "x-request-id"
        && corsApiOk.header? "vary" == some "Origin"
        && (corsApiDisallowed.header? "access-control-allow-origin").isNone
        && corsApiDisallowed.header? "vary" == some "Origin"
        && (corsDupOrigin.header? "access-control-allow-origin").isNone
        && corsDupOrigin.header? "vary" == some "Origin"
        && corsAnyRes.header? "access-control-allow-origin" == some "*"
        && (corsAnyRes.header? "access-control-allow-credentials").isNone),
    ("router ctx: requestId? and traceparent? return validated values and reject malformed headers",
      ctxWithTrace.requestId? == some "req-42" && ctxWithTrace.traceparent? == some goodTp
        && ctxBadTrace.requestId? == none && ctxBadTrace.traceparent? == none),
    ("form: Form with htmx renders the plain form's method and action, the typed htmx action and the hidden CSRF field",
      formHtml.render == "<form method=\"post\" action=\"/items\" hx-post=\"/items\" data-lanes-csrf-field=\"csrf\"><input type=\"hidden\" name=\"csrf\" value=\"tok123\"><button>Go</button></form>"),
    ("form: Form renders the field its token names and non-GET/POST methods; an htmx DELETE keeps its hidden fields out of the URL htmx sends",
      let delRoute : Route Nat Unit := .delete ("items" /> .nat)
      let getRoute : Route Unit Unit := .get (.seg "search")
      let delHtmx := Form delRoute 7 (csrf := .token "t1" { field := "_csrf" }) (htmx := true)
      let delPlain := Form delRoute 7 (csrf := .token "t2" { field := "_csrf" })
      let getPlain := Form getRoute
      delHtmx.render == "<form method=\"post\" action=\"/items/7\" hx-delete=\"/items/7\" hx-params=\"not _csrf,_method\" data-lanes-csrf-field=\"_csrf\"><input type=\"hidden\" name=\"_csrf\" value=\"t1\"><input type=\"hidden\" name=\"_method\" value=\"DELETE\"></form>"
        && delPlain.render == "<form method=\"post\" action=\"/items/7\" data-lanes-csrf-field=\"_csrf\"><input type=\"hidden\" name=\"_csrf\" value=\"t2\"><input type=\"hidden\" name=\"_method\" value=\"DELETE\"></form>"
        && getPlain.render == "<form method=\"get\" action=\"/search\"></form>"),
    ("form: Form.int64 accepts Int64 bounds and rejects overflow/underflow without wraparound",
      let run (v : String) := Form.runData (Form.int64 "n") (Form.Data.ofFields [("n", v)])
      (run "9223372036854775807").toOption == some Int64.maxValue
        && (run "-9223372036854775808").toOption == some Int64.minValue
        && (run "0").toOption == some 0
        && (run "9223372036854775808" matches .error _)
        && (run "-9223372036854775809" matches .error _)
        && (run "18446744073709551617" matches .error _)
        && (run "-18446744073709551617" matches .error _)),
    ("form: Form.requiredRaw preserves surrounding spaces for passwords while rejecting empty/missing",
      let run (fs : List (String × String)) := Form.runData (Form.requiredRaw "pw") (Form.Data.ofFields fs)
      (run [("pw", "  s3cr3t  ")]).toOption == some "  s3cr3t  "
        && (run [("pw", " ")]).toOption == some " "
        && (run [("pw", "")] matches .error _)
        && (run [] matches .error _)),
    ("compose: SubRouter.mount composes prefix-mounted sub-routers with distinct auth policies",
      let rPing : Route Unit Unit := .get (.seg "ping")
      let subA : SubRouter NotesDb String (TxnM NotesDb String) String Unit RouterCall RouterReply := {
        name := "a"
        prefixSegs := ["a"]
        auth := authScheme
        endpoints := [
          Endpoint.write "id" (.post (.seg "id")) .anon (policy := RoutePolicy.api) fun _ => do
            match ← HandlerM.cmd DbM.freshId with
            | .ok n => return Response.text s!"L:{n}" 200
            | .error e => return Response.text e 500
        ]
      }
      let subB : SubRouter NotesDb String (TxnM NotesDb String) String Unit RouterCall RouterReply := {
        name := "b"
        prefixSegs := ["b", "v1"]
        auth := authScheme
        endpoints := [
          Endpoint.read "ping" rPing .required (policy := RoutePolicy.api) fun r => do
            match ← HandlerM.query (pure (7 : Nat)) with
            | .ok n => return Response.text s!"R:{r.me.user}:{n}" 200
            | .error e => return Response.text e 500
        ]
      }
      let subAssets : SubRouter NotesDb String (TxnM NotesDb String) Unit Unit RouterCall RouterReply := {
        name := "assets"
        prefixSegs := ["assets"]
        endpoints := [Endpoint.static "css" [cssAsset]]
      }
      let mounted := Router.of [subA.mount, subB.mount, subAssets.mount]
      let lbM0 := startNotesLb mounted (now_ms := 1000)
      let (lbM1, resLeft) := lbM0.send { method := .post, path := ["a", "id"] }
      let (lbM2, resUnauth) := lbM1.send { method := .get, path := ["b", "v1", "ping"] }
      let (lbM3, resAuth) := lbM2.send {
        method := .get, path := ["b", "v1", "ping"]
        headers := [("authorization", "Bearer bot-secret")] }
      let (_, resAsset) := lbM3.send { method := .get, path := ["assets", "static", "app.css"] }
      (subB.under rPing).link () == "/b/v1/ping"
        && ((subB.under rPing).match? { method := .get, path := ["b", "v1", "ping"] }).isSome
        && resLeft.status == 200 && (bodyText resLeft).startsWith "L:"
        && resUnauth.status == 303
        && resAuth.status == 200 && bodyText resAuth == "R:bot:7"
        && resAsset.status == 200 && bodyText resAsset == "body{color:#111}") ] ++ p2cTests ++ edgeTests ++ subRouterNameTests ++ handlerTests
where
  effScenarioOk (proxyCfg : TrustedProxyConfig) : Bool :=
    let rSignUp : Route Unit Unit := .post (.seg "signup")
    let rLogin : Route Unit Unit := .post (.seg "login")
    let rFiles : Route (Unit × List Slug) Unit := .catchAllGet (.seg "files")
    let rStream : Route Unit Unit := .get (.seg "stream")
    let rSearch : Route Unit (Option Int64) :=
      .get (.seg "search") (Query.optInt64 "limit")
    let rAppProfile : Route Unit Unit := .get (.seg "profile")
    let rAppAdmin : Route Unit Unit := .get (.seg "admin")
    let rAppLogout : Route Unit Unit := .post (.seg "logout")
    let rApiItems : Route Unit Unit := .post (.seg "items")
    let checkSession : (String × Bool) → Auth.Source → QueryM MockAuthDb String (Option (String × Bool)) :=
      fun _ src => unstoredRead (S := MockAuthDb) (E := String) fun db =>
        match src with
        | .header => none
        | .cookie tok =>
          match db.sessions.find? (fun (t, _, rev) => t == tok && !rev) with
          | some (_, u, _) => some (u, u == "admin")
          | none => none
    let publicSub : SubRouter MockAuthDb String
        (fun R => MockAuthDb → Db.Outcome String (R × MockAuthDb × Nat)) Unit := {
      name := "public"
      endpoints := [
        .write "signup" rSignUp .anon (policy := RoutePolicy.api) fun r => do
          let raw := (r.request.text?.getD "").splitOn ":"
          let uname := raw.headD ""
          let pw := raw.getD 1 ""
          let hashed := s!"hashed:{pw}"
          let res ← HandlerM.cmd (fun (db : MockAuthDb) =>
            .ok ((), { db with users := (uname, hashed, uname == "admin") :: db.users }, 1))
          match res with
          | .ok () => return Response.text s!"created:{uname}" 201
          | .error e => return Response.text e 400,
        .write "login" rLogin .anon (policy := RoutePolicy.api) fun r => do
          let raw := (r.request.text?.getD "").splitOn ":"
          let uname := raw.headD ""
          let pw := raw.getD 1 ""
          let found ← HandlerM.query
            (unstoredRead (S := MockAuthDb) (E := String) fun db => db.users.find? (·.1 == uname))
          match found with
          | .ok (some (_, storedHash, _)) =>
            if storedHash != s!"hashed:{pw}" then return Response.text "bad password\n" 401
            let tok := s!"tok-{uname}"
            let _ ← HandlerM.cmd (fun (db : MockAuthDb) =>
              .ok ((), { db with sessions := (tok, uname, false) :: db.sessions }, 1))
            return (Response.text "ok\n" 200).withHeader "set-cookie" s!"sid={uname}:{tok}"
          | _ => return Response.text "no user\n" 401,
        .read "files" rFiles .anon (policy := RoutePolicy.api) fun r =>
          return Response.text ("/" ++ "/".intercalate (r.captures.2.map (·.text))) 200,
        .read "stream" rStream .anon (policy := RoutePolicy.api) fun _ =>
          HandlerM.streamResponse 200 [("content-type", "text/plain")] ["hello ".toUTF8, "world".toUTF8],
        .read "search" rSearch .anon (policy := RoutePolicy.api) fun r =>
          return Response.text s!"lim={r.params.map Path.printInt64 |>.getD "none"}" 200 ] }
    let appSub : SubRouter MockAuthDb String
        (fun R => MockAuthDb → Db.Outcome String (R × MockAuthDb × Nat)) (String × Bool) := {
      name := "app"
      prefixSegs := ["app"]
      auth := {
        verify := fun _ req =>
          match req.cookie? "sid" with
          | some v =>
            match v.splitOn ":" with
            | [u, tok] => some { cred := (u, u == "admin"), source := .cookie tok }
            | _ => none
          | none => none
        resolve := .db checkSession
        origin := some "https://app.example"
        customCheckCsrf := some fun req auth =>
          match auth.bind (·.sessionKey?) with
          | some tok => req.header? "x-csrf-token" == some ("csrf-" ++ tok)
          | none => false }
      middleware := fun _ resp => resp.withHeader "x-sub" "app"
      endpoints := [
        .read "profile" rAppProfile .required (policy := some { csrf := false }) fun r =>
          HandlerM.live r.request
            (unstoredRead (S := MockAuthDb) (E := String) fun db => db.users.length)
            fun
            | .ok (n, tok) => return Response.text s!"user={r.me.user.1}:n={n}:v={tok.version}" 200
            | .error _ => return Response.text "err" 500,
        .read "admin" rAppAdmin (.role fun (u, isAdm) => if isAdm then some u else none)
          (policy := some { csrf := false })
          fun r => return Response.text s!"admin={r.me.user}" 200,
        .write "logout" rAppLogout .required (policy := some { csrf := true })
          fun r => do
            let _ ← HandlerM.cmd (fun (db : MockAuthDb) =>
              .ok ((), { db with sessions := db.sessions.map fun (t, u, rev) => (t, u, rev || r.me.sessionKey? == some t) }, 0))
            return Response.text "bye\n" 200 ] }
    let apiSub : SubRouter MockAuthDb String
        (fun R => MockAuthDb → Db.Outcome String (R × MockAuthDb × Nat)) String := {
      name := "api"
      prefixSegs := ["api"]
      auth := {
        verify := fun _ req =>
          if req.header? "authorization" == some "Bearer api-key" then
            some { cred := "bot", source := .header }
          else none
        onUnauthenticated := fun _ => Response.json "{\"error\":\"api unauthorized\"}" 401
        onForbidden := fun _ => Response.json "{\"error\":\"api forbidden\"}" 403 }
      cors := some { origins := .allowList ["https://client.example"] }
      rateLimit := some {
        config := { bucket := { count := 1, period_ms := 1000, burst := 1 }, keys_max := 8, sweep_ms := 5000 }
        keyOf := fun _ _ => some "api-global" }
      endpoints := [
        .write "api-items" rApiItems .required (policy := RoutePolicy.api)
          fun r => return Response.json s!"\{\"bot\":\"{r.me.user}\"}" 201 ] }

    let effRouter : Router MockAuthDb String
        (fun R => MockAuthDb → Db.Outcome String (R × MockAuthDb × Nat)) :=
      Router.of [publicSub.mount, appSub.mount, apiSub.mount] (proxy := proxyCfg) (trailingSlash := .redirect)
    let lb0 : Loopback MockAuthDb String
        (fun R => MockAuthDb → Db.Outcome String (R × MockAuthDb × Nat)) := {
      router := effRouter
      runCmd := fun _ _ db c => c db
      db := {} }
    let (lb1, rSu1) := lb0.send { method := .post, path := ["signup"], body := "alice:pw1".toUTF8 }
    let (lb2, rSu2) := lb1.send { method := .post, path := ["signup"], body := "admin:pw2".toUTF8 }
    let (lb3, rLiAlice) := lb2.send { method := .post, path := ["login"], body := "alice:pw1".toUTF8 }
    let (lb4, rLiAdmin) := lb3.send { method := .post, path := ["login"], body := "admin:pw2".toUTF8 }
    let aliceCookie := (rLiAlice.header? "set-cookie").getD ""
    let adminCookie := (rLiAdmin.header? "set-cookie").getD ""
    let (lb5, rProf) := lb4.send { method := .get, path := ["app", "profile"], headers := [("cookie", aliceCookie)] }
    let (lb6, rAdminDeny) := lb5.send { method := .get, path := ["app", "admin"], headers := [("cookie", aliceCookie)] }
    let (lb7, rAdminOk) := lb6.send { method := .get, path := ["app", "admin"], headers := [("cookie", adminCookie)] }
    -- Logout revokes session in DB -> subsequent profile fails with 401
    let (lb8, rLogout) := lb7.send {
      method := .post, path := ["app", "logout"]
      headers := [("cookie", aliceCookie), ("x-csrf-token", "csrf-tok-alice")] }
    let (lb9, rRevoked) := lb8.send { method := .get, path := ["app", "profile"], headers := [("cookie", aliceCookie)] }
    -- API sub-router: JSON 401, CORS, per-sub-router RateLimit 429
    let (lb10, rApiUnauth) := lb9.send { method := .post, path := ["api", "items"] }
    let (lb11, rApiOk) := (lb10.atTime (lb10.now_ms + 2000)).send {
      method := .post, path := ["api", "items"]
      headers := [("authorization", "Bearer api-key"), ("origin", "https://client.example")] }
    let (lb12, rApi429) := lb11.send {
      method := .post, path := ["api", "items"]
      headers := [("authorization", "Bearer api-key"), ("accept", "application/json")] }
    -- Stream, typed query 400, trailing slash 308, catchAll, 405 + Allow, mounted link
    let (_, rStr) := lb12.send { method := .get, path := ["stream"] }
    let (_, rQOk) := lb12.send { method := .get, path := ["search"], query := [("limit", "25")] }
    let (_, rQBad) := lb12.send { method := .get, path := ["search"], query := [("limit", "abc")] }
    let (_, r308) := lb12.send { method := .get, path := ["stream", ""], query := [("x", "1")] }
    let (_, rFile) := lb12.send { method := .get, path := ["files", "assets", "logo.png"] }
    let (_, rEff405) := lb12.send { method := .delete, path := ["signup"] }
    let appProfileLink := (appSub.under rAppProfile).link ()
    rSu1.status == 201 && rSu2.status == 201
      && rLiAlice.status == 200 && rLiAdmin.status == 200
      && rProf.status == 200 && bodyText rProf == "user=alice:n=2:v=5"
      && rProf.header? "x-sub" == some "app"
      && rAdminDeny.status == 403 && rAdminOk.status == 200 && bodyText rAdminOk == "admin=admin"
      && rLogout.status == 200 && rRevoked.status == 401
      && rApiUnauth.status == 401 && rApiUnauth.header? "content-type" == some "application/json"
      && rApiOk.status == 201 && rApiOk.header? "access-control-allow-origin" == some "https://client.example"
      && rApi429.status == 429 && rApi429.header? "content-type" == some "application/json"
      && rStr.status == 200 && bodyText rStr == "hello world"
      && rQOk.status == 200 && bodyText rQOk == "lim=25" && rQBad.status == 400
      && r308.status == 308 && r308.header? "location" == some "/stream?x=1"
      && rFile.status == 200 && bodyText rFile == "/assets/logo.png"
      && rEff405.status == 405 && rEff405.header? "allow" == some "POST"
      && appProfileLink == "/app/profile"

  p2cTests : List (String × Bool) :=
    -- 1. TrustedProxyConfig CIDR resolution & spoof resistance
    let fallbackCidr : Ip.Cidr := ⟨Ip.Addr.localhost, 32, by decide⟩
    let proxyCidr : Ip.Cidr := (Ip.Prefix.parse "10.0.0.0/8").getD fallbackCidr
    let proxyCfg : TrustedProxyConfig := {
      trustedCidrs := [proxyCidr]
      trustForwardedProto := true
      trustForwardedHost := false }
    let peerUntrusted := (Ip.parse "198.51.100.42").getD Ip.Addr.localhost
    let peerTrusted := (Ip.parse "10.2.3.4").getD Ip.Addr.localhost
    let realClient := (Ip.parse "203.0.113.9").getD Ip.Addr.localhost
    let spoofedReq : Request := {
      method := .get, path := []
      peerAddr := some peerUntrusted
      headers := [("host", "real.example"), ("x-forwarded-for", "1.2.3.4"),
        ("x-forwarded-proto", "https"), ("x-forwarded-host", "evil.example")] }
    let proxiedReq : Request := {
      method := .get, path := []
      peerAddr := some peerTrusted
      headers := [("host", "internal.local"),
        ("x-forwarded-for", "198.51.100.7, 203.0.113.9, 10.9.8.7"),
        ("x-forwarded-proto", "https"), ("x-forwarded-host", "public.example")] }
    let noPeerReq : Request := {
      method := .get, path := []
      headers := [("host", "real.example"), ("x-forwarded-for", "1.2.3.4"),
        ("x-forwarded-proto", "https")] }
    let resSpoof := spoofedReq.resolveClient proxyCfg
    let resProxied := proxiedReq.resolveClient proxyCfg
    let resHostTrusted := proxiedReq.resolveClient { proxyCfg with trustForwardedHost := true }
    let resNoPeer := noPeerReq.resolveClient proxyCfg

    -- 2. Single-pass Request.parseMultipart
    let mpParts : List Multipart.Part := [
      { headers := [("content-disposition", "form-data; name=\"csrf\"")], body := "tok1".toUTF8 },
      { headers := [("content-disposition", "form-data; name=\"avatar\"; filename=\"a.png\""),
                    ("content-type", "image/png")], body := "PNGDATA".toUTF8 } ]
    let mpReq : Request := {
      method := .post, path := ["upload"]
      headers := [("content-type", "multipart/form-data; boundary=\"b1\"")]
      body := Multipart.write "b1" mpParts }
    let mpParsed := mpReq.parseMultipart
    let mpZeroBody := { mpParsed with body := .empty }
    let mpSinglePassOk :=
      mpParsed.parsedMultipart.isSome
        && mpZeroBody.field? "csrf" == some "tok1"
        && (mpZeroBody.file? "avatar").map (·.body) == some "PNGDATA".toUTF8

    -- 3. Path.int64, RoutePath.catchAll, Route.under, Query, TrailingSlashPolicy
    let int64Route : Route Int64 Unit := .get ("posts" /> .int64)
    let int64Cases : List Int64 := [0, 42, -7, Int64.maxValue, Int64.minValue]
    let int64RoundTrip := int64Cases.all fun n =>
      Path.parseInt64? (Path.printInt64 n) == some n
        && (int64Route.match? { method := .get, path := ["posts", Path.printInt64 n] }).isSome
    let int64Rejects :=
      ["007", "+5", "-0", "9223372036854775808", "-9223372036854775809", "abc"].all fun s =>
        (Path.parseInt64? s).isNone
    let filesRoute : Route (Unit × List Slug) Unit := .catchAllGet (.seg "files")
    let sAssets : Slug := ⟨"assets", by decide⟩
    let sLogo : Slug := ⟨"logo.png", by decide⟩
    let filesLink := filesRoute.link ((), [sAssets, sLogo])
    let filesMatched := filesRoute.match? { method := .get, path := ["files", "assets", "logo.png"] }
    let filesTraversal := filesRoute.match? { method := .get, path := ["files", "..", "etc"] }
    let mountedBase : Route Int64 Unit := .get ("items" /> .int64)
    let mountedPrefixed := mountedBase.under ["api", "v1"]
    let qSpec := Query.both (Query.reqString "q")
      (Query.both (Query.optInt64 "cursor")
        (Query.both (Query.flag "draft" false)
          (Query.both (Query.manyString "tag") (Query.manyInt64 "id"))))
    let qGood := qSpec.parse [("q", "lean"), ("cursor", "-5"), ("draft", "yes"),
      ("tag", "a"), ("tag", "b"), ("id", "10"), ("id", "20")]
    let qBad := qSpec.parse [("q", "lean"), ("cursor", "not-a-num")]
    let qMissing := qSpec.parse [("cursor", "1")]
    let tsRedir := TrailingSlashPolicy.redirect.redirectTarget? {
      method := .get, path := ["posts", ""], query := [("page", "2")] }

    -- 4. 405 + Allow & Accept negotiation on Router
    let lbBase := startNotesLb appRouter (now_ms := 200_000)
    let (_, r405Text) := lbBase.send { method := .delete, path := ["items"] }
    let (_, r405Json) := lbBase.send {
      method := .delete, path := ["items"], headers := [("accept", "application/json")] }
    let (_, r404Json) := lbBase.send {
      method := .get, path := ["nope"], headers := [("accept", "application/json")] }
    let (_, r404HtmlPref) := lbBase.send {
      method := .get, path := ["nope"]
      headers := [("accept", "text/html;q=0.9, application/json;q=0.5")] }
    let (_, r404JsonZero) := lbBase.send {
      method := .get, path := ["nope"]
      headers := [("accept", "application/json;q=0")] }

    -- 5. RateLimitPolicy on Router + Loopback
    let rlPolicy : RateLimitPolicy := {
      config := { bucket := { count := 1, period_ms := 1000, burst := 2 }, keys_max := 16, sweep_ms := 5000 } }
    let rlSub : SubRouter NotesDb String (TxnM NotesDb String) Unit Unit RouterCall RouterReply := {
      name := "rl"
      endpoints := [Endpoint.read "ping" (.get (.seg "ping")) .anon fun _ => return Response.text "pong" 200] }
    let rlRouter : Router NotesDb String (TxnM NotesDb String) RouterCall RouterReply :=
      Router.of [rlSub.mount] (proxy := proxyCfg) (rateLimit := some rlPolicy)
    let lbRl0 := startNotesLb rlRouter (now_ms := 10_000)
    let rlReq1 : Request := {
      method := .get, path := ["ping"], peerAddr := some peerTrusted
      headers := [("x-forwarded-for", "203.0.113.9"), ("accept", "application/json")] }
    let rlReqOther : Request := {
      method := .get, path := ["ping"], peerAddr := some peerUntrusted }
    let (lbRl1, rl1) := lbRl0.send rlReq1
    let (lbRl2, rl2) := lbRl1.send rlReq1
    let (lbRl3, rl3) := lbRl2.send rlReq1
    let (lbRl4, rlOther) := lbRl3.send rlReqOther
    let (_, rlRefilled) := (lbRl4.atTime 12_000).send rlReq1

    -- 6. Router end-to-end: checkDb revocation + mounted SubRouters + AuthZ + RateLimit
    --    (extracted to `effScenarioOk` below to keep LCNF compilation within heartbeats)

    -- 7. Static completeness: MIME types (.wasm/.pdf/.mp4/.avif/.webp/.woff2/.mjs), Range 206/416,
    --    Last-Modified/If-Modified-Since 304, Accept-Encoding gzip/br
    let staticMimeOk :=
      Static.contentTypeOf "mod.wasm" == "application/wasm"
        && Static.contentTypeOf "doc.pdf" == "application/pdf"
        && Static.contentTypeOf "clip.mp4" == "video/mp4"
        && Static.contentTypeOf "pic.avif" == "image/avif"
        && Static.contentTypeOf "pic.webp" == "image/webp"
        && Static.contentTypeOf "font.woff2" == "font/woff2"
        && Static.contentTypeOf "mod.mjs" == "text/javascript; charset=utf-8"
    let lmUnix : Int := 1_700_000_000
    let lmHttpDate := (TimeFormat.printHttpDate? (Civil.DateTime.ofUnix lmUnix)).getD ""
    let olderHttpDate := (TimeFormat.printHttpDate? (Civil.DateTime.ofUnix (lmUnix - 3600))).getD ""
    let wasmAsset : Static.Asset :=
      (Static.Asset.ofBytes ["static", "app.wasm"] "0123456789".toUTF8)
        |>.withLastModifiedUnix lmUnix
        |>.withEncoding "gzip" "GZIPBYTES".toUTF8
    let stFull := Static.respond wasmAsset { method := .get, path := ["static", "app.wasm"] }
    let stRange := Static.respond wasmAsset {
      method := .get, path := ["static", "app.wasm"], headers := [("range", "bytes=2-5")] }
    let stOpenRange := Static.respond wasmAsset {
      method := .get, path := ["static", "app.wasm"], headers := [("range", "bytes=7-")] }
    let stSuffixRange := Static.respond wasmAsset {
      method := .get, path := ["static", "app.wasm"], headers := [("range", "bytes=-3")] }
    let st416 := Static.respond wasmAsset {
      method := .get, path := ["static", "app.wasm"], headers := [("range", "bytes=50-60")] }
    let st416Zero := Static.respond wasmAsset {
      method := .get, path := ["static", "app.wasm"], headers := [("range", "bytes=-0")] }
    let stIms304 := Static.respond wasmAsset {
      method := .get, path := ["static", "app.wasm"], headers := [("if-modified-since", lmHttpDate)] }
    let stImsOlder := Static.respond wasmAsset {
      method := .get, path := ["static", "app.wasm"], headers := [("if-modified-since", olderHttpDate)] }
    let stInmPrecedence := Static.respond wasmAsset {
      method := .get, path := ["static", "app.wasm"]
      headers := [("if-none-match", "\"different\""), ("if-modified-since", lmHttpDate)] }
    let stGzip := Static.respond wasmAsset {
      method := .get, path := ["static", "app.wasm"]
      headers := [("accept-encoding", "deflate, gzip;q=0.8")] }
    let stGzipZero := Static.respond wasmAsset {
      method := .get, path := ["static", "app.wasm"]
      headers := [("accept-encoding", "gzip;q=0")] }

    [ ("trusted proxy: untrusted or absent peer ignores X-Forwarded-*, trusted CIDR walks XFF right-to-left",
        resSpoof.clientIp == some peerUntrusted && resSpoof.proto == "http" && resSpoof.host == some "real.example"
          && resProxied.clientIp == some realClient && resProxied.proto == "https" && resProxied.host == some "internal.local"
          && resHostTrusted.host == some "public.example"
          && resNoPeer.clientIp == none && resNoPeer.proto == "http"),
      ("multipart: Request.parseMultipart parses once and caches parts for field? and file?",
        mpSinglePassOk),
      ("routes: Path.int64, RoutePath.catchAll, Route.under, Query, and TrailingSlashPolicy round-trip and reject invalid input",
        int64RoundTrip && int64Rejects
          && filesLink == "/files/assets/logo.png"
          && (match filesMatched with | some (((), [a, b]), .ok ()) => a == sAssets && b == sLogo | _ => false)
          && filesTraversal.isNone
          && mountedPrefixed.link 99 == "/api/v1/items/99"
          && (match mountedPrefixed.match? { method := .get, path := ["api", "v1", "items", "99"] } with
              | some (99, .ok ()) => true | _ => false)
          && (match qGood with | .ok v => v == ("lean", (some (-5), (true, (["a", "b"], [10, 20])))) | .error _ => false)
          && (qBad matches .error _) && (qMissing matches .error _)
          && tsRedir == some "/posts?page=2"),
      ("router: 405 Method Not Allowed emits Allow header and Accept negotiates JSON vs text framework errors",
        r405Text.status == 405 && r405Text.header? "allow" == some "POST"
          && r405Text.header? "content-type" == some "text/plain; charset=utf-8"
          && r405Json.status == 405 && r405Json.header? "allow" == some "POST"
          && r405Json.header? "content-type" == some "application/json"
          && (bodyText r405Json).contains "\"status\":405"
          && r404Json.status == 404 && r404Json.header? "content-type" == some "application/json"
          && r404HtmlPref.status == 404 && r404HtmlPref.header? "content-type" == some "text/plain; charset=utf-8"
          && r404JsonZero.status == 404 && r404JsonZero.header? "content-type" == some "text/plain; charset=utf-8"),
      ("loopback: Loopback enforces RateLimitPolicy per trusted client IP with JSON 429 and refill",
        rl1.status == 200 && rl2.status == 200
          && rl3.status == 429 && rl3.header? "content-type" == some "application/json"
          && rlOther.status == 200 && rlRefilled.status == 200),
      ("router: unified Handler, mounted SubRouters, checkDb revocation, AuthZ, CORS, and RateLimit",
        effScenarioOk proxyCfg),
      ("router: modelled outside calls, O(1)-RAM StreamSource pull streaming, and terminal CORS/security headers",
        let effExOk : Bool :=
          let extSub : SubRouter Unit String (fun α => Unit → α) Unit Unit String String := {
            name := "ext"
            cors := some { origins := .allowList ["https://stream.example"] }
            endpoints := [
              Endpoint.read "ext-echo" (.get (.seg "ext")) .anon
                (policy := some { csrf := false, securityHeaders := false }) fun _ => do
                  let v ← match ← HandlerM.call ":ok" 1000 with
                    | .answer s => pure s
                    | .unknown => pure "err"
                  return Response.text v 200,
              Endpoint.read "pull" (.get (.seg "pull")) .anon
                (policy := some { csrf := false, securityHeaders := true }) fun _ =>
                  HandlerM.streamPullResponse 200 [("content-type", "text/html; charset=utf-8")] {
                    State := Nat
                    init := 0
                    step := fun n =>
                      if n < 3 then
                        .call s!"{n};" 1000 fun
                          | .answer s => .yield s.toUTF8 (n + 1)
                          | .unknown => .done
                      else .done } ]
          }
          let extRouter : Router Unit String (fun α => Unit → α) String String :=
            Router.of [extSub.mount]
          let lb : Loopback Unit String (fun α => Unit → α) String String := {
            router := extRouter
            runCmd := fun _ _ _ c => .ok (c (), (), 0)
            outside := Mem.held (Rpc.Fake.stateless fun c => .answer ("redis" ++ c.request))
            db := () }
          let (_, rExt) := lb.send { method := .get, path := ["ext"] }
          let (_, rPull) := lb.send { method := .get, path := ["pull"], headers := [("origin", "https://stream.example")] }
          rExt.status == 200 && bodyText rExt == "redis:ok"
            && rPull.status == 200 && bodyText rPull == "redis0;redis1;redis2;"
            && rPull.header? "access-control-allow-origin" == some "https://stream.example"
            && (rPull.header? "x-content-type-options").isSome
        effExOk),
      ("router: universe-polymorphic QueryM/TxnM, typed domain abort E (4xx/503/504), finalizeResponse, Form.overrideMethod, and Route HTML helpers",
        let polyAndParityOk : Bool :=
          -- 1. Universe-polymorphic QueryM/TxnM (Type -> Type 1) pass directly into Router
          let rRead : Route Unit Unit := .get (.seg "notes")
          let rDel : Route Int64 Unit := .delete ("notes" /> .int64)
          let rPage : Route Unit Unit := .get (.seg "page")
          let scanNotes : Db.QueryM Db.Sql.State String (List Db.Sql.Row) :=
            DbM.read (.vacuous {
              sql := .scan { table := notes.table, limit := 10 }
              decode := fun | .rows rs => .ok rs | _ => .error "expected rows"
              eval := fun _ => [] }) .pure
          let typedSub : SubRouter Db.Sql.State String (Db.TxnM Db.Sql.State String) Unit := {
            name := "typed"
            auth := { flash := some flashCfg, keys := some testKeys }
            endpoints := [
              Endpoint.read "read" rRead .anon (policy := some { csrf := false, securityHeaders := false })
                fun _ => do
                  match ← HandlerM.query scanNotes with
                  | .ok ns => return Response.text s!"count={ns.length}"
                  | .error e => return Response.text e 422,
              Endpoint.write "del" rDel .anon (policy := some { csrf := false, securityHeaders := false })
                fun r => return Response.text s!"deleted={r.captures.toInt}" 200,
              Endpoint.read "page" rPage .anon (policy := some { csrf := false, securityHeaders := true })
                fun _ => return Response.html "<p>hi</p>" 200
            ]
          }
          let typedRouter : Router Db.Sql.State String (Db.TxnM Db.Sql.State String) :=
            Router.of [typedSub.mount]
          let lbTyped : Loopback Db.Sql.State String (Db.TxnM Db.Sql.State String) := {
            router := typedRouter
            runQuery := fun m db q =>
              match Db.Memory.runDbMTracked false m (fun _ => 0) q 0 db with
              | .ok (a, _, _, _, _) => .ok a
              | .error (.aborted e) => .aborted e
              | .error (.sql why) => .failed (.refused why)
            runCmd := fun m _ db t =>
              match Db.Memory.runDbMTracked false m (fun _ => 0) t 0 db with
              | .ok (a, db', _, _, _) => .ok (a, db', 1)
              | .error (.aborted e) => .aborted e
              | .error (.sql why) => .failed (.refused why)
            db := Sql.State.empty schema }
          let (_, rCount) := lbTyped.send { method := .get, path := ["notes"] }
          -- Form.overrideMethod turns POST _method=DELETE into DELETE /notes/42
          let (_, rOverDel) := lbTyped.send {
            method := .post, path := ["notes", "42"]
            headers := [("content-type", "application/x-www-form-urlencoded")]
            body := "_method=DELETE".toUTF8 }
          -- finalizeResponse adds HTML security headers and clears flash cookie on 2xx HTML
          let flashAt_s := lbTyped.now_ms / 1000
          let signedFlashResp := (Flash.set testKeys flashCfg flashAt_s "hello-flash" (Response.empty 303)).getD (Response.empty 500)
          let signedFlashPair := ((signedFlashResp.header? "set-cookie").getD "").splitOn ";" |>.headD ""
          let (_, rPageRes) := lbTyped.send {
            method := .get, path := ["page"]
            headers := [("cookie", signedFlashPair)] }
          -- Typed domain abort E (non-String) preserved across Router + HandlerM.query
          let rDom : Route Slug Unit := .get ("dom" /> .slug)
          let domSub : SubRouter SimStore Nat (TxnM SimStore Nat) Unit := {
            name := "dom"
            endpoints := [
              Endpoint.read "dom" rDom .anon (policy := some { csrf := false, securityHeaders := false })
                fun r => do
                  let q : QueryM SimStore Nat String :=
                    if r.captures.text == "abort" then DbM.abort 409 else pure "good"
                  match ← HandlerM.query q with
                  | .ok s => return Response.text s 200
                  | .error code => return Response.text s!"domain:{code}" code

            ]
          }
          let lbDom : Loopback SimStore Nat (TxnM SimStore Nat) := {
            router := Router.of [domSub.mount]
            runQuery := fun m mode q =>
              match mode with
              | .fail => .failed .unavailable
              | .unknown => .unknown "commit timeout"
              | .ok =>
                match q.runQuery m mode with
                | .ok a => .ok a
                | .error e => .aborted e
            runCmd := fun m ids mode t =>
              match t.run m ids 0 mode with
              | .ok a => .ok a
              | .error e => .aborted e
            db := .ok }
          let (_, dOk) := lbDom.send { method := .get, path := ["dom", "ok"] }
          let (_, dAbort) := lbDom.send { method := .get, path := ["dom", "abort"] }
          let (_, dFail) := { lbDom with db := .fail }.send { method := .get, path := ["dom", "fail"] }
          let (_, dUnk) := { lbDom with db := .unknown }.send { method := .get, path := ["dom", "unk"] }
          -- Route directly accepted by Form and Hx.* helpers
          let trForm := (Form rDel 42 (csrf := .originOnly) (htmx := true)).render
          let trHx := (<div {Hx.request rRead ()}></div>).render
          let handle : LiveToken :=
            { route := "/page?q=a%20b", version := 1, token := some "tok", versionHeader := some "1" }
          let spliced : List Html.Attr :=
            [⟨"id", some "other"⟩, ⟨"DATA-LANES-LIVE", some "/other"⟩, ⟨"class", some "c"⟩]
          let trLive := (<Live of={handle} id={.lit "r"} {spliced}>"x"</Live>).render
          let trRedir := (Response.empty 200).hxRedirect rRead ()
          rCount.status == 200 && bodyText rCount == "count=0"
            && rOverDel.status == 200 && bodyText rOverDel == "deleted=42"
            && rPageRes.status == 200
            && (rPageRes.header? "x-content-type-options").isSome
            && (rPageRes.header? "set-cookie").any (fun c => c.contains (Flash.cookieName flashCfg) && c.contains "Max-Age=0")
            && dOk.status == 200 && bodyText dOk == "good"
            && dAbort.status == 409 && bodyText dAbort == "domain:409"
            && dFail.status == 503 && dUnk.status == 504
            && trForm.contains "hx-delete=\"/notes/42\""
            && trHx.contains "hx-get=\"/notes\""
            && trLive == "<div id=\"r\" data-lanes-live=\"/page?q=a%20b\" data-lanes-token=\"tok\" data-lanes-version=\"1\" class=\"c\">x</div><script src=\"/_lanes/live.js\" defer=\"defer\"></script>"
            && trRedir.header? "hx-redirect" == some "/notes"
        polyAndParityOk),
      ("static: .wasm/.pdf/.mp4/.avif MIME types, Range 206/416, Last-Modified/If-Modified-Since 304, and Accept-Encoding negotiation",
        staticMimeOk
          && stFull.status == 200 && stFull.header? "content-type" == some "application/wasm"
          && stFull.header? "accept-ranges" == some "bytes"
          && stFull.header? "last-modified" == some lmHttpDate
          && stFull.header? "vary" == some "Accept-Encoding"
          && stRange.status == 206 && bodyText stRange == "2345"
          && stRange.header? "content-range" == some "bytes 2-5/10"
          && stOpenRange.status == 206 && bodyText stOpenRange == "789"
          && stSuffixRange.status == 206 && bodyText stSuffixRange == "789"
          && st416.status == 416 && st416.body.isEmpty && st416.header? "content-range" == some "bytes */10"
          && st416Zero.status == 416 && st416Zero.body.isEmpty
          && stIms304.status == 304 && stIms304.body.isEmpty
          && stImsOlder.status == 200 && stInmPrecedence.status == 200
          && stGzip.status == 200 && stGzip.header? "content-encoding" == some "gzip"
          && bodyText stGzip == "GZIPBYTES"
          && stGzipZero.status == 200 && (stGzipZero.header? "content-encoding").isNone),
      ("static: unhashed Asset.ofBytes / Asset.ofText default to no-cache while immutable opts in",
        let txt := Static.Asset.ofText ["static", "app.css"] "body{}"
        let bin := Static.Asset.ofBytes ["static", "app.bin"] "abc".toUTF8
        let imm := txt.immutable
        let resp200 := Static.serve [txt] { method := .get, path := txt.path }
        let resp304 := Static.serve [txt] {
          method := .get, path := txt.path
          headers := [("if-none-match", txt.etag)] }
        txt.cacheControl == "no-cache"
          && bin.cacheControl == "no-cache"
          && imm.cacheControl == Static.immutableCacheControl
          && (match resp200 with
              | some r => r.status == 200 && r.header? "cache-control" == some "no-cache"
              | none => false)
          && (match resp304 with
              | some r => r.status == 304 && r.header? "cache-control" == some "no-cache"
              | none => false)),
      ("static: Asset.fingerprinted inserts content hash into URL, marks immutable, and serves 200/304",
        let bodyA := "body{color:#111}"
        let bodyB := "body{color:#222}"
        let hashA := Static.fingerprintOf bodyA.toUTF8
        let hashB := Static.fingerprintOf bodyB.toUTF8
        let fpCss := (Static.Asset.ofText ["style.css"] bodyA).fingerprinted
        let fpCssB := (Static.Asset.ofText ["style.css"] bodyB).fingerprinted
        let fpMultiDot := (Static.Asset.ofText ["app.min.js"] bodyA).fingerprinted
        let fpNoExt := (Static.Asset.ofText ["LICENSE"] bodyA).fingerprinted
        let fpDotfile := (Static.Asset.ofText [".hidden"] bodyA).fingerprinted
        let fpNested := (Static.Asset.ofText ["static", "css", "site.css"] bodyA).fingerprinted
        let fpEmpty := (Static.Asset.ofText [] bodyA).fingerprinted
        let served200 := Static.serve [fpCss] { method := .get, path := fpCss.path }
        let servedUnhashed := Static.serve [fpCss] { method := .get, path := ["style.css"] }
        let served304 := Static.serve [fpCss] {
          method := .get, path := fpCss.path
          headers := [("if-none-match", fpCss.etag)] }
        hashA.length == 16 && hashA != hashB
          && fpCss.path == [s!"style.{hashA}.css"]
          && fpCss.url == s!"/style.{hashA}.css"
          && fpCss.url != fpCssB.url
          && fpCss.contentType == "text/css; charset=utf-8"
          && fpCss.cacheControl == Static.immutableCacheControl
          && fpMultiDot.path == [s!"app.min.{hashA}.js"]
          && fpNoExt.path == [s!"LICENSE.{hashA}"]
          && fpDotfile.path == [s!".hidden.{hashA}"]
          && fpNested.path == ["static", "css", s!"site.{hashA}.css"]
          && fpNested.url == s!"/static/css/site.{hashA}.css"
          && fpEmpty.path == [hashA]
          && servedUnhashed.isNone
          && (match served200 with
              | some r =>
                r.status == 200 && bodyText r == bodyA
                  && r.header? "etag" == some fpCss.etag
                  && r.header? "cache-control" == some Static.immutableCacheControl
                  && r.header? "content-type" == some "text/css; charset=utf-8"
              | none => false)
          && (match served304 with
              | some r =>
                r.status == 304 && r.body.isEmpty
                  && r.header? "cache-control" == some Static.immutableCacheControl
              | none => false)),
      ("router: mounted CORS answers only preflights for a matching endpoint and leaves GET alone",
        let sub : SubRouter Unit String (TxnM Unit String) Unit := {
          name := "api", prefixSegs := ["v1"]
          cors := some { origins := .allowList ["https://sub.example"], allowMethods := [.get] }
          endpoints := [Endpoint.read "ping" (.get (.seg "ping")) .anon (policy := RoutePolicy.api)
            fun _ => return Response.text "ok"] }
        let lb := Loopback.ofSchema (Router.of [sub.mount]) id ()
        let origin := ("origin", "https://sub.example")
        let requested := ("access-control-request-method", "GET")
        let pre : Request := { method := .options, path := ["v1", "ping"], headers := [origin, requested] }
        let status (req : Request) := (lb.send req).2.status
        status pre == 204
          && status { pre with headers := [("origin", "https://other.example"), requested] } == 403
          && status { pre with path := ["v1", "missing"] } == 404
          && status { pre with headers := [origin] } == 405
          && status { pre with method := .get } == 200),
      ("router: sub-router cors attaches Access-Control-Allow-Origin on 429 rate-limit refusals in Loopback.send and Serving.enter",
        let subCors : Cors.Config := { origins := .allowList ["https://sub.example"] }
        let subRl : RateLimitPolicy := {
          config := { bucket := { count := 1, period_ms := 60000, burst := 1 }, keys_max := 8, sweep_ms := 60000 }
          keyOf := fun _ _ => some "k" }
        let sub : SubRouter Unit String (TxnM Unit String) Unit := {
          name := "sub"
          prefixSegs := ["api"]
          cors := some subCors
          rateLimit := some subRl
          endpoints := [Endpoint.read "ping" (.get (.seg "ping")) .anon (policy := RoutePolicy.api) fun _ => return Response.text "ok"] }
        let r : Router Unit String (TxnM Unit String) := Router.of [sub.mount]
        let req : Request := {
          method := .get, path := ["api", "ping"]
          headers := [("origin", "https://sub.example")], arrived_ms := 1000 }
        let (lb1, lbOk) := (Loopback.ofSchema r id ()).send req
        let (_, lb429) := lb1.send req
        let cfg : Serving.Config Unit String (TxnM Unit String) := {
          router := r, live := false, liveOffCore := false
          script := fun _ => none, watches := false }
        let servedResp : List (Serving.Effect Unit String (TxnM Unit String)) → Option Response
          | [.answer _ resp] => some resp
          | _ => none
        let (s1, t1, m1, effs1) := driveServingEnter cfg {} {} {} 1 req
        let (_, _, _, effs2) := driveServingEnter cfg s1 t1 m1 2 req
        lbOk.status == 200 && lbOk.header? "access-control-allow-origin" == some "https://sub.example"
          && lb429.status == 429 && lb429.header? "access-control-allow-origin" == some "https://sub.example"
          && (servedResp effs1).any (fun x => x.status == 200 && x.header? "access-control-allow-origin" == some "https://sub.example")
          && (servedResp effs2).any (fun x => x.status == 429 && x.header? "access-control-allow-origin" == some "https://sub.example")),
      ("router: TrailingSlashPolicy.redirect strips leading empty segments so GET //evil.com/ never emits a protocol-relative Location",
        let sub : SubRouter Unit String (TxnM Unit String) Unit := {
          name := "sub"
          endpoints := [Endpoint.read "host" (.get (.seg "evil.com")) .anon (policy := RoutePolicy.api) fun _ => return Response.text "ok"] }
        let r : Router Unit String (TxnM Unit String) := Router.of [sub.mount] (trailingSlash := .redirect)
        let req1 : Request := { method := .get, path := ["", "evil.com", ""] }
        let req2 : Request := { method := .get, path := ["", "", "a", "b", ""], query := [("k", "v")] }
        let reqRoot : Request := { method := .get, path := ["", "", ""] }
        let (_, redir1) := (Loopback.ofSchema r id ()).send req1
        let (_, redir2) := (Loopback.ofSchema r id ()).send req2
        TrailingSlashPolicy.redirect.redirectTarget? req1 == some "/evil.com"
          && TrailingSlashPolicy.redirect.redirectTarget? reqRoot == some "/"
          && redir1.status == 308 && redir1.header? "location" == some "/evil.com"
          && redir2.status == 308 && redir2.header? "location" == some "/a/b?k=v"),
      ("serving: Serving.enter answers OPTIONS /_lanes/live CORS preflight when live is enabled",
        let corsCfg : Cors.Config := {
          origins := .allowList ["https://live.example"] (credentials := true)
          allowMethods := [.get, .post]
          allowHeaders := ["content-type"] }
        let r : Router Unit String (TxnM Unit String) := Router.of [] (cors := some corsCfg)
        let cfg : Serving.Config Unit String (TxnM Unit String) := {
          router := r, live := true, liveOffCore := false
          script := fun _ => none, watches := true }
        let servedResp : List (Serving.Effect Unit String (TxnM Unit String)) → Option Response
          | [.answer _ resp] => some resp
          | _ => none
        let preOkReq : Request := {
          method := .options, path := Live.streamPath
          headers := [("origin", "https://live.example"), ("access-control-request-method", "POST"),
            ("access-control-request-headers", "content-type")] }
        let preBadReq : Request := {
          method := .options, path := Live.streamPath
          headers := [("origin", "https://evil.example"), ("access-control-request-method", "POST")] }
        let (_, effOk) := Serving.enter cfg {} 10 preOkReq
        let (_, effBad) := Serving.enter cfg {} 11 preBadReq
        (servedResp effOk).any (fun resp =>
          resp.status == 204
            && resp.header? "access-control-allow-origin" == some "https://live.example"
            && resp.header? "access-control-allow-credentials" == some "true")
          && (servedResp effBad).any (fun resp =>
            resp.status == 403 && (resp.header? "access-control-allow-origin").isNone)),
      ("router: 308 trailing-slash redirect leaves endpoint = none and does not consume sub-router rate-limit budget",
        redirectRateLimitOk),
      ("serving: top-level router.rateLimit governs POST and GET /_lanes/live before subscription or stream allocation",
        servingTopRateLimitLiveOk),
      ("router: the default rate-limit key counts an IPv6 client by its /64 and an IPv4-mapped one as IPv4",
        rateLimitDefaultKeyOk),
      ("loopback: streamPull calls use post-program nextCall and advance nextCall per stream call, and no-op txns leave commits unchanged",
        loopbackStreamAndNoopOk),
      ("access: default .required fails closed (401), .role enforces 401/403/200, .optional passes none/some, and .anon passes ()",
        let sub : SubRouter Unit String Db.NoCmd (String × Bool) := {
          name := "sub"
          auth := {
            verify := fun _ req =>
              match req.header? "x-user" with
              | some "admin" => some { cred := ("admin", true), source := .header }
              | some u => some { cred := (u, false), source := .cookie s!"s-{u}" }
              | none => none
            keys := some testKeys }
          endpoints := [
            Endpoint.read "req" (.get (.seg "req")) .required fun r =>
              return Response.text s!"req:{r.me.user.1}:{!r.me.csrfToken.isEmpty}",
            Endpoint.read "role" (.get (.seg "role"))
              (.role fun (u, isAdm) => if isAdm then some u else none)
              fun r => return Response.text s!"adm:{r.me.user}:{r.me.csrfToken.isEmpty}",
            Endpoint.read "opt" (.get (.seg "opt")) .optional fun r =>
              return Response.text (match r.me with | some me => s!"some:{me.user.1}" | none => "none"),
            Endpoint.read "anon" (.get (.seg "anon")) .anon fun _ =>
              return Response.text "anon:unit"
          ] }
        let lb := Loopback.ofUnit (Router.of [sub.mount])
        let (_, reqUnauth) := lb.send { method := .get, path := ["req"] }
        let (_, reqAlice) := lb.send { method := .get, path := ["req"], headers := [("x-user", "alice")] }
        let (_, roleUnauth) := lb.send { method := .get, path := ["role"] }
        let (_, roleAlice) := lb.send { method := .get, path := ["role"], headers := [("x-user", "alice")] }
        let (_, roleAdmin) := lb.send { method := .get, path := ["role"], headers := [("x-user", "admin")] }
        let (_, optUnauth) := lb.send { method := .get, path := ["opt"] }
        let (_, optAlice) := lb.send { method := .get, path := ["opt"], headers := [("x-user", "alice")] }
        let (_, anonUnauth) := lb.send { method := .get, path := ["anon"] }
        let (_, anonAlice) := lb.send { method := .get, path := ["anon"], headers := [("x-user", "alice")] }
        (sub.mount.endpoints.map (·.auth)) == [.required, .required, .anyRead, .anon]
          && reqUnauth.status == 401
          && reqAlice.status == 200 && bodyText reqAlice == "req:alice:true"
          && roleUnauth.status == 401
          && roleAlice.status == 403
          && roleAdmin.status == 200 && bodyText roleAdmin == "adm:admin:true"
          && optUnauth.status == 200 && bodyText optUnauth == "none"
          && optAlice.status == 200 && bodyText optAlice == "some:alice"
          && anonUnauth.status == 200 && bodyText anonUnauth == "anon:unit"
          && anonAlice.status == 200 && bodyText anonAlice == "anon:unit"),
      ("auth: AuthScheme with Cred ≠ U (Cred := String, U := Nat, resolve := .db) resolves opaque token via QueryM before handler runs",
        authCredNeqUserOk),
      ("endpoint: Endpoint.read serves GET/HEAD as ReadHandlerM, Endpoint.write serves POST, and Endpoint.writeGet serves state-changing GET",
        let sub : SubRouter NotesDb String (TxnM NotesDb String) Unit := {
          name := "sub"
          endpoints := [
            Endpoint.read "head-only" (.head (.seg "head-only")) .anon (policy := RoutePolicy.api)
              fun _ => return Response.text "",
            Endpoint.read "get-read" (.get (.seg "get-read")) .anon (policy := RoutePolicy.api)
              fun _ => do
                match ← HandlerM.query listQuery with
                | .ok ns => return Response.text s!"n={ns.length}"
                | .error _ => return Response.text "err" 500,
            Endpoint.write "post-write" (.post (.seg "post-write")) .anon (policy := RoutePolicy.api)
              fun _ => do
                match ← HandlerM.cmd (addTxn "a" "post") with
                | .ok n => return Response.text s!"post:{n.id.toInt}" 201
                | .error _ => return Response.text "err" 500,
            Endpoint.writeGet "get-write" (.get (.seg "get-write")) .anon (policy := RoutePolicy.api)
              fun _ => do
                match ← HandlerM.cmd (addTxn "a" "get") with
                | .ok n => return Response.text s!"get:{n.id.toInt}" 200
                | .error _ => return Response.text "err" 500
          ] }
        let lb0 := Loopback.ofSchema (Router.of [sub.mount]) id NotesDb.empty
        let (lb1, rHead) := lb0.send { method := .head, path := ["head-only"] }
        let (lb2, rHead405) := lb1.send { method := .get, path := ["head-only"] }
        let (lb3, rPost) := lb2.send { method := .post, path := ["post-write"] }
        let (lb4, rGetWrite) := lb3.send { method := .get, path := ["get-write"] }
        let (lb5, rGetRead) := lb4.send { method := .get, path := ["get-read"] }
        let (_, rHeadRead) := lb5.send { method := .head, path := ["get-read"] }
        rHead.status == 200
          && rHead405.status == 405 && rHead405.header? "allow" == some "HEAD"
          && rPost.status == 201 && bodyText rPost == "post:1"
          && rGetWrite.status == 200 && bodyText rGetWrite == "get:2"
          && rGetRead.status == 200 && bodyText rGetRead == "n=2"
          && rHeadRead.status == 200),
      ("program: HandlerM.randomBytes, compute, call, SubRouter.mapCall, SubRouter.mapCmd, and Loopback.ofUnit",
        let childCallSub : SubRouter Unit String Db.NoCmd Unit Unit ChildCall String := {
          name := "childCall"
          prefixSegs := ["child"]
          endpoints := [
            Endpoint.read "work" (.get (.seg "work")) .anon (policy := RoutePolicy.api) fun _ => do
              let rnd ← HandlerM.randomBytes 16
              let sum ← HandlerM.compute fun () => (List.range 10).foldl (· + ·) 0
              let echoed ← match ← HandlerM.call (.upper "hi") 250 with
                | .answer s => pure s
                | .unknown => pure "?"
              return Response.text s!"{rnd.val.size}:{Bytes.hex rnd.val}:{sum}:{echoed}"
          ] }
        let mappedCallSub := childCallSub.mapCall (A' := ParentReply) ParentCall.child fun
          | .answer (.text s) => .answer s
          | .answer .pong | .unknown => .unknown
        let parentCallSub : SubRouter Unit String Db.NoCmd Unit Unit ParentCall ParentReply := {
          name := "parentCall"
          endpoints := [
            Endpoint.read "ping" (.get (.seg "ping")) .anon (policy := RoutePolicy.api) fun _ => do
              match ← HandlerM.call .ping 100 with
              | .answer .pong => return Response.text "pong"
              | .answer (.text _) | .unknown => return Response.text "bad" 502
          ] }
        let unitRouter := Router.of [parentCallSub.mount, mappedCallSub.mount]
        let lbUnit0 := Loopback.ofUnit unitRouter <| Mem.held <| Rpc.Fake.stateless fun c =>
          match c.request with
          | .ping => .answer .pong
          | .child (.upper s) => .answer (.text s!"{s.toUpper}@{c.deadline_ms}")
        let (lbUnit1, u1) := lbUnit0.send { method := .get, path := ["child", "work"] }
        let (lbUnit2, u2) := lbUnit1.send { method := .get, path := ["child", "work"] }
        let (_, uPing) := lbUnit2.send { method := .get, path := ["ping"] }
        let parts1 := (bodyText u1).splitOn ":"
        let parts2 := (bodyText u2).splitOn ":"
        let hex1 := parts1.getD 1 ""
        let hex2 := parts2.getD 1 ""
        let unitOk := u1.status == 200 && u2.status == 200 && uPing.status == 200
          && bodyText uPing == "pong"
          && parts1.headD "" == "16" && hex1.length == 32 && hex2.length == 32 && hex1 != hex2
          && parts1.drop 2 == ["45", "HI@250"] && parts2.drop 2 == ["45", "HI@250"]
        -- SubRouter.mapCmd lifts child command algebra into parent command algebra
        let childCmdSub : SubRouter NotesDb String ChildCmd Unit := {
          name := "childCmd"
          prefixSegs := ["child"]
          endpoints := [
            Endpoint.write "bump" (.post (.seg "bump")) .anon (policy := RoutePolicy.api) fun _ => do
              match ← HandlerM.cmd .bump with
              | .ok n => return Response.text s!"id={n.toInt}" 201
              | .error _ => return Response.text "err" 500
          ] }
        let parentCmdSub : SubRouter NotesDb String ParentCmd Unit := {
          name := "parentCmd"
          endpoints := [
            Endpoint.write "clear" (.post (.seg "clear")) .anon (policy := RoutePolicy.api) fun _ => do
              match ← HandlerM.cmd .clear with
              | .ok () => return Response.text "cleared"
              | .error _ => return Response.text "err" 500
          ] }
        let runParentCmd : ∀ {β : Type}, ParentCmd β → TxnM NotesDb String β
          | _, .bump => do
            let n ← addTxn "child" "bumped"
            return n.id
          | _, .clear => pure ()
        let liftChildCmd : ∀ {β : Type}, ChildCmd β → ParentCmd β
          | _, .bump => .bump
        let cmdRouter := Router.of [parentCmdSub.mount, (childCmdSub.mapCmd liftChildCmd).mount]
        let lbCmd0 := Loopback.ofSchema cmdRouter runParentCmd NotesDb.empty
        let (lbCmd1, c1) := lbCmd0.send { method := .post, path := ["child", "bump"] }
        let (lbCmd2, c2) := lbCmd1.send { method := .post, path := ["clear"] }
        unitOk && c1.status == 201 && bodyText c1 == "id=1"
          && c2.status == 200 && bodyText c2 == "cleared"
          && lbCmd2.db.notes.rows.length == 1),
      ("proof kit: DB-backed AuthScheme.checkDb enforces 403 on .forbidden, 401 on .revoked (none/abort), and 503/504 on store faults",
        checkDbProofKitOk),
      ("proof kit: Loopback.runProgram_read_congr yields identical Response across different commits and invisible rows",
        readCongrProofKitOk),
      ("proof kit: Check.Service.ofApp model-checks App.Writes + Router with default Model.Rpc.Server.any and faults",
        ofAppProofKitOk),
      ("router: HEAD falls back onto Endpoint.read GET routes (200) and refuses Endpoint.writeGet with 405 without mutating DB",
        let headSub : SubRouter NotesDb String ParentCmd Unit := {
          name := "head"
          endpoints := [
            Endpoint.read "read-get" (.get (.seg "read-get")) .anon (policy := RoutePolicy.api) fun _ =>
              return Response.text "ok",
            Endpoint.writeGet "write-get" (.get (.seg "write-get")) .anon (policy := RoutePolicy.api)
              fun _ => do
                match ← HandlerM.cmd .bump with
                | .ok n => return Response.text s!"wrote={n.toInt}"
                | .error _ => return Response.text "err" 500
          ] }
        let runParentCmd : ∀ {β : Type}, ParentCmd β → TxnM NotesDb String β
          | _, .bump => do
            let n ← addTxn "cb" "once"
            return n.id
          | _, .clear => pure ()
        let lb0 := Loopback.ofSchema (Router.of [headSub.mount]) runParentCmd NotesDb.empty
        let (lb1, rHeadRead) := lb0.send { method := .head, path := ["read-get"] }
        let (lb2, rHeadWrite) := lb1.send { method := .head, path := ["write-get"] }
        let (lb3, rGetWrite) := lb2.send { method := .get, path := ["write-get"] }
        rHeadRead.status == 200
          && rHeadWrite.status == 405 && rHeadWrite.header? "allow" == some "GET"
          && lb2.db.notes.rows.isEmpty && lb2.commits == 0
          && rGetWrite.status == 200 && lb3.db.notes.rows.length == 1) ]

def performRouterCall (edgeHits : IO.Ref Nat) (signIn? : Option OAuth.SignIn)
    (req : RouterCall) (deadline_ms : Nat) : IO (Rpc.Reply RouterReply) := do
  match req with
  | .edgeCompute =>
    edgeHits.modify (· + 1)
    return .answer (.edgeCompute "computed-off-loop")
  | .oauth c =>
    match signIn? with
    | some signIn =>
      match ← signIn.performCall c deadline_ms with
      | .answer r => return .answer (.oauth r)
      | .unknown => return .unknown
    | none => return .answer (.oauth (.error .unknownProvider))

def liveTests : IO (List (String × Bool)) := Lanes.block do
  let mem ← Db.Memory.Database.new (begin := some ⟨0, by decide⟩)
  discard <| mem.declareSchema NotesDb.schema
  let store := mem.store NotesDb String [notes.table.name]
  let ann := mem.announcements
  let edgeHits ← IO.mkRef 0
  let offloadSub : SubRouter NotesDb String (TxnM NotesDb String) Unit Unit RouterCall RouterReply := {
    name := "offload"
    endpoints := [
      Endpoint.read "rnd-compute" (.get (.seg "rnd-compute")) .anon (policy := RoutePolicy.api)
        fun _ => do
          let b ← HandlerM.randomBytes 12
          let sq ← HandlerM.compute fun () => 21 * 2

          return Response.text s!"{b.val.size}:{sq}"
    ] }
  let liveRouter : Router NotesDb String (TxnM NotesDb String) RouterCall RouterReply :=
    Router.of [(appSub authScheme).mount, offloadSub.mount]
  let server ← Http.serve
    (Site.serve liveRouter store id
      (opts := { live := { keys := [testKeys.current] }
                 announcements := some ann
                 call := performRouterCall edgeHits none }))
    { port := 0, cores := 1 }
  let port := server.port
  let homeResp ← Client.fetch port { method := .get, path := [], query := [("page", "2")] }
  let homeBody := bodyText homeResp
  let homeToken := (homeResp.header? Live.tokenHeader).getD ""
  let homeLive := !homeToken.isEmpty
    && (homeResp.header? "lanes-version").isSome
    && homeBody.contains "data-lanes-live=\"/?page=2\""
    && homeBody.contains "data-lanes-token=\""
    && homeBody.contains "data-lanes-version=\""
    && homeBody.contains "<script src=\"/_lanes/live.js\" defer=\"defer\"></script>"
  -- The region refreshes the page it is on, its query string kept: fetched again there under its
  -- token, it need not be watched again; the page without its query string is another route.
  let againResp ← Client.fetch port {
    method := .get, path := [], query := [("page", "2")]
    headers := [(Live.watchingHeader, homeToken)] }
  let otherResp ← Client.fetch port {
    method := .get, path := []
    headers := [(Live.watchingHeader, homeToken)] }
  let noRewatch := againResp.status == 200 && againResp.header? "lanes-rewatch" == some "0"
    && otherResp.status == 200 && otherResp.header? "lanes-rewatch" == some "1"
  let scriptResp ← Client.fetch port { method := .get, path := Live.scriptPath }
  let scriptBody := bodyText scriptResp
  let scriptOk := scriptResp.status == 200
    && scriptBody.contains "morphHtml" && scriptBody.contains "htmx.process"
    && scriptBody.contains "lanesToken"
  let edgeResp ← Client.fetch port { method := .post, path := ["edge-add"] }
  let edgeBody := bodyText edgeResp
  let hitsAfterEdge ← edgeHits.get
  let rndComputeResp ← Client.fetch port { method := .get, path := ["rnd-compute"] }
  let secretResp ← Client.fetch port { method := .get, path := ["edge-secret"] }
  let cssResp ← Client.fetch port { method := .get, path := ["static", "app.css"] }
  let css304 ← Client.fetch port {
    method := .get, path := ["static", "app.css"]
    headers := [("if-none-match", cssAsset.etag)] }
  server.stop
  -- Regression test for #698: Site.Started.prepare runs exactly once per request on core loops.
  let prepServer ← Http.serve
    (.respond (fun r => Response.text s!"prep={(r.headers.filter (·.1 == "x-prep")).length}")
      (prepare := fun r => { r with headers := ("x-prep", "1") :: r.headers }))
    { port := 0, cores := 1 }
  let prepResp ← Client.fetch prepServer.port { method := .get, path := [] }
  let prepBody := bodyText prepResp
  prepServer.stop
  -- Two sub-routers of one name would share a rate-limit bucket: the server does not start.
  let twiceRouter : Router NotesDb String (TxnM NotesDb String) RouterCall RouterReply :=
    Router.of [(appSub authScheme).mount, (appSub authScheme).mount]
  let twiceStart ← try
      let started ← Http.serve
        (Site.serve twiceRouter store id (opts := { call := performRouterCall edgeHits none }))
        { port := 0, cores := 1 }
      started.stop
      pure "started"
    catch e => pure (toString e)
  let oauthTests ← if ← Testing.OAuth.hasOpenssl then do
      let provider ← Testing.OAuth.Fake.start
      try
        let signIn ← OAuth.SignIn.start {
          providers := [(provider.oidc "id", provider.client testOrigin "id")]
          key := Hmac.Key.of "shared-oauth-cluster-key, thirty-two bytes or more of it".toUTF8
          secure := false, http := { timeout_ms := 5000 } }
        let oauthSub := (OAuth.subRouter signIn.config
          (claimState := Auth.Rows.OAuthStates.claim NotesDb.oauthStatesRef)
          (onSignedIn := fun _ id _ => do
            match ← HandlerM.cmd (addTxn id.subject (id.email.getD "none")) with
            | .ok n => return Response.text s!"oauth:{n.author}:{n.body}" 200
            | .error e => return Response.text e 500)).mapCall (A' := RouterReply)
          RouterCall.oauth
          fun
            | .answer (.oauth r) => .answer r
            | .answer (.edgeCompute _) | .unknown => .unknown
        let oRouter : Router NotesDb String (TxnM NotesDb String) RouterCall RouterReply :=
          Router.of [(appSub authScheme).mount, oauthSub.mount]
        let oServer ← Http.serve
          (Site.serve oRouter store id
            (opts := { live := { keys := [testKeys.current] }
                       announcements := some ann
                       call := performRouterCall edgeHits (some signIn) }))
          { port := 0, cores := 1 }
        let b ← Testing.Browser.new oServer.port testOrigin
        let res ← Testing.OAuth.signIn b provider "id" { subject := "sub-42", email := some "ada@test" }
        oServer.stop
        pure [("router live: OAuth callback via OAuth.subRouter claims state in TxnM, delivers Identity, and clears sign-in cookie",
          Testing.status res == 200 && Testing.text res == "oauth:sub-42:ada@test"
            && (res.bind (·.header? "set-cookie")).any (fun c => c.contains "lanes-sign-in=" && c.contains "Max-Age=0"))]
      finally provider.stop
    else Lanes.Testing.skip "router live: OAuth callback via OAuth.subRouter" .openssl
  let corsLiveRouter : Router NotesDb String (TxnM NotesDb String) RouterCall RouterReply := {
    appRouter with
    cors := some {
      origins := .allowList ["https://app.example"] (credentials := true)
      allowMethods := [.get, .post]
      allowHeaders := ["content-type", "authorization"] }
  }
  let corsServer ← Http.serve
    (Site.serve corsLiveRouter store id
      (opts := { live := { keys := [testKeys.current] }
                 announcements := some ann
                 call := performRouterCall edgeHits none }))
    { port := 0, cores := 1 }
  let cPort := corsServer.port
  let livePreOk ← Client.fetch cPort {
    method := .options, path := ["api", "items"]
    headers := [("origin", "https://app.example"), ("access-control-request-method", "POST")] }
  let livePreBad ← Client.fetch cPort {
    method := .options, path := ["api", "items"]
    headers := [("origin", "https://evil.example"), ("access-control-request-method", "POST")] }
  let liveCors404 ← Client.fetch cPort {
    method := .get, path := ["no-such-route"]
    headers := [("origin", "https://app.example")] }
  let liveCorsStatic ← Client.fetch cPort {
    method := .get, path := ["static", "app.css"]
    headers := [("origin", "https://app.example")] }
  let liveCorsEdge ← Client.fetch cPort {
    method := .post, path := ["edge-add"]
    headers := [("origin", "https://app.example")] }
  let liveCorsEdgeDeny ← Client.fetch cPort {
    method := .get, path := ["edge-secret"]
    headers := [("origin", "https://app.example")] }
  corsServer.stop
  return [
    ("router live: a server does not start on two sub-routers of one name, and names it",
      twiceStart.contains "two sub-routers of one name in router: main" && !twiceStart.contains "main, main"),
    ("router live: a page with a live region has its token and version in headers and on the region, and the script after it",
      homeResp.status == 200 && homeLive),
    ("router live: a live region refreshes its own page, query string kept: fetched again there it is not watched again, and elsewhere it is",
      noRewatch),
    ("router live: /_lanes/live.js serves morphing, htmx.process, and SSR hydration",
      scriptOk),
    ("router live: HandlerM.call, randomBytes, and compute run cleanly on live server",
      edgeResp.status == 201 && edgeBody == "edge:edge:computed-off-loop"
        && hitsAfterEdge == 1
        && rndComputeResp.status == 200 && bodyText rndComputeResp == "12:42"),
    ("router live: Router enforces auth policy via onUnauthenticated redirect",
      secretResp.status == 303 && secretResp.header? "location" == some "/"),
    ("router live: static asset serves 200 and 304 over live HTTP",
      cssResp.status == 200 && css304.status == 304),
    ("router live: CORS preflight (204/403) and CORS headers on 404, static, and call route work on live server",
      livePreOk.status == 204
        && livePreOk.header? "access-control-allow-origin" == some "https://app.example"
        && livePreBad.status == 403 && (livePreBad.header? "access-control-allow-origin").isNone
        && liveCors404.status == 404
        && liveCors404.header? "access-control-allow-origin" == some "https://app.example"
        && liveCorsStatic.status == 200
        && liveCorsStatic.header? "access-control-allow-origin" == some "https://app.example"
        && liveCorsEdge.status == 201
        && liveCorsEdge.header? "access-control-allow-origin" == some "https://app.example"
        && liveCorsEdgeDeny.status == 303
        && liveCorsEdgeDeny.header? "access-control-allow-origin" == some "https://app.example"),
    ("cores: Bridge.prepare runs exactly once per request (#698)",
      prepBody == "prep=1"),
    ("router: RateLimit.shardConfig preserves exact bucket (burst/count/period_ms) while sharding keys_max across 64 shards",
      let big : RateLimit.Table.Config := { bucket := { burst := 16, count := 4, period_ms := 1000 }, keys_max := 640, sweep_ms := 5000 }
      let small : RateLimit.Table.Config := { bucket := { burst := 2, count := 1, period_ms := 200 }, keys_max := 3, sweep_ms := 5000 }
      let zero : RateLimit.Table.Config := { bucket := { burst := 2, count := 1, period_ms := 200 }, keys_max := 0, sweep_ms := 5000 }
      let sBig := RateLimit.shardConfig big
      let sSmall := RateLimit.shardConfig small
      let sZero := RateLimit.shardConfig zero
      RateLimit.shardCount == 64
        && sBig.bucket == big.bucket && sBig.keys_max == 10
        && sSmall.bucket == small.bucket && sSmall.keys_max == 1
        && sZero.bucket == zero.bucket && sZero.keys_max == 0
        && RateLimit.shardOf "127.0.0.1" == RateLimit.shardOf "127.0.0.1"),
    ("router: the endpoint answers a store fault of HandlerM.query/cmd 503/504 (JSON when Accept: application/json), and a handler has r.env and r.now_s",
      let sub : SubRouter SimStore String (fun α => Unit → Db.Outcome String α) Unit String := {
        name := "sub"
        env := "cfg-42"
        endpoints := [
          Endpoint.read "q" (.get (.seg "q")) .anon (policy := some { csrf := false, securityHeaders := false })
            fun r => do
              match ← HandlerM.query (pure r.env) with
              | .ok v => return Response.text s!"{v}@{r.now_s.toInt}"
              | .error e => return Response.text e 422,
          Endpoint.read "fail" (.get (.seg "fail")) .anon (policy := some { csrf := false, securityHeaders := false })
            fun _ => do
              let _ ← HandlerM.query (pure (0 : Nat))
              return Response.text "unreachable",
          Endpoint.write "unk" (.post (.seg "unk")) .anon (policy := some { csrf := false, securityHeaders := false })
            fun _ => do
              let _ ← HandlerM.cmd (fun () => (.unknown "lost" : Db.Outcome String Nat))
              return Response.text "unreachable"
        ]
      }
      let r := Router.of [sub.mount]
      let lb : Loopback SimStore String (fun α => Unit → Db.Outcome String α) := {
        router := r, now_ms := 9_500, db := .ok
        runQuery := fun m mode q =>
          match mode with
          | .fail => .failed (.refused "down")
          | .unknown => .unknown "lost"
          | .ok =>
            match q.runQuery m mode with
            | .ok a => .ok a
            | .error e => .aborted e
        runCmd := fun _ _ mode c => match c () with
          | .ok a => .ok (a, mode, 0)
          | .aborted e => .aborted e
          | .failed why => .failed why
          | .unknown why => .unknown why }
      let (_, rOk) := lb.send { method := .get, path := ["q"] }
      let (_, rFail) := { lb with db := .fail }.send { method := .get, path := ["fail"] }
      let (_, rFailJson) := { lb with db := .fail }.send {
        method := .get, path := ["fail"], headers := [("accept", "application/json")] }
      let (_, rUnk) := lb.send { method := .post, path := ["unk"] }
      let (_, rUnkJson) := lb.send {
        method := .post, path := ["unk"], headers := [("accept", "application/json")] }
      r.duplicateNames == []
        && rOk.status == 200 && bodyText rOk == "cfg-42@9"
        && rFail.status == 503 && rFail.header? "content-type" == some "text/plain; charset=utf-8"
        && rFailJson.status == 503 && rFailJson.header? "content-type" == some "application/json"
        && (bodyText rFailJson).contains "\"status\":503"
        && rUnk.status == 504 && rUnk.header? "content-type" == some "text/plain; charset=utf-8"
        && rUnkJson.status == 504 && rUnkJson.header? "content-type" == some "application/json"
        && (bodyText rUnkJson).contains "\"status\":504"),
    ("router: Router.duplicateNames detects duplicate endpoint names",
      let ep1 : Endpoint Unit String (TxnM Unit String) Unit :=
        Endpoint.read "dup" (.get (.seg "a")) .anon fun _ => return Response.text "a"
      let ep2 : Endpoint Unit String (TxnM Unit String) Unit :=
        Endpoint.read "dup" (.get (.seg "b")) .anon fun _ => return Response.text "b"
      let r : Router Unit String (TxnM Unit String) :=
        Router.of [({ name := "main", endpoints := [ep1, ep2] } : SubRouter Unit String (TxnM Unit String) Unit).mount]
      r.duplicateNames == ["dup"]),
    ("router: Router.routesDisjoint accepts disjoint literal/numeric/static/prefixed routes and rejects shadowing or duplicate names",
      let epHome : Endpoint Unit String Db.NoCmd Unit :=
        Endpoint.read "home" (.get .root) .anon fun _ => return Response.text "home"
      let epExport : Endpoint Unit String Db.NoCmd Unit :=
        Endpoint.read "orders-export" (.get ("orders" /> .seg "export")) .anon
          fun _ => return Response.text "csv"
      let epOrder : Endpoint Unit String Db.NoCmd Unit :=
        Endpoint.read "order-by-id" (.get ("orders" /> .int64)) .anon
          fun r => return Response.text s!"{r.captures.toInt}"
      let epPostOrder : Endpoint Unit String Db.NoCmd Unit :=
        Endpoint.write "create-order" (.post (.seg "orders")) .anon (policy := RoutePolicy.api)
          fun _ => return Response.text "created" 201
      let epCss : Endpoint Unit String Db.NoCmd Unit :=
        Endpoint.static "css" [cssAsset]
      let apiSub : SubRouter Unit String Db.NoCmd Unit := {
        name := "api"
        prefixSegs := ["api"]
        endpoints := [
          Endpoint.read "api-orders" (.get (.seg "orders")) .anon (policy := RoutePolicy.api)
            fun _ => return Response.text "[]" ] }
      let rootOf (endpoints : List (Endpoint Unit String Db.NoCmd Unit)) : SubRouter Unit String Db.NoCmd Unit :=
        { name := "root", endpoints }
      let goodRouter : Router Unit String Db.NoCmd :=
        Router.of [(rootOf [epHome, epExport, epOrder, epPostOrder, epCss]).mount, apiSub.mount]
      let epShadowSlug : Endpoint Unit String Db.NoCmd Unit :=
        Endpoint.read "user-slug" (.get ("u" /> .slug)) .anon
          fun r => return Response.text r.captures.text
      let epShadowLit : Endpoint Unit String Db.NoCmd Unit :=
        Endpoint.read "user-settings" (.get ("u" /> .seg "settings")) .anon
          fun _ => return Response.text "settings"

      let shadowedRouter := Router.of [(rootOf [epShadowSlug, epShadowLit]).mount]
      let dupNameRouter : Router Unit String Db.NoCmd := Router.of [(rootOf [
        Endpoint.read "same" (.get (.seg "a")) .anon fun _ => return Response.text "a",
        Endpoint.read "same" (.get (.seg "b")) .anon fun _ => return Response.text "b" ]).mount]
      goodRouter.routesDisjoint
        && !shadowedRouter.routesDisjoint
        && !dupNameRouter.routesDisjoint) ] ++ oauthTests

/-! ## `Loopback.read_confidential` on stores that fail, and `Router.requiresExactly` -/

def faultRoute : Route Unit Unit := .get (.seg "q")

def faultHandle (_ : In Unit Unit Unit Unit (.anon (U := Unit))) :
    ReadHandlerM NotesDb String Response := do
  match ← HandlerM.query listQuery with
  | .ok notes => return Response.text (toString notes.length)
  | .error e => return Response.text e 409

def faultSub : SubRouter NotesDb String (TxnM NotesDb String) Unit Unit :=
  { name := "fault"
    endpoints := [
      Endpoint.read "q" faultRoute .anon faultHandle,
      Endpoint.write "w" (.post (.seg "w")) .required fun _ => return Response.text "" ] }

def faultRouter : Router NotesDb String (TxnM NotesDb String) := Router.of [faultSub.mount]

/-- A store that fails every query and every command. -/
def failingLb (db : NotesDb) : Loopback NotesDb String (TxnM NotesDb String) :=
  { router := faultRouter, db
    runQuery := fun _ _ _ => .failed .unavailable
    runCmd := fun _ _ _ _ => .failed .unavailable }

/-- `Loopback.read_confidential` asks nothing of how a store answers: two stores that fail every
query, whatever their databases, answer `GET /q` alike. -/
example (db₁ db₂ : NotesDb) (req : Request) (hm : req.method = .get) (hp : req.path = ["q"]) :
    ((failingLb db₁).send req).2 = ((failingLb db₂).send req).2 :=
  have hmem : faultSub.mountEndpoint (.read "q" faultRoute .anon faultHandle) ∈
      faultRouter.endpoints :=
    SubRouter.mountEndpoint_mem_of _ (by simp) (by simp [faultSub])
  Loopback.read_confidential (router := faultRouter) (lb₁ := failingLb db₁) (lb₂ := failingLb db₂)
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ hmem () req hm (hp.trans rfl)
    fun _ _ _ _ _ =>
      ⟨Loopback.NoWatch.handlerBind (Loopback.NoWatch.handlerQuery _) fun r => by
          cases r <;> trivial,
        Loopback.ReadQueriesAgree.handlerBind (Loopback.ReadQueriesAgree.handlerQuery _ rfl)
          fun r _ => by cases r <;> trivial⟩

/-- The protected routes of `faultRouter`, by name. -/
example : faultRouter.requiresExactly ["w"] = true := rfl
/-- A name no endpoint has is refused. -/
example : faultRouter.requiresExactly ["w", "gone"] = false := rfl
/-- A route listed that does not require a login is refused. -/
example : faultRouter.requiresExactly ["w", "q"] = false := rfl
/-- A route that requires a login and is not listed is refused. -/
example : faultRouter.requiresExactly [] = false := rfl

end LanesTests.Router
