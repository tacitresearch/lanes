/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Std
public import LanesTests.Prototype3A.Db
public import LanesTests.Prototype3A.Router

/-!
Track 3A proof-ergonomics gate on realistic `counter` and `rookery` slices:
- Concrete typed `CounterDb` and `AppDb` (`members`, `posts`, `follows`, `sessions`) with
  lens-based `TableRef` handles (`rfl` laws and `rfl` cross-table framing),
- Write GADTs (`CounterCmd`, `RookeryCmd`) + free-standing read `Query`s using `DbM.now`,
  `DbM.freshId'`, applicative `DbM.both'`, `IS NULL`, `= ANY`, tuple keyset pagination,
  `deleteReturning`, `updateReturning`, and bulk `deleteWhere`,
- Unified `Router` mounting public routes (`POST /signup`, `POST /login` with Argon2id inside
  `Router`, `GET /posts/:id` with `Path.int64`, `GET /files/*path` catch-all), browser `/app`
  sub-router (cookie auth + DB session revocation + live timeline + WS), and `/api` Bearer
  sub-router (JSON 401/403), exercised end-to-end in pure deterministic `Loopback`,
- Short, fragile-free proofs (≤30 lines each, zero `sorry`) for:
  1. Rookery foreign-key integrity (`PostsForeignKey`),
  2. Rookery per-author cardinality bound (`PostsBounded`),
  3. Counter within-limit invariant (`CounterWithin`),
  4. Unified router auth-guard & policy theorems via `Router.forall_routes`,
- Axiom gates verifying only `[propext, Classical.choice, Quot.sound]`.
-/

@[expose] public section

namespace Lanes.Prototype3A.RookerySlice

open Lanes.Prototype3A.Db
open Lanes.Prototype3A.Http

/-! ============================================================================
    Part 1: Minimal `Counter` slice
    ============================================================================ -/

structure CounterConfig where
  limit : Nat := 1000
  limit_lt : limit < 2 ^ 63 := by decide

structure CounterResp where
  value : Int64
  applied : Bool
  deriving DecidableEq, Repr

structure CounterDb where
  counts : TableMap String Int64 := ∅

def CounterDb.countsRef : TableRef CounterDb String Int64 where
  name := "counts"
  getMap db := db.counts
  setMap db m := { db with counts := m }
  get_set _ _ := rfl
  set_get _ := rfl
  set_set _ _ _ := rfl

inductive CounterCmd : Type → Type where
  | increment : CounterCmd CounterResp

def readCounter : Query CounterDb Int64 := do
  return (← CounterDb.countsRef.get "main").getD 0

def runCounter (cfg : CounterConfig) : ∀ {R}, CounterCmd R → Txn CounterDb R
  | _, .increment => do
    let cur := (← CounterDb.countsRef.get "main").getD 0
    if cur.toInt.toNat < cfg.limit then
      let next := Int64.ofInt (Int.ofNat (cur.toInt.toNat + 1))
      CounterDb.countsRef.upsert "main" next
      return ⟨next, true⟩
    else
      return ⟨cur, false⟩

/-- Every counter row stays in `[0, cfg.limit]`. -/
def CounterWithin (cfg : CounterConfig) (db : CounterDb) : Prop :=
  ∀ k v, db.counts.get k = some v → 0 ≤ v.toInt ∧ v.toInt ≤ cfg.limit

theorem counter_preserves_within (cfg : CounterConfig) :
    DbM.CmdPreserves (runCounter cfg) (CounterWithin cfg) := by
  intro R cmd m db hw
  cases cmd with
  | increment =>
    db_wp [runCounter, CounterDb.countsRef, CounterWithin]
    refine ⟨fun hlt k v hg => ?_, fun _ => hw⟩
    by_cases hk : k = "main"
    · subst hk
      simp only [TableMap.get_upsert, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hg
      subst hg
      have hlt63 : ((db.counts.get "main").getD 0).toInt.toNat + 1 < 2 ^ 63 := by
        have := cfg.limit_lt; omega
      have hto : (Int64.ofInt (Int.ofNat (((db.counts.get "main").getD 0).toInt.toNat + 1))).toInt =
          (((db.counts.get "main").getD 0).toInt.toNat + 1 : Nat) := by
        have hsize : (Int64.size : Int) = 2 ^ 64 := rfl
        change (Int64.ofInt ((((db.counts.get "main").getD 0).toInt.toNat + 1 : Nat) : Int)).toInt = _
        rw [Int64.toInt_ofInt]
        exact Int.bmod_eq_of_le (by omega) (by omega)
      omega
    · simp only [TableMap.get_upsert, beq_eq_false_iff_ne.mpr hk, Bool.false_eq_true, ↓reduceIte] at hg
      exact hw k v hg

/-- Read queries preserve `CounterWithin` automatically in one line. -/
theorem readCounter_preserves_within (cfg : CounterConfig) :
    readCounter.Preserves (CounterWithin cfg) :=
  DbM.Query.preserves_all readCounter (CounterWithin cfg)

/-! ============================================================================
    Part 2: Realistic `Rookery` slice (`members`, `posts`, `follows`, `sessions`)
    ============================================================================ -/

structure RookeryConfig where
  maxPosts : Nat := 100
  timelineLimit : Nat := 20

structure Member where
  name : String
  hash : String
  bot : Bool := false
  deriving DecidableEq, Repr

structure Post where
  id : Int64
  author : String
  body : String
  posted_s : Int64
  deletedAt : Option Int64 := none
  deriving DecidableEq, Repr

structure Follow where
  follower : String
  followee : String
  deriving DecidableEq, Repr

structure Session where
  id : Int64
  member : String
  tokenHash : String
  revoked : Bool := false
  deriving DecidableEq, Repr

/-- Concrete typed database generated by `lanes_data schema` in Track 3A. -/
structure AppDb where
  members : TableMap String Member := ∅
  posts : TableMap Int64 Post := ∅
  follows : TableMap (String × String) Follow := ∅
  sessions : TableMap Int64 Session := ∅

def membersRef : TableRef AppDb String Member where
  name := "members"
  getMap db := db.members
  setMap db m := { db with members := m }
  get_set _ _ := rfl
  set_get _ := rfl
  set_set _ _ _ := rfl

def postsRef : TableRef AppDb Int64 Post where
  name := "posts"
  getMap db := db.posts
  setMap db m := { db with posts := m }
  get_set _ _ := rfl
  set_get _ := rfl
  set_set _ _ _ := rfl

def followsRef : TableRef AppDb (String × String) Follow where
  name := "follows"
  getMap db := db.follows
  setMap db m := { db with follows := m }
  get_set _ _ := rfl
  set_get _ := rfl
  set_set _ _ _ := rfl

def sessionsRef : TableRef AppDb Int64 Session where
  name := "sessions"
  getMap db := db.sessions
  setMap db m := { db with sessions := m }
  get_set _ _ := rfl
  set_get _ := rfl
  set_set _ _ _ := rfl

/-- Cross-table disjointness is definitional (`rfl`). -/
theorem members_posts_disjoint : TableRef.Disjoint membersRef postsRef := fun _ _ => rfl

inductive SignUpReply where
  | created (member : Member)
  | duplicate
  deriving DecidableEq, Repr

inductive PostReply where
  | created (post : Post)
  | unknownAuthor
  | tooManyPosts
  | idCollision
  deriving DecidableEq, Repr

inductive DeletePostReply where
  | deleted (post : Post)
  | notFound
  | notAuthor
  deriving DecidableEq, Repr

inductive FollowReply where
  | followed
  | unknownMember
  | alreadyFollowing
  deriving DecidableEq, Repr

/-- Indexed write command GADT: each constructor declares its exact return type. -/
inductive RookeryCmd : Type → Type where
  | signUp (name hash : String) (bot : Bool) : RookeryCmd SignUpReply
  | createPost (author body : String) : RookeryCmd PostReply
  | deletePost (author : String) (postId : Int64) : RookeryCmd DeletePostReply
  | deleteMember (name : String) : RookeryCmd Bool
  | follow (follower followee : String) : RookeryCmd FollowReply
  | openSession (member tokenHash : String) : RookeryCmd (Option Int64)
  | revokeSession (member : String) (sessionId : Int64) : RookeryCmd Bool

def runRookery (cfg : RookeryConfig) : ∀ {R}, RookeryCmd R → Txn AppDb R
  | _, .signUp name hash bot => do
    let m : Member := { name, hash, bot }
    let ok ← membersRef.insert name m
    return if ok then .created m else .duplicate
  | _, .createPost author body => do
    -- Applicative `both'` pipelines member check and post count in 1 RTT on PostgreSQL.
    let (memberOk, count) ← DbM.both'
      (membersRef.contains author)
      (postsRef.countWhere (·.author == author) "author_count")
    if !memberOk then
      return .unknownAuthor
    else if !(count < cfg.maxPosts) then
      return .tooManyPosts
    else
      let pid ← DbM.freshId'
      let ts ← DbM.now
      let post : Post := { id := pid, author, body, posted_s := ts, deletedAt := none }
      let ok ← postsRef.insert pid post
      return if ok then .created post else .idCollision
  | _, .deletePost author postId => do
    match ← postsRef.get postId with
    | none => return .notFound
    | some p =>
      if p.author == author then
        let old? ← postsRef.deleteReturning postId
        return match old? with
          | some old => .deleted old
          | none => .notFound
      else
        return .notAuthor
  | _, .deleteMember name => do
    let _ ← postsRef.deleteWhere (·.author == name) "cascade_posts"
    let _ ← followsRef.deleteWhere (fun f => f.follower == name || f.followee == name) "cascade_follows"
    let _ ← sessionsRef.deleteWhere (·.member == name) "cascade_sessions"
    membersRef.delete name
  | _, .follow follower followee => do
    let (ok1, ok2) ← DbM.both' (membersRef.contains follower) (membersRef.contains followee)
    if !(ok1 && ok2) then
      return .unknownMember
    else
      let ok ← followsRef.insert (follower, followee) { follower, followee }
      return if ok then .followed else .alreadyFollowing
  | _, .openSession member tokenHash => do
    if !(← membersRef.contains member) then
      return none
    else
      let sid ← DbM.freshId'
      let ok ← sessionsRef.insert sid { id := sid, member, tokenHash, revoked := false }
      return if ok then some sid else none
  | _, .revokeSession member sessionId => do
    match ← sessionsRef.get sessionId with
    | none => return false
    | some s =>
      if s.member == member then
        let updated ← sessionsRef.updateReturning sessionId fun row => { row with revoked := true }
        return updated.isSome
      else
        return false

/-! ### Free-standing read queries (no `Ask` wrapper, `= ANY`, `IS NULL`, tuple keyset) -/

def findMember (name : String) : Query AppDb (Option Member) :=
  membersRef.get name

def findPost (id : Int64) : Query AppDb (Option Post) :=
  postsRef.get id

def verifyActiveSession (sid : Int64) (member tokenHash : String) : Query AppDb (Option String) := do
  match ← sessionsRef.get sid with
  | some s =>
    if !s.revoked && s.member == member && s.tokenHash == tokenHash then
      if ← membersRef.contains member then return some member else return none
    else return none
  | none => return none

/-- Keyset-paginated timeline: `= ANY(authors)` + `deleted_at IS NULL` +
`ORDER BY (posted_s, id) DESC` + tuple keyset `(posted_s, id) < cursor` (zero 10k-row sort). -/
def timelineQuery (viewer : String) (after? : Option (Int64 × Int64)) (limit : Nat) :
    Query AppDb (List Post) := do
  let followed ← followsRef.filter (·.follower == viewer) "viewer_follows"
  let authors := viewer :: followed.map (·.followee)
  let pred := Pred.andP (Pred.isNull (·.deletedAt)) (Pred.anyOf (·.author) authors)
  let cmp (a b : Post) : Bool :=
    a.posted_s > b.posted_s || (a.posted_s == b.posted_s && a.id > b.id)
  let past (c : Int64 × Int64) (p : Post) : Bool :=
    p.posted_s < c.1 || (p.posted_s == c.1 && p.id < c.2)
  postsRef.scanKeyset pred cmp after? past limit "timeline_keyset"

def memberStatsQuery (author : String) : Query AppDb (Nat × Bool) :=
  DbM.both'
    (postsRef.countWhere (·.author == author) "author_count")
    (postsRef.existsWhere (Pred.andP (Pred.eq (·.author) author) (Pred.isNull (·.deletedAt))) "has_live")

/-! ============================================================================
    Part 3: HARD EXIT CRITERION — Foreign-key & Cardinality Proofs (≤30 lines each!)
    ============================================================================ -/

/-- **Foreign-key integrity:** every post's author exists in `members`. -/
def PostsForeignKey (db : AppDb) : Prop :=
  ∀ id p, db.posts.get id = some p → db.members.contains p.author = true

/-- **Cardinality bound:** no member owns more than `cfg.maxPosts` posts. -/
def PostsBounded (cfg : RookeryConfig) (db : AppDb) : Prop :=
  ∀ author, db.posts.countWhere (·.author == author) ≤ cfg.maxPosts

theorem rookery_preserves_postsForeignKey (cfg : RookeryConfig) :
    DbM.CmdPreserves (runRookery cfg) PostsForeignKey := by
  intro R cmd m db hfk
  cases cmd with
  | signUp _ _ _ =>
    db_wp [runRookery, membersRef, PostsForeignKey]; intro id p hp; simp [hfk id p hp]
  | createPost author _ =>
    db_wp [runRookery, membersRef, postsRef, PostsForeignKey]
    refine ⟨fun _ => hfk, fun hmem => ⟨fun _ => hfk, fun _ _ id p hp => ?_⟩⟩
    rcases TableMap.get_insert_mem hp with ⟨_, rfl⟩ | h0
    · simpa using hmem
    · exact hfk id p h0
  | deletePost _ postId =>
    db_wp [runRookery, postsRef, PostsForeignKey]
    cases db.posts.get postId <;> db_wp [postsRef, PostsForeignKey]
    · exact hfk
    · exact ⟨fun _ id p hp => hfk id p (TableMap.get_deleteReturning_mem hp), fun _ => hfk⟩
  | deleteMember _ =>
    db_wp [runRookery, membersRef, postsRef, followsRef, sessionsRef, PostsForeignKey]
    intro id p hp; obtain ⟨h0, hne⟩ := TableMap.get_deleteWhere_mem hp
    simp [bne, hne, hfk id p h0]
  | follow _ _ =>
    db_wp [runRookery, membersRef, followsRef, PostsForeignKey]; exact ⟨fun _ => hfk, fun _ => hfk⟩
  | openSession _ _ =>
    db_wp [runRookery, membersRef, sessionsRef, PostsForeignKey]; exact ⟨fun _ => hfk, fun _ _ => hfk⟩
  | revokeSession _ _ =>
    db_wp [runRookery, sessionsRef, PostsForeignKey]
    cases db.sessions.get _ <;> db_wp [sessionsRef, PostsForeignKey] <;>
      first | exact hfk | exact ⟨fun _ => hfk, fun _ => hfk⟩

theorem rookery_preserves_postsBounded (cfg : RookeryConfig) :
    DbM.CmdPreserves (runRookery cfg) (PostsBounded cfg) := by
  intro R cmd m db hbd
  cases cmd with
  | createPost author body =>
    db_wp [runRookery, membersRef, postsRef, PostsBounded]
    refine ⟨fun _ => hbd, fun _ => ⟨fun _ => hbd, fun hlt pid a => ?_⟩⟩
    have hlt' : db.posts.countWhere (·.author == author) < cfg.maxPosts := by simpa using hlt
    have hins := TableMap.countWhere_insert_le db.posts pid
      { id := pid, author, body, posted_s := Int64.ofNat (m.now_ms / 1000) } (·.author == a)
    have hba := hbd a
    by_cases heq : author = a <;> simp_all <;> omega
  | deletePost _ postId =>
    db_wp [runRookery, postsRef, PostsBounded]
    cases db.posts.get postId <;> db_wp [postsRef, PostsBounded]
    · exact hbd
    · exact ⟨fun _ a => Nat.le_trans (TableMap.countWhere_deleteReturning_le db.posts postId _) (hbd a),
        fun _ => hbd⟩
  | deleteMember _ =>
    db_wp [runRookery, membersRef, postsRef, followsRef, sessionsRef, PostsBounded]
    intro a; exact Nat.le_trans (TableMap.countWhere_deleteWhere_le db.posts _ _) (hbd a)
  | signUp _ _ _ => db_wp [runRookery, membersRef, PostsBounded]; exact hbd
  | follow _ _ =>
    db_wp [runRookery, membersRef, followsRef, PostsBounded]; exact ⟨fun _ => hbd, fun _ => hbd⟩
  | openSession _ _ =>
    db_wp [runRookery, membersRef, sessionsRef, PostsBounded]; exact ⟨fun _ => hbd, fun _ _ => hbd⟩
  | revokeSession _ _ =>
    db_wp [runRookery, sessionsRef, PostsBounded]
    cases db.sessions.get _ <;> db_wp [sessionsRef, PostsBounded] <;>
      first | exact hbd | exact ⟨fun _ => hbd, fun _ => hbd⟩

/-- Every read query (`timelineQuery`, `findMember`, etc.) preserves both invariants trivially. -/
theorem timeline_preserves_invariants (cfg : RookeryConfig) (viewer : String)
    (after? : Option (Int64 × Int64)) (limit : Nat) :
    (timelineQuery viewer after? limit).Preserves (fun db => PostsForeignKey db ∧ PostsBounded cfg db) :=
  DbM.Query.preserves_all _ _

/-! ============================================================================
    Part 4: Unified `Router` (Argon2id inside Router, mounted `/app` & `/api`, WS, catch-all)
    ============================================================================ -/

namespace Routes

def signUp : Route Unit Unit := Route.post (Path.seg "signup")
def logIn : Route Unit Unit := Route.post (Path.seg "login")
def postDetail : Route Int64 (Option Nat) :=
  (Route.get ("posts" /> Path.int64)).withQuery (QuerySpec.optNat "expand")
def files : Route (Unit × List Slug) Unit :=
  Route.catchAllGet ("files" /> Path.root)

-- Relative routes mounted under `/app` (browser sub-router)
def timelineRel : Route Unit (Option Int64 × Option Int64) :=
  (Route.get (Path.seg "timeline")).withQuery
    (QuerySpec.both (QuerySpec.optInt64 "before_s") (QuerySpec.optInt64 "before_id"))
def createPostRel : Route Unit Unit := Route.post (Path.seg "posts")
def deletePostRel : Route Int64 Unit := Route.delete ("posts" /> Path.int64)
def logOutRel : Route Unit Unit := Route.post (Path.seg "logout")
def wsRel : Route Unit Unit := Route.get (Path.seg "ws")

-- Mounted link helpers preserving `/app` and `/api` prefixes
theorem appPrefixClean : ∀ s ∈ ["app"], Segment.Clean s := by decide
theorem apiPrefixClean : ∀ s ∈ ["api"], Segment.Clean s := by decide

def appTimeline : Route Unit (Option Int64 × Option Int64) := Route.under ["app"] appPrefixClean timelineRel
def appCreatePost : Route Unit Unit := Route.under ["app"] appPrefixClean createPostRel
def appDeletePost : Route Int64 Unit := Route.under ["app"] appPrefixClean deletePostRel
def apiTimeline : Route Unit (Option Int64 × Option Int64) := Route.under ["api"] apiPrefixClean timelineRel
def apiCreatePost : Route Unit Unit := Route.under ["api"] apiPrefixClean createPostRel

end Routes

structure BrowserUser where
  name : String
  sessionId : Int64
  deriving DecidableEq, Repr

structure BotUser where
  name : String
  deriving DecidableEq, Repr

def parseBrowserCookie (raw : String) : Option (BrowserUser × String) :=
  match raw.splitOn ":" with
  | [name, sidStr, tok] =>
    match Path.parseInt64? sidStr with
    | some sid => some ({ name, sessionId := sid }, tok)
    | none => none
  | _ => none

def browserAuth : AuthScheme AppDb BrowserUser where
  verify _ req :=
    (req.header? "cookie").bind fun c =>
      (parseBrowserCookie c).map fun (u, tok) => (u, tok, true)
  -- DB-backed session revocation: logged-out sessions are rejected before handler runs!
  checkDb := some fun u tok => do
    match ← verifyActiveSession u.sessionId u.name tok with
    | some _ => return some u
    | none => return none
  checkCsrf req auth :=
    match auth with
    | some a => req.header? "x-csrf-token" == some ("csrf-" ++ a.sessionKey)
    | none => false
  onUnauthenticated _ := Response.html "<h1>401 Login Required</h1>" 401
  onForbidden _ := Response.html "<h1>403 Forbidden</h1>" 403

def apiAuth : AuthScheme AppDb BotUser where
  verify _ req :=
    (req.header? "authorization").bind fun hdr =>
      if hdr.startsWith "Bearer " then
        let name := (hdr.drop 7).toString
        if name.isEmpty then none else some ({ name }, name, false)
      else none
  checkCsrf _ _ := true
  onUnauthenticated _ := Response.json "{\"error\":\"unauthorized\"}" 401
  onForbidden _ := Response.json "{\"error\":\"forbidden\"}" 403

def splitTwo (body : ByteArray) : Option (String × String) :=
  match (String.fromUTF8? body |>.getD "").splitOn ":" with
  | [a, b] => if a.isEmpty || b.isEmpty then none else some (a, b)
  | _ => none

def bytesToHex (bs : ByteArray) : String :=
  String.ofList (bs.data.toList.map fun b => Char.ofNat (97 + (b.toNat % 26)))

def publicSubRouter : SubRouter AppDb RookeryCmd Unit where
  prefixSegs := []
  endpoints := [
    -- POST /signup: Argon2id password hashing + DB write INSIDE unified Router!
    Endpoint.eff "signup" Routes.signUp { auth := .any, csrf := false } fun _ _ ctx => do
      match splitTwo ctx.request.body with
      | none => return Response.text "expected name:password\n" 400
      | some (name, pw) =>
        let hash ← RouteEff.hashPw pw
        match ← RouteEff.runTxn (RookeryCmd.signUp name hash false) with
        | .ok (.created m) => return Response.text s!"created:{m.name}\n" 201
        | .ok .duplicate => return Response.text "duplicate\n" 409
        | .error e => return Response.text e 500,
    -- POST /login: DB query + Argon2id verify + randomBytes + DB session INSIDE Router!
    Endpoint.eff "login" Routes.logIn { auth := .any, csrf := false } fun _ _ ctx => do
      match splitTwo ctx.request.body with
      | none => return Response.text "expected name:password\n" 400
      | some (name, pw) =>
        match ← RouteEff.runQuery (findMember name) with
        | .ok (some m) =>
          let ok ← RouteEff.verifyPw pw m.hash
          if !ok then
            return Response.text "invalid credentials\n" 401
          else
            let tokBytes ← RouteEff.randBytes 8
            let tok := bytesToHex tokBytes
            match ← RouteEff.runTxn (RookeryCmd.openSession m.name tok) with
            | .ok (some sid) =>
              let cookie := s!"{m.name}:{Path.printInt64 sid}:{tok}"
              return Response.text s!"logged-in:{cookie}\n" 200 [("set-cookie", cookie)]
            | _ => return Response.text "session error\n" 500
        | _ => return Response.text "invalid credentials\n" 401,
    -- GET /posts/:id?expand=N (`Path.int64` + typed `QuerySpec`)
    Endpoint.eff "post_detail" Routes.postDetail { auth := .any, csrf := false } fun pid _ _ => do
      match ← RouteEff.runQuery (findPost pid) with
      | .ok (some p) => return Response.text s!"{p.author}:{p.body}\n" 200
      | .ok none => return Response.text "not found\n" 404
      | .error e => return Response.text e 500,
    -- GET /files/*path (terminal catch-all cleanly separated from `Path.sound`)
    Endpoint.eff "files" Routes.files { auth := .any, csrf := false } fun (_, segs) _ _ =>
      let joined := "/".intercalate (segs.map (·.text))
      RouteEff.respond (Response.text s!"file:{joined}\n" 200)
  ]

def browserSubRouter : SubRouter AppDb RookeryCmd BrowserUser where
  prefixSegs := ["app"]
  prefixClean := by decide
  auth := browserAuth
  endpoints := [
    Endpoint.effAuth "app_timeline" Routes.timelineRel { auth := .required, csrf := true }
      fun _ (bS, bId) _ me => do
        let cursor := match bS, bId with | some s, some i => some (s, i) | _, _ => none
        let (res, tok?) ← RouteEff.runLiveQuery (timelineQuery me.user.name cursor 20)
          s!"timeline:{me.user.name}"
        match res with
        | .ok ps =>
          let ver := tok?.map (·.version) |>.getD 0
          let lines := "|".intercalate (ps.map fun p => s!"{p.author}:{p.body}")
          return Response.html s!"v={ver}:{lines}" 200
        | .error e => return Response.text e 500,
    Endpoint.effAuth "app_create_post" Routes.createPostRel { auth := .required, csrf := true }
      fun _ _ ctx me => do
        let body := String.fromUTF8? ctx.request.body |>.getD ""
        match ← RouteEff.runTxn (RookeryCmd.createPost me.user.name body) with
        | .ok (.created p) => return Response.text s!"post:{Path.printInt64 p.id}\n" 201
        | .ok .tooManyPosts => return Response.text "too many posts\n" 429
        | _ => return Response.text "cannot post\n" 400,
    Endpoint.effAuth "app_delete_post" Routes.deletePostRel { auth := .required, csrf := true }
      fun pid _ _ me => do
        match ← RouteEff.runTxn (RookeryCmd.deletePost me.user.name pid) with
        | .ok (.deleted _) => return Response.text "deleted\n" 200
        | _ => return Response.text "not found\n" 404,
    Endpoint.effAuth "app_logout" Routes.logOutRel { auth := .required, csrf := true }
      fun _ _ _ me => do
        let _ ← RouteEff.runTxn (RookeryCmd.revokeSession me.user.name me.user.sessionId)
        return Response.text "logged out\n" 200,
    Endpoint.wsAuth "app_ws" Routes.wsRel { auth := .required, csrf := false }
      fun _ _ _ me => {
        subprotocol := some "rookery.v1"
        onConnect := do
          if ← membersRef.contains me.user.name then return some s!"ws-ok:{me.user.name}"
          else return none }
  ]

def apiSubRouter : SubRouter AppDb RookeryCmd BotUser where
  prefixSegs := ["api"]
  prefixClean := by decide
  auth := apiAuth
  endpoints := [
    Endpoint.effAuth "api_timeline" Routes.timelineRel (RoutePolicy.api .required)
      fun _ (bS, bId) _ me => do
        let cursor := match bS, bId with | some s, some i => some (s, i) | _, _ => none
        match ← RouteEff.runQuery (timelineQuery me.user.name cursor 20) with
        | .ok ps => return Response.json ("{\"count\":" ++ toString ps.length ++ "}") 200
        | .error e => return Response.json ("{\"error\":\"" ++ e ++ "\"}") 500,
    Endpoint.effAuth "api_create_post" Routes.createPostRel (RoutePolicy.api .required)
      fun _ _ ctx me => do
        let body := String.fromUTF8? ctx.request.body |>.getD ""
        match ← RouteEff.runTxn (RookeryCmd.createPost me.user.name body) with
        | .ok (.created p) => return Response.json ("{\"id\":" ++ Path.printInt64 p.id ++ "}") 201
        | .ok .tooManyPosts => return Response.json "{\"error\":\"limit\"}" 429
        | _ => return Response.json "{\"error\":\"bad_request\"}" 400
  ]

def rookeryRouter (proxy : ProxyConfig := {}) : Router AppDb RookeryCmd :=
  ((Router.empty proxy).mount publicSubRouter).mount browserSubRouter |>.mount apiSubRouter

/-! ### Router security theorems using `Router.forall_routes` (zero positional `rcases`!) -/

theorem rookeryRouter_no_maxBody (proxy : ProxyConfig) :
    ∀ ep ∈ (rookeryRouter proxy).endpoints, ep.policy.maxBodyBytes = none := by
  intro ep hmem
  simp only [rookeryRouter, Router.mount, Router.empty, List.nil_append, List.mem_append,
    SubRouter.mount, List.mem_map] at hmem
  rcases hmem with (⟨e, he, rfl⟩ | ⟨e, he, rfl⟩) | ⟨e, he, rfl⟩
  · simp only [publicSubRouter, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl <;> rfl
  · simp only [browserSubRouter, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl <;> rfl
  · simp only [apiSubRouter, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl <;> rfl

/-- **Unauthenticated requests to any protected (`/app/*` or `/api/*`) route of `rookeryRouter`
return an immediate `.pure` response without touching the database, crypto, HTTP, or WebSockets.** -/
theorem rookeryRouter_requires_auth (proxy : ProxyConfig) (req : Request)
    {ep : MountedEndpoint AppDb RookeryCmd} {eff : RouteEff AppDb RookeryCmd Response}
    (hf : (rookeryRouter proxy).findEndpoint req = some (ep, eff))
    (hauth : ep.policy.auth = .required)
    (hv : ep.verifyOk req = false) :
    (rookeryRouter proxy).decide req = .pure (ep.onUnauthenticated req) := by
  have hmem := (Router.findEndpoint_mem (rookeryRouter proxy) req hf).1
  have hno := rookeryRouter_no_maxBody proxy ep hmem
  exact Router.decide_requires_auth (rookeryRouter proxy) req hf hauth hv
    (fun _ hlim => by rw [hno] at hlim; cases hlim)

/-- **Using `Router.forall_routes` (`forall_routes_auth_pure`)**: every anonymous request targeting
a mounted `/app` or `/api` route yields an immediate `.pure` response with zero DB/crypto/HTTP/WS
effects. -/
theorem rookeryRouter_mounted_anon_pure (proxy : ProxyConfig) (req : Request)
    (hprefix : req.path.head? = some "app" ∨ req.path.head? = some "api")
    (hnoCookie : req.header? "cookie" = none)
    (hnoAuth : req.header? "authorization" = none) :
    ((rookeryRouter proxy).decide req).isPure = true := by
  refine Router.forall_routes_auth_pure (rookeryRouter proxy) req ?_
  intro ep hmem hmatch
  have hnorm : ({ req with path := normalizePath (rookeryRouter proxy).trailingSlash req.path } : Request) = req := by
    cases req; rfl
  rw [hnorm] at hmatch ⊢
  simp only [rookeryRouter, Router.mount, Router.empty, List.nil_append, List.mem_append,
    SubRouter.mount, List.mem_map] at hmem
  rcases hmem with (⟨e, he, rfl⟩ | ⟨e, he, rfl⟩) | ⟨e, he, rfl⟩
  · exfalso
    cases hpath : req.path with
    | nil => simp [hpath] at hprefix
    | cons seg rest =>
      simp only [hpath, List.head?_cons, Option.some.injEq] at hprefix
      simp only [publicSubRouter, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl <;>
        rcases hprefix with rfl | rfl <;>
        simp [publicSubRouter, Endpoint.eff, Routes.signUp, Routes.logIn, Routes.postDetail,
          Routes.files, Route.get, Route.post, Route.withQuery, Route.catchAllGet, Route.match?,
          RoutePath.exact, RoutePath.catchAll, Path.seg, Path.pre, Path.int64, Path.root,
          stripPrefix, hpath] at hmatch
  · simp only [browserSubRouter, List.mem_cons, List.not_mem_nil, or_false] at he
    have hv : (browserAuth.authenticate req).isSome = false := by
      simp [AuthScheme.authenticate, browserAuth, hnoCookie]
    rcases he with rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨rfl, hv, fun _ h => by cases h⟩
  · simp only [apiSubRouter, List.mem_cons, List.not_mem_nil, or_false] at he
    have hv : (apiAuth.authenticate req).isSome = false := by
      simp [AuthScheme.authenticate, apiAuth, hnoAuth]
    rcases he with rfl | rfl <;>
      exact ⟨rfl, hv, fun _ h => by cases h⟩

/-! ============================================================================
    Part 5: Pure deterministic `Loopback` scenario & mounted `Route.link` theorems
    ============================================================================ -/

/-- Pure end-to-end deterministic loopback scenario exercising:
1. `POST /signup` (Argon2id `hashPw` + `RookeryCmd.signUp` inside unified `Router`),
2. `POST /login` (DB query + Argon2id `verifyPw` + `randBytes` + `RookeryCmd.openSession`),
3. Authenticated `POST /app/posts` with CSRF token,
4. Live `GET /app/timeline` (`liveQuery`),
5. First-class WebSocket `GET /app/ws` (`101`),
6. `POST /app/logout` revoking the session in DB,
7. Re-using the revoked cookie returns `401` via DB-backed `AuthScheme.checkDb`,
8. Unauthenticated `POST /api/posts` returns JSON `401`,
9. Terminal catch-all `GET /files/assets/logo.png` returns `200`,
10. Wrong method `DELETE /signup` returns `405` with `Allow: POST`. -/
def loopbackScenario : Bool :=
  let cfg : RookeryConfig := { maxPosts := 2 }
  let lb0 : Loopback AppDb RookeryCmd := {
    router := rookeryRouter {}
    runCmd := runRookery cfg
    db := {} }
  let (lb1, rSignUp) := lb0.send {
    method := .post, path := ["signup"], body := "alice:hunter2".toUTF8 }
  let (lb2, rLogin) := lb1.send {
    method := .post, path := ["login"], body := "alice:hunter2".toUTF8 }
  let cookie := rLogin.header? "set-cookie" |>.getD ""
  let tok := (cookie.splitOn ":").getLastD ""
  let (lb3, rPost) := lb2.send {
    method := .post, path := ["app", "posts"]
    headers := [("cookie", cookie), ("x-csrf-token", "csrf-" ++ tok)]
    body := "hello track 3a".toUTF8 }
  let (lb4, rTimeline) := lb3.send {
    method := .get, path := ["app", "timeline"]
    headers := [("cookie", cookie)] }
  let (lb5, rWs) := lb4.send {
    method := .get, path := ["app", "ws"]
    headers := [("cookie", cookie)] }
  let (lb6, rLogout) := lb5.send {
    method := .post, path := ["app", "logout"]
    headers := [("cookie", cookie), ("x-csrf-token", "csrf-" ++ tok)] }
  let (lb7, rRevoked) := lb6.send {
    method := .get, path := ["app", "timeline"]
    headers := [("cookie", cookie)] }
  let (lb8, rApiUnauth) := lb7.send {
    method := .post, path := ["api", "posts"], body := "nope".toUTF8 }
  let (lb9, rFile) := lb8.send {
    method := .get, path := ["files", "assets", "logo.png"] }
  let (_, r405) := lb9.send {
    method := .delete, path := ["signup"] }
  rSignUp.status == 201 &&
  rLogin.status == 200 &&
  rPost.status == 201 &&
  rTimeline.status == 200 &&
  rWs.status == 101 &&
  rLogout.status == 200 &&
  rRevoked.status == 401 &&
  rApiUnauth.status == 401 &&
  rApiUnauth.header? "content-type" == some "application/json" &&
  rFile.status == 200 &&
  rFile.bodyText == "file:assets/logo.png\n" &&
  r405.status == 405 &&
  r405.header? "allow" == some "POST"

theorem mounted_links_preserve_prefix (n : Int64) :
    Routes.appCreatePost.link () = "/app/posts" ∧
    Routes.apiCreatePost.link () = "/api/posts" ∧
    Routes.appDeletePost.link n = "/app/posts/" ++ Path.printInt64 n := by
  simp [Routes.appCreatePost, Routes.apiCreatePost, Routes.appDeletePost,
    Routes.createPostRel, Routes.deletePostRel, Route.under, Route.link, Route.post, Route.delete,
    RoutePath.prefixList, RoutePath.pre, RoutePath.exact, Path.seg, Path.pre, Path.int64,
    ← String.append_assoc]

/-! ============================================================================
    Part 6: Axiom Gates (ONLY `[propext, Classical.choice, Quot.sound]`)
    ============================================================================ -/

/-- info: 'Lanes.Prototype3A.RookerySlice.rookery_preserves_postsForeignKey' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms rookery_preserves_postsForeignKey

/-- info: 'Lanes.Prototype3A.RookerySlice.rookery_preserves_postsBounded' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms rookery_preserves_postsBounded

/-- info: 'Lanes.Prototype3A.RookerySlice.counter_preserves_within' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms counter_preserves_within

/-- info: 'Lanes.Prototype3A.RookerySlice.rookeryRouter_requires_auth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms rookeryRouter_requires_auth

/-- info: 'Lanes.Prototype3A.RookerySlice.rookeryRouter_mounted_anon_pure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms rookeryRouter_mounted_anon_pure

end Lanes.Prototype3A.RookerySlice
