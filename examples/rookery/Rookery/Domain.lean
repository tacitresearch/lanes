import Lanes

/-!
# Rookery domain

Typed schema (`lanes_data schema RookeryDb`), schema-generated DDL (`RookeryDb.postgresDdl` /
`RookeryDb.sqliteDdl` / `Migration.ofOps`), pure `QueryME`/`TxnME` operations with typed domain
aborts (`RookeryError`), 1-RTT `DbM.both` pipelining, SQL `= ANY` + `ORDER BY` + `KeysetCursor`
timelines, native `DbM` `Auth.Rows`/`Keys.onceM`, and decidable invariants.
-/

namespace Rookery

open Lanes Lanes.Db Lanes.Db.DbM

/-! ## Refined domain types -/

/-- An account name: 1–20 lowercase letters, digits, or `_`. -/
def Name.valid (s : String) : Bool :=
  0 < s.length && s.length ≤ 20 && s.toList.all fun c => c.isLower || c.isDigit || c == '_'

abbrev Name := { s : String // Name.valid s }

def Name.ofString? (s : String) : Option Name :=
  if h : Name.valid s then some ⟨s, h⟩ else none

/-- Post body: 1–280 characters. -/
def Body.valid (s : String) : Bool :=
  0 < s.length && s.length ≤ 280

abbrev Body := { s : String // Body.valid s }

def Body.ofString? (s : String) : Option Body :=
  if h : Body.valid s then some ⟨s, h⟩ else none

/-! ## Tables and schema -/

lanes_data structure Member where
  name : String
  hash : String
  bot : Bool
  token : Int64
  lastSeq : Int64
  lockedAt_s : Int64
  deriving DecidableEq, Repr, Hashable
  table members key name

lanes_data structure Post where
  author : String
  id : Int64
  body : String
  posted_s : Int64
  deriving DecidableEq, Repr, Hashable
  table posts key author, id
    index byTime on author, posted_s

lanes_data structure Follow where
  follower : String
  followee : String
  deriving DecidableEq, Repr, Hashable
  table follows key follower, followee

lanes_data structure Window where
  name : String
  start_s : Int64
  count : Int64
  deriving DecidableEq, Repr, Hashable
  table windows key name

lanes_data structure Counter where
  name : String
  next : Int64
  deriving DecidableEq, Repr, Hashable
  table counters key name

lanes_data schema RookeryDb where
  members : String => Member := members
  posts : (String × Int64) => Post := posts
  follows : (String × String) => Follow := follows
  windows : String => Window := windows
  counters : String => Counter := counters
  apiKeys : String => Keys.KeyEntry := (Keys.KeyEntry.tableCodec "api_keys")
  failures : String => Auth.Rows.AttemptsRow := (Auth.Rows.Failures.tableCodec {})
  sessions : Int64 => Auth.Rows.SessionRow := (Auth.Rows.Sessions.tableCodec {})

deriving instance Hashable for RookeryDb

/-- Declarative initial schema migration compiled via `Migration.ofOps`. -/
def initialMigration : Migration :=
  Migration.ofOps "0001_rookery.sql"
    (RookeryDb.schema.map MigrationOp.createTable)

/-- Schema-generated PostgreSQL initial migration including the `lanes_ids` block sequence. -/
def postgresMigrations : List (String × String) :=
  [("0001_rookery.sql", RookeryDb.postgresDdl (sequences := [("lanes_ids", 1024)]))]

/-- Schema-generated SQLite initial migration. -/
def sqliteMigrations : List (String × String) :=
  [("0001_rookery.sql", RookeryDb.sqliteDdl)]

/-- Tables watched by live timeline queries and announced on commit. -/
def liveTables : List String :=
  [posts.table.name, follows.table.name, (Auth.Rows.Sessions.table {}).table.name]

/-! ## Idempotency codec & configuration -/

/-- Encoded bot API reply `(code, number)`; request fingerprinting lives in `Keys.KeyEntry.requestHash`. -/
abbrev Remembered := Int64 × Int64

def apiKeysCodec : Keys Remembered :=
  { name := "api_keys"
    payload := .pair .int64 .int64 Jobs.Payload.int64_colon }

/-- Key of an account's API change numbered `seq`. -/
def keyOf (n : String) (seq : Int64) : String :=
  n ++ "/" ++ toString seq.toInt

structure Config where
  maxAccounts : Nat := 1000
  maxSessions : Nat := 4
  maxFailures : Nat := 5
  maxFailures_lt : maxFailures < 2 ^ 63 := by decide
  maxPerWindow : Nat := 10
  maxPerWindow_lt : maxPerWindow < 2 ^ 63 := by decide
  timelineMax : Nat := 50
  window_s : Nat := 60
  lockout_s : Nat := 300
  idle_s : Nat := 86400
  absolute_s : Nat := 2592000

def Config.failures (config : Config) : Auth.Rows.Failures.Config :=
  { limit := config.maxFailures, limit_lt := config.maxFailures_lt, lockout_s := config.lockout_s }

def Config.sessions (config : Config) : Auth.Rows.Sessions.Config :=
  { idle_s := config.idle_s, absolute_s := config.absolute_s }

/-! ## Typed errors, actions, and replies -/

inductive RookeryError where
  | nameTaken
  | accountsFull
  | staleHash
  | locked
  | badToken
  | staleSeq
  | reusedSeq
  | idCollision
  deriving DecidableEq, Repr, Hashable

abbrev RookeryQuery := QueryME RookeryDb RookeryError
abbrev RookeryTxn := TxnME RookeryDb RookeryError

structure TimelineCursor where
  posted_s : Int64
  id : Int64
  deriving DecidableEq, Repr, Hashable

lanes_data inductive Action where
  | post (body : { s : String // Body.valid s })
  | delete (post : Int64)
  | follow (whom : { s : String // Name.valid s })
  | unfollow (whom : { s : String // Name.valid s })
  | timeline (cursor? : Option TimelineCursor := none)
  deriving DecidableEq, Repr, Hashable

def Action.text : Action → String
  | .post body => "post " ++ body.val
  | .delete id => "delete " ++ toString id.toInt
  | .follow whom => "follow " ++ whom.val
  | .unfollow whom => "unfollow " ++ whom.val
  | .timeline _ => "timeline"

def Action.kind : Action → String
  | .post _ => "post"
  | .delete _ => "delete"
  | .follow _ => "follow"
  | .unfollow _ => "unfollow"
  | .timeline _ => "timeline"

lanes_data inductive Checked where
  | wrong (stored : Option String)
  | right (stored : String) (rehash : Option String)
  deriving DecidableEq, Repr, Hashable

def Checked.stored : Checked → Option String
  | .wrong stored => stored
  | .right stored _ => some stored

inductive LogInResult where
  | loggedIn (session : Int64) (at_s : Int64)
  | refused
  deriving DecidableEq, Repr, Hashable

inductive ActReply where
  | posted (post : Int64)
  | rateLimited
  | deleted
  | notYours
  | followed
  | unfollowed
  | noSuchAccount
  | feed (posts : List Post)
  deriving DecidableEq, Repr, Hashable

def ActReply.code : ActReply → Int64 × Int64
  | .posted id => (1, id)
  | .deleted => (2, 0)
  | .notYours => (3, 0)
  | .followed => (4, 0)
  | .unfollowed => (5, 0)
  | .noSuchAccount => (6, 0)
  | .rateLimited => (8, 0)
  | .feed _ => (0, 0)

def ActReply.ofCode : Int64 × Int64 → ActReply
  | (1, id) => .posted id
  | (2, _) => .deleted
  | (3, _) => .notYours
  | (4, _) => .followed
  | (5, _) => .unfollowed
  | (6, _) => .noSuchAccount
  | (8, _) => .rateLimited
  | _ => .noSuchAccount

inductive Request where
  | signUp (name : Name) (hash : String) (bot : Bool)
  | logIn (name : Name) (checked : Checked)
  | logOut (name : Name) (session : Int64)
  | newToken (name : Name) (session : Int64)
  | web (name : Name) (session : Int64) (op : Action)
  | api (name : Name) (token : Int64) (seq : Int64) (op : Action)
  | profile (name : Name) (cursor? : Option TimelineCursor := none)
  | watch (name : Name) (session : Int64) (cursor? : Option TimelineCursor := none)
  deriving DecidableEq, Repr, Hashable

def Request.name : Request → Name
  | .signUp n .. | .logIn n .. | .logOut n .. | .newToken n .. | .web n .. | .api n ..
  | .profile n _ | .watch n .. => n

def Request.kind : Request → String
  | .signUp .. => "signup"
  | .logIn .. => "login"
  | .logOut .. => "logout"
  | .newToken .. => "token"
  | .web _ _ op => "web." ++ op.kind
  | .api _ _ _ op => "api." ++ op.kind
  | .profile .. => "profile"
  | .watch .. => "watch"

inductive Reply where
  | signedUp
  | loggedIn (session : Int64) (at_s : Int64)
  | refused
  | loggedOut
  | noSession
  | token (generation : Int64) (at_s : Int64)
  | act (reply : ActReply)
  | profile (member : Option Member) (posts : List Post)
  deriving DecidableEq, Repr, Hashable

/-! ## Pure `QueryME` queries -/

variable (config : Config)

def postOrder : OrderBy posts :=
  posts.col.posted_s.desc ++ posts.col.id.desc

/-- Member's stored password hash (same `EffectBackend`, no separate program). -/
def storedHashQuery (n : String) : RookeryQuery (Option String) := do
  return (← RookeryDb.membersRef.get n).map (·.hash)

/-- Member `n` when `token` matches its current non-zero API token generation. -/
def bearerQuery (n : String) (token : Int64) : RookeryQuery (Option Member) := do
  return (← RookeryDb.membersRef.get n).filter fun m => m.token ≠ 0 ∧ token = m.token

/-- Newest posts of `n`, ordered in SQL by `posted_s DESC, id DESC` with optional `KeysetCursor`. -/
def postsOf (n : String) (cursor? : Option TimelineCursor := none) : RookeryQuery (List Post) :=
  let keyset? := cursor?.map fun c =>
    KeysetCursor.of2 posts.col.posted_s c.posted_s posts.col.id c.id .desc
  RookeryDb.postsRef.scanKeyset (posts.col.author.eq n) postOrder keyset? config.timelineMax

/-- Posts of `n` and the accounts `n` follows, ordered in SQL with `= ANY`, `ORDER BY`,
optional `KeysetCursor`, and `LIMIT timelineMax` (zero in-memory sort, zero post/follow caps). -/
def timelineQuery (n : String) (cursor? : Option TimelineCursor := none) : RookeryQuery (List Post) := do
  let following ← RookeryDb.followsRef.scanWhere (follows.col.follower.eq n) .pk (Scan.in_max - 1)
  let authors := n :: following.map (·.followee)
  let keyset? := cursor?.map fun c =>
    KeysetCursor.of2 posts.col.posted_s c.posted_s posts.col.id c.id .desc
  RookeryDb.postsRef.scanKeyset (posts.col.author.anyOf authors) postOrder keyset? config.timelineMax

/-- Member row and newest posts pipelined in 1 RTT via `DbM.both`. -/
def profileQuery (n : String) (cursor? : Option TimelineCursor := none) :
    RookeryQuery (Option Member × List Post) :=
  DbM.both (RookeryDb.membersRef.get n) (postsOf config n cursor?)

/-- Read-only live timeline: checks session via `Auth.Rows.Sessions.holderM` without touching the row. -/
def watchTimelineQuery (at_s : Int64) (n : String) (sid : Int64)
    (cursor? : Option TimelineCursor := none) : RookeryQuery (Option (List Post)) := do
  if (← Auth.Rows.Sessions.holderM config.sessions RookeryDb.sessionsRef sid at_s) == some n then
    return some (← timelineQuery config n cursor?)
  else
    return none

/-- Bot timeline: verifies token generation and reads SQL-ordered timeline. -/
def apiTimelineQuery (n : String) (token : Int64)
    (cursor? : Option TimelineCursor := none) : RookeryQuery (List Post) := do
  match ← bearerQuery n token with
  | none => DbM.abort .badToken
  | some _ => timelineQuery config n cursor?

/-! ## Pure `TxnME` transactions -/

def signUpTxn (n : String) (hash : String) (bot : Bool) : RookeryTxn Unit := do
  let (existing?, counter?) ← DbM.liftQuery
    (DbM.both (RookeryDb.membersRef.get n) (RookeryDb.countersRef.get "members"))
  if existing?.isSome then DbM.abort .nameTaken
  let count := (counter?.map (·.next)).getD 0
  if config.maxAccounts ≤ count.toInt.toNat then DbM.abort .accountsFull
  discard <| RookeryDb.membersRef.insert
    { name := n, hash, bot, token := 0, lastSeq := 0, lockedAt_s := 0 }
  discard <| RookeryDb.countersRef.upsert { name := "members", next := count + 1 }

/-- Whether `(t₁, id₁)` is no newer than `(t₂, id₂)`. -/
def older (a b : Int64 × Int64) : Bool :=
  a.1.toInt < b.1.toInt || (a.1 == b.1 && a.2.toInt ≤ b.2.toInt)

def closeSessions : List Auth.Rows.SessionRow → RookeryTxn Unit
  | [] => DbM.pure ()
  | s :: rest => do
    Auth.Rows.Sessions.closeM RookeryDb.sessionsRef s.id
    closeSessions rest

/-- Allocate a fresh session id via `DbM.freshId`, open it for `n`, and close the oldest beyond
`maxSessions`. -/
def openSessionTxn (at_s : Int64) (n : String) : RookeryTxn Int64 := do
  let id ← DbM.freshId
  if !(← Auth.Rows.Sessions.openM RookeryDb.sessionsRef id n at_s) then
    DbM.abort .idCollision
  let open_ ← Auth.Rows.Sessions.ofUserM RookeryDb.sessionsRef n (config.maxSessions + 1)
  let oldest := open_.mergeSort fun a b => older (a.started_s, a.id) (b.started_s, b.id)
  closeSessions (oldest.take (open_.length - config.maxSessions))
  return id

/-- Verify the stored hash still equals what the password was checked against; abort with
`.staleHash` otherwise so stale checks never open a session. -/
def memberWithTxn (n : String) (stored : Option String) : RookeryTxn (Option Member) := do
  let found ← RookeryDb.membersRef.get n
  if found.map (·.hash) = stored then return found else DbM.abort .staleHash

def logInTxn (at_s : Int64) (n : String) (checked : Checked) : RookeryTxn LogInResult := do
  match ← memberWithTxn n checked.stored with
  | none => return .refused
  | some m =>
    if ← Auth.Rows.Failures.lockedM config.failures RookeryDb.failuresRef n at_s then
      DbM.abort .locked
    match checked with
    | .wrong _ =>
      let a ← Auth.Rows.Failures.failedM config.failures RookeryDb.failuresRef n at_s
      if a.locked then
        discard <| RookeryDb.membersRef.replace { m with name := n, lockedAt_s := at_s }
      return .refused
    | .right _ rehash =>
      Auth.Rows.Failures.succeededM config.failures RookeryDb.failuresRef n at_s
      if let some hash := rehash then
        discard <| RookeryDb.membersRef.replace { m with name := n, hash }
      let sid ← openSessionTxn config at_s n
      return .loggedIn sid at_s

def sessionTxn (at_s : Int64) (n : String) (sid : Int64) : RookeryTxn Bool := do
  return (← Auth.Rows.Sessions.acceptsM config.sessions RookeryDb.sessionsRef sid at_s) == some n

def logOutTxn (at_s : Int64) (n : String) (sid : Int64) : RookeryTxn Bool := do
  if ← sessionTxn config at_s n sid then
    Auth.Rows.Sessions.closeM RookeryDb.sessionsRef sid
    return true
  else
    return false

def newTokenTxn (at_s : Int64) (n : String) (sid : Int64) : RookeryTxn (Option Int64) := do
  if ← sessionTxn config at_s n sid then
    match ← RookeryDb.membersRef.get n with
    | some m =>
      let next := m.token + 1
      discard <| RookeryDb.membersRef.replace { m with name := n, token := next }
      return some next
    | none => return none
  else
    return none

/-- Post under a lazy `DbM.freshId`. Reads `members` and `windows` in 1 RTT via `DbM.both`,
enforcing the `postsForeignKey` and per-window rate limit without any artificial total-post cap. -/
def postTxn (at_s : Int64) (n : String) (body : String) : RookeryTxn ActReply := do
  let (member?, win?) ← DbM.liftQuery
    (DbM.both (RookeryDb.membersRef.get n) (RookeryDb.windowsRef.get n))
  if member?.isNone then return .noSuchAccount
  let w := win?.getD { name := n, start_s := at_s, count := 0 }
  let (start_s, count) :=
    if w.start_s.toInt + config.window_s ≤ at_s.toInt then (at_s, 0)
    else (w.start_s, w.count.toInt.toNat)
  if config.maxPerWindow ≤ count then return .rateLimited
  let id ← DbM.freshId
  if ← RookeryDb.postsRef.insert { author := n, id, body, posted_s := at_s } then
    discard <| RookeryDb.windowsRef.upsert { name := n, start_s, count := Int64.ofNat (count + 1) }
    return .posted id
  else
    DbM.abort .idCollision

def deleteTxn (n : String) (postId : Int64) : RookeryTxn ActReply := do
  if ← RookeryDb.postsRef.delete (n, postId) then return .deleted
  else return .notYours

/-- Follow `whom` after checking both accounts and existing follow in 1 RTT via `DbM.both`. -/
def followTxn (n whom : String) : RookeryTxn ActReply := do
  if whom = n then return .followed
  let ((me?, target?), existing?) ← DbM.liftQuery
    (DbM.both (DbM.both (RookeryDb.membersRef.get n) (RookeryDb.membersRef.get whom))
      (RookeryDb.followsRef.get (n, whom)))
  if existing?.isSome then return .followed
  if me?.isNone || target?.isNone then return .noSuchAccount
  discard <| RookeryDb.followsRef.insert { follower := n, followee := whom }
  return .followed

def unfollowTxn (n whom : String) : RookeryTxn ActReply := do
  discard <| RookeryDb.followsRef.delete (n, whom)
  return .unfollowed

def actTxn (at_s : Int64) (n : String) : Action → RookeryTxn ActReply
  | .post body => postTxn config at_s n body.val
  | .delete postId => deleteTxn n postId
  | .follow whom => followTxn n whom.val
  | .unfollow whom => unfollowTxn n whom.val
  | .timeline cursor? => ActReply.feed <$> DbM.liftQuery (timelineQuery config n cursor?)

def webActTxn (at_s : Int64) (n : String) (sid : Int64) (op : Action) :
    RookeryTxn (Option ActReply) := do
  if ← sessionTxn config at_s n sid then
    return some (← actTxn config at_s n op)
  else
    return none

/-- Bot API mutation guarded by F3's `Keys.onceM`: same `(n, seq)` + same action replays the
recorded answer without writing; same `(n, seq)` + different action aborts `.reusedSeq`. -/
def apiChangeTxn (at_s : Int64) (n : String) (m : Member) (seq : Int64) (op : Action) :
    RookeryTxn ActReply := do
  let remembered ← apiKeysCodec.onceM RookeryDb.apiKeysRef (keyOf n seq) op.text (do
    let reply ← actTxn config at_s n op
    if m.lastSeq < seq then
      discard <| RookeryDb.apiKeysRef.delete (keyOf n m.lastSeq)
      discard <| RookeryDb.membersRef.replace { m with name := n, lastSeq := seq }
    return reply.code) .reusedSeq
  return ActReply.ofCode remembered

def apiTxn (at_s : Int64) (n : String) (token seq : Int64) (op : Action) : RookeryTxn ActReply :=
  match op with
  | .timeline cursor? => ActReply.feed <$> DbM.liftQuery (apiTimelineQuery config n token cursor?)
  | _ => do
    match ← DbM.liftQuery (bearerQuery n token) with
    | none => DbM.abort .badToken
    | some m =>
      if seq < m.lastSeq then DbM.abort .staleSeq
      else apiChangeTxn config at_s n m seq op

/-! ## Unified request dispatch (`run` & `CmdHandlerE`) -/

def run (at_s : Int64) : Request → RookeryTxn Reply
  | .signUp n hash bot => do signUpTxn config n.val hash bot; return .signedUp
  | .logIn n checked => do
    match ← logInTxn config at_s n.val checked with
    | .loggedIn sid t => return .loggedIn sid t
    | .refused => return .refused
  | .logOut n sid => do
    if ← logOutTxn config at_s n.val sid then return .loggedOut else return .noSession
  | .newToken n sid => do
    match ← newTokenTxn config at_s n.val sid with
    | some gen => return .token gen at_s
    | none => return .noSession
  | .web n sid op => do
    match ← webActTxn config at_s n.val sid op with
    | some r => return .act r
    | none => return .noSession
  | .api n token seq op => Reply.act <$> apiTxn config at_s n.val token seq op
  | .profile n cursor? => do
    let (m?, ps) ← DbM.liftQuery (profileQuery config n.val cursor?)
    return .profile m? ps
  | .watch n sid cursor? => do
    match ← DbM.liftQuery (watchTimelineQuery config at_s n.val sid cursor?) with
    | some ps => return .act (.feed ps)
    | none => return .noSession

structure Ask where
  at_s : Int64
  request : Request
  deriving DecidableEq, Repr, Hashable

inductive Cmd : Type → Type where
  | exec (ask : Ask) : Cmd Reply

def cmdHandler : CmdHandlerE RookeryDb RookeryError Cmd where
  run
    | .exec a => run config a.at_s a.request

/-! ## Domain invariants (decidable for `Find.Typed` & proved in `Proofs/Domain.lean`) -/

/-- A rate-limit window holds at most `maxPerWindow` posts. -/
def Window.Within (w : Window) : Prop := w.count.toInt ≤ config.maxPerWindow

instance : DecidablePred (Window.Within config) :=
  fun _ => inferInstanceAs (Decidable (_ ≤ _))

/-- No rate-limit window holds more than `maxPerWindow` posts. -/
def WindowsWithin (db : RookeryDb) : Prop :=
  ∀ k w, db.windows.get k = some w → Window.Within config w

/-- No account holds more than `maxFailures` failed log-ins, and reaching the limit sets `locked`. -/
def FailuresBounded (db : RookeryDb) : Prop :=
  ∀ u r, db.failures.get u = some r → Auth.Attempts.Bounded config.maxFailures r.attempts

/-- Every post's author exists in `members`. -/
def PostsForeignKey (db : RookeryDb) : Prop :=
  ∀ k p, db.posts.get k = some p → (db.members.get p.author).isSome = true

/-- Both follower and followee of every follow edge exist in `members`. -/
def FollowsForeignKey (db : RookeryDb) : Prop :=
  ∀ k f, db.follows.get k = some f →
    (db.members.get f.follower).isSome = true ∧ (db.members.get f.followee).isSome = true

/-- Combined rate-limit and failed-login bounds. -/
def Bounded (db : RookeryDb) : Prop :=
  WindowsWithin config db ∧ FailuresBounded config db

/-- Full domain invariant: bounds plus `posts` and `follows` foreign keys. -/
def Valid (db : RookeryDb) : Prop :=
  Bounded config db ∧ PostsForeignKey db ∧ FollowsForeignKey db

private theorem tableMap_forall_iff {K V : Type} [DecidableEq K] (m : TableMap K V) (P : V → Prop) :
    (∀ k v, m.get k = some v → P v) ↔ ∀ kv ∈ m.entries, P kv.2 := by
  constructor
  · intro h kv hmem
    exact h kv.1 kv.2 ((TableMap.get_some_iff_mem m kv.1 kv.2).mpr hmem)
  · intro h k v hg
    exact h (k, v) ((TableMap.get_some_iff_mem m k v).mp hg)

instance : DecidablePred (WindowsWithin config) := fun db =>
  decidable_of_iff (∀ kv ∈ db.windows.entries, Window.Within config kv.2)
    (tableMap_forall_iff db.windows (Window.Within config)).symm

instance : DecidablePred (FailuresBounded config) := fun db =>
  have : DecidablePred (fun r : Auth.Rows.AttemptsRow =>
      Auth.Attempts.Bounded config.maxFailures r.attempts) :=
    fun _ => inferInstanceAs (Decidable (_ ∧ _))
  decidable_of_iff
    (∀ kv ∈ db.failures.entries, Auth.Attempts.Bounded config.maxFailures kv.2.attempts)
    (tableMap_forall_iff db.failures (fun r => Auth.Attempts.Bounded config.maxFailures r.attempts)).symm

instance : DecidablePred PostsForeignKey := fun db =>
  decidable_of_iff (∀ kv ∈ db.posts.entries, (db.members.get kv.2.author).isSome = true)
    (tableMap_forall_iff db.posts (fun p => (db.members.get p.author).isSome = true)).symm

instance : DecidablePred FollowsForeignKey := fun db =>
  decidable_of_iff
    (∀ kv ∈ db.follows.entries,
      (db.members.get kv.2.follower).isSome = true ∧ (db.members.get kv.2.followee).isSome = true)
    (tableMap_forall_iff db.follows (fun f =>
      (db.members.get f.follower).isSome = true ∧ (db.members.get f.followee).isSome = true)).symm

instance : DecidablePred (Bounded config) :=
  fun _ => inferInstanceAs (Decidable (_ ∧ _))

instance : DecidablePred (Valid config) :=
  fun _ => inferInstanceAs (Decidable (_ ∧ _))

end Rookery
