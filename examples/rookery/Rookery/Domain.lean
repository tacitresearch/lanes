import Lanes

/-! # Rookery's tables, queries, transactions, commands and invariants -/

namespace Rookery

open Lanes Lanes.Db Lanes.Db.DbM

/-! ## Refined domain types -/

def Name.valid (s : String) : Bool :=
  0 < s.length && s.length ≤ 20 && s.toList.all fun c => c.isLower || c.isDigit || c == '_'

abbrev Name := { s : String // Name.valid s }

def Name.ofString? (s : String) : Option Name :=
  if h : Name.valid s then some ⟨s, h⟩ else none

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
  deriving DecidableEq, Repr, Hashable
  table members key name

lanes_data structure Post where
  author : String
  id : Int64
  body : String
  posted_s : Int64
  deriving DecidableEq, Repr, Hashable, ToJson, FromJson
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

lanes_data schema RookeryDb where
  members : Rows members
  posts : Rows posts
  follows : Rows follows
  windows : Rows windows
  apiKeys : Rows (Keys.KeyEntry.tableCodec "api_keys")
  failures : Rows (Auth.Rows.Failures.tableCodec {})
  sessions : Rows (Auth.Rows.Sessions.tableCodec {})

def migrations : List Db.Migration :=
  [ Migration.ofOps "0001_initial"
      [ .createSequence,
        .createTable
          { name := "members", key := 1
            columns :=
              [ { name := "name", ty := .text },
                { name := "hash", ty := .text },
                { name := "bot", ty := .bool },
                { name := "token", ty := .int },
                { name := "last_seq", ty := .int } ] },
        .createTable
          { name := "posts", key := 2
            columns :=
              [ { name := "author", ty := .text },
                { name := "id", ty := .int },
                { name := "body", ty := .text },
                { name := "posted_s", ty := .int } ]
            indexes := [{ name := "by_time", columns := [0, 3] }] },
        .createTable
          { name := "follows", key := 2
            columns :=
              [ { name := "follower", ty := .text },
                { name := "followee", ty := .text } ] },
        .createTable
          { name := "windows", key := 1
            columns :=
              [ { name := "name", ty := .text },
                { name := "start_s", ty := .int },
                { name := "count", ty := .int } ] },
        .createTable
          { name := "api_keys", key := 1
            columns :=
              [ { name := "key", ty := .text },
                { name := "request_hash", ty := .text },
                { name := "answer", ty := .text },
                { name := "created_at_ms", ty := .int } ]
            indexes := [{ name := "by_created", columns := [3] }] },
        .createTable
          { name := "login_attempts", key := 1
            columns :=
              [ { name := "account", ty := .text },
                { name := "failures", ty := .int },
                { name := "locked", ty := .bool },
                { name := "locked_at_s", ty := .int } ] },
        .createTable
          { name := "sessions", key := 1
            columns :=
              [ { name := "id", ty := .int },
                { name := "account", ty := .text },
                { name := "started_s", ty := .int },
                { name := "used_s", ty := .int } ]
            indexes := [{ name := "by_user", columns := [1] }] } ] ]

example : migrations.foldl (fun s m => m.schema s) [] = RookeryDb.schema := by decide

def liveTables : List String :=
  [posts.table.name, follows.table.name, (Auth.Rows.Sessions.table {}).table.name]

/-! ## Idempotency codec & configuration -/

/-- Key of an account's API change numbered `seq`. -/
def keyOf (n : String) (seq : Int64) : String :=
  n ++ "/" ++ toString seq.toInt

structure Config where
  maxAccounts : Nat := 1000
  maxSessions : Nat := 4
  maxFailures : Int64 := 5
  maxPerWindow : Int64 := 10
  timelineMax : Nat := 50
  window_s : Nat := 60
  lockout_s : Nat := 300
  idle_s : Nat := 86400
  absolute_s : Nat := 2592000

def Config.failures (config : Config) : Auth.Rows.Failures.Config :=
  { limit := config.maxFailures, lockout_s := config.lockout_s }

def Config.sessions (config : Config) : Auth.Rows.Sessions.Config :=
  { idle_s := config.idle_s, absolute_s := config.absolute_s }

-- Leaves one slot for the viewer in `ColOf.anyOf`'s `Scan.in_max` (512) author filter.
def maxFollowed : Nat := Scan.in_max - 1

/-! ## Typed errors, actions, and replies -/

inductive RookeryError where
  | nameTaken
  | accountsFull
  | staleHash
  | locked
  | badToken
  | staleSeq
  | reusedSeq
  | idCollision -- Sequence-drawn `lanes_ids` are not proved disjoint from pre-existing rows.
  deriving DecidableEq, Repr, Hashable

structure TimelineCursor where
  posted_s : Int64
  id : Int64
  deriving DecidableEq, Repr, Hashable

lanes_data inductive Action where
  | post (body : { s : String // Body.valid s })
  | delete (post : Int64)
  | follow (whom : { s : String // Name.valid s })
  | unfollow (whom : { s : String // Name.valid s })
  deriving DecidableEq, Repr, Hashable, TagName

def Action.text : Action → String
  | .post body => "post " ++ body.val
  | .delete id => "delete " ++ toString id.toInt
  | .follow whom => "follow " ++ whom.val
  | .unfollow whom => "unfollow " ++ whom.val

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

lanes_data inductive ActReply where
  | posted (post : Int64)
  | rateLimited
  | deleted
  | notYours
  | followed
  | followLimit
  | unfollowed
  | noSuchAccount
  deriving DecidableEq, Repr, Hashable, ToJson, FromJson

def apiKeysCodec : Keys RookeryDb ActReply :=
  { ref := RookeryDb.apiKeysRef
    payload := Jobs.Payload.json }

@[simp] theorem apiKeysCodec_ref : apiKeysCodec.ref = RookeryDb.apiKeysRef := rfl

/-! ## Pure `QueryM` queries -/

variable (config : Config)

def postOrder : OrderBy posts :=
  posts.col.posted_s.desc ++ posts.col.id.desc

def storedHashQuery (n : String) : QueryM RookeryDb RookeryError (Option String) := do
  return (← RookeryDb.membersRef.get n).map (·.hash)

def bearerQuery (n : String) (token : Int64) : QueryM RookeryDb RookeryError (Option Member) := do
  return (← RookeryDb.membersRef.get n).filter fun m => m.token ≠ 0 ∧ token = m.token

def postsOf (n : String) (cursor? : Option TimelineCursor := none) : QueryM RookeryDb RookeryError (List Post) :=
  let keyset? := cursor?.map fun c =>
    KeysetCursor.of2 posts.col.posted_s c.posted_s posts.col.id c.id .desc
  RookeryDb.postsRef.scanKeyset (posts.col.author.eq n) postOrder keyset? config.timelineMax

def timelineQuery (n : String) (cursor? : Option TimelineCursor := none) : QueryM RookeryDb RookeryError (List Post) := do
  let following ← RookeryDb.followsRef.scanWhere (follows.col.follower.eq n) .pk maxFollowed
  let authors := n :: following.map (·.followee)
  let keyset? := cursor?.map fun c =>
    KeysetCursor.of2 posts.col.posted_s c.posted_s posts.col.id c.id .desc
  RookeryDb.postsRef.scanKeyset (posts.col.author.anyOf authors) postOrder keyset? config.timelineMax

def profileQuery (n : String) (cursor? : Option TimelineCursor := none) :
    QueryM RookeryDb RookeryError (Option Member × List Post) :=
  DbM.both (RookeryDb.membersRef.get n) (postsOf config n cursor?)

/-- Reads the session with `holderM`, which leaves its row as it was. -/
def watchTimelineQuery (at_s : Int64) (n : String) (sid : Int64)
    (cursor? : Option TimelineCursor := none) : QueryM RookeryDb RookeryError (Option (List Post)) := do
  if (← Auth.Rows.Sessions.holderM config.sessions RookeryDb.sessionsRef sid at_s) == some n then
    return some (← timelineQuery config n cursor?)
  else
    return none

def apiTimelineQuery (n : String) (token : Int64)
    (cursor? : Option TimelineCursor := none) : QueryM RookeryDb RookeryError (List Post) := do
  match ← bearerQuery n token with
  | none => DbM.abort .badToken
  | some _ => timelineQuery config n cursor?

/-! ## Pure `TxnM` transactions -/

def signUpTxn (n : String) (hash : String) (bot : Bool) : TxnM RookeryDb RookeryError Unit := do
  let (existing?, count) ← DbM.liftQuery
    (DbM.both (RookeryDb.membersRef.get n) (RookeryDb.membersRef.countWhere .true_))
  if existing?.isSome then DbM.abort .nameTaken
  if config.maxAccounts ≤ count then DbM.abort .accountsFull
  RookeryDb.membersRef.insert_ { name := n, hash, bot, token := 0, lastSeq := 0 }

/-- Whether `(t₁, id₁)` is no newer than `(t₂, id₂)`. -/
def older (a b : Int64 × Int64) : Bool :=
  a.1.toInt < b.1.toInt || (a.1 == b.1 && a.2.toInt ≤ b.2.toInt)

def openSessionTxn (at_s : Int64) (n : String) : TxnM RookeryDb RookeryError Int64 := do
  let id ← DbM.freshId
  if !(← Auth.Rows.Sessions.openM RookeryDb.sessionsRef id n at_s) then
    DbM.abort .idCollision
  let open_ ← Auth.Rows.Sessions.ofUserM RookeryDb.sessionsRef n (config.maxSessions + 1)
  let oldest := open_.mergeSort fun a b => older (a.started_s, a.id) (b.started_s, b.id)
  (oldest.take (open_.length - config.maxSessions)).forM fun s =>
    Auth.Rows.Sessions.closeM RookeryDb.sessionsRef s.id
  return id

/-- Aborts `.staleHash` unless the stored hash is the one the password was checked against. -/
def memberWithTxn (n : String) (stored : Option String) : TxnM RookeryDb RookeryError (Option Member) := do
  let found ← RookeryDb.membersRef.get n
  if found.map (·.hash) = stored then return found else DbM.abort .staleHash

def logInTxn (at_s : Int64) (n : String) (checked : Checked) : TxnM RookeryDb RookeryError LogInResult := do
  match ← memberWithTxn n checked.stored with
  | none => return .refused
  | some m =>
    if ← Auth.Rows.Failures.lockedM config.failures RookeryDb.failuresRef n at_s then
      DbM.abort .locked
    match checked with
    | .wrong _ =>
      let _ ← Auth.Rows.Failures.failedM config.failures RookeryDb.failuresRef n at_s
      return .refused
    | .right _ rehash =>
      Auth.Rows.Failures.succeededM config.failures RookeryDb.failuresRef n at_s
      if let some hash := rehash then
        RookeryDb.membersRef.replace_ { m with hash }
      let sid ← openSessionTxn config at_s n
      return .loggedIn sid at_s

def sessionTxn (at_s : Int64) (n : String) (sid : Int64) : TxnM RookeryDb RookeryError Bool := do
  match ← RookeryDb.sessionsRef.get sid with
  | some r =>
    if r.user = n then
      return (← Auth.Rows.Sessions.acceptsM config.sessions RookeryDb.sessionsRef sid at_s) == some n
    else
      return false
  | none => return false

def logOutTxn (at_s : Int64) (n : String) (sid : Int64) : TxnM RookeryDb RookeryError Bool := do
  if ← sessionTxn config at_s n sid then
    Auth.Rows.Sessions.closeM RookeryDb.sessionsRef sid
    return true
  else
    return false

def newTokenTxn (at_s : Int64) (n : String) (sid : Int64) : TxnM RookeryDb RookeryError (Option Int64) := do
  if ← sessionTxn config at_s n sid then
    match ← RookeryDb.membersRef.get n with
    | some m =>
      let next := m.token + 1
      RookeryDb.membersRef.replace_ { m with token := next }
      return some next
    | none => return none
  else
    return none

def postTxn (at_s : Int64) (n : String) (body : String) : TxnM RookeryDb RookeryError ActReply := do
  let (member?, win?) ← DbM.liftQuery
    (DbM.both (RookeryDb.membersRef.get n) (RookeryDb.windowsRef.get n))
  if member?.isNone then return .noSuchAccount
  let w := win?.getD { name := n, start_s := at_s, count := 0 }
  let (start_s, count) :=
    if w.start_s.toInt + config.window_s ≤ at_s.toInt then (at_s, 0)
    else (w.start_s, w.count.toInt.toNat)
  if config.maxPerWindow.toInt.toNat ≤ count then return .rateLimited
  let id ← DbM.freshId
  if ← RookeryDb.postsRef.insert { author := n, id, body, posted_s := at_s } then
    RookeryDb.windowsRef.upsert_ { name := n, start_s, count := Int64.ofNat (count + 1) }
    return .posted id
  else
    DbM.abort .idCollision

def deleteTxn (n : String) (postId : Int64) : TxnM RookeryDb RookeryError ActReply := do
  if ← RookeryDb.postsRef.delete (n, postId) then return .deleted
  else return .notYours

def followTxn (n whom : String) : TxnM RookeryDb RookeryError ActReply := do
  if whom = n then return .followed
  let (((me?, target?), existing?), current) ← DbM.liftQuery
    (DbM.both
      (DbM.both (DbM.both (RookeryDb.membersRef.get n) (RookeryDb.membersRef.get whom))
        (RookeryDb.followsRef.get (n, whom)))
      (RookeryDb.followsRef.scanWhere (follows.col.follower.eq n) .pk maxFollowed))
  if existing?.isSome then return .followed
  if me?.isNone || target?.isNone then return .noSuchAccount
  if current.length ≥ maxFollowed then return .followLimit
  RookeryDb.followsRef.insert_ { follower := n, followee := whom }
  return .followed

def unfollowTxn (n whom : String) : TxnM RookeryDb RookeryError ActReply := do
  RookeryDb.followsRef.delete_ (n, whom)
  return .unfollowed

def actTxn (at_s : Int64) (n : String) : Action → TxnM RookeryDb RookeryError ActReply
  | .post body => postTxn config at_s n body.val
  | .delete postId => deleteTxn n postId
  | .follow whom => followTxn n whom.val
  | .unfollow whom => unfollowTxn n whom.val

def webActTxn (at_s : Int64) (n : String) (sid : Int64) (op : Action) :
    TxnM RookeryDb RookeryError (Option ActReply) := do
  if ← sessionTxn config at_s n sid then
    return some (← actTxn config at_s n op)
  else
    return none

/-- The same `(n, seq)` and action again is answered as recorded and writes nothing; another
action under that `seq` aborts `.reusedSeq`. -/
def apiChangeTxn (at_s : Int64) (n : String) (m : Member) (seq : Int64) (op : Action) :
    TxnM RookeryDb RookeryError ActReply :=
  apiKeysCodec.onceM (keyOf n seq) op.text (do
    let reply ← actTxn config at_s n op
    if m.lastSeq < seq then
      RookeryDb.apiKeysRef.delete_ (keyOf n m.lastSeq)
      RookeryDb.membersRef.replace_ { m with lastSeq := seq }
    return reply) .reusedSeq

def apiTxn (at_s : Int64) (n : String) (token seq : Int64) (op : Action) : TxnM RookeryDb RookeryError ActReply := do
  match ← bearerQuery n token with
  | none => DbM.abort .badToken
  | some m =>
    if seq < m.lastSeq then DbM.abort .staleSeq
    else apiChangeTxn config at_s n m seq op

/-! ## Commands -/

/-- What an account asks rookery to commit. -/
lanes_data inductive Op : Type → Type where
  | signUp (hash : String) (bot : Bool) : Op Unit
  | logIn (at_s : Int64) (checked : Checked) : Op LogInResult
  | logOut (at_s session : Int64) : Op Bool
  | newToken (at_s session : Int64) : Op (Option Int64)
  | web (at_s session : Int64) (action : Action) : Op (Option ActReply)
  | api (at_s token seq : Int64) (action : Action) : Op ActReply
  deriving CmdKind

structure Cmd (β : Type) where
  name : Name
  op : Op β

instance : CmdKind Cmd where
  cmdKind c := match c.op with
    | .web _ _ action => "web." ++ TagName.tagName action
    | .api _ _ _ action => "api." ++ TagName.tagName action
    | op => CmdKind.cmdKind op

def cmdHandler : CmdHandler RookeryDb RookeryError Cmd where
  run c :=
    match c.op with
    | .signUp hash bot => signUpTxn config c.name.val hash bot
    | .logIn at_s checked => logInTxn config at_s c.name.val checked
    | .logOut at_s session => logOutTxn config at_s c.name.val session
    | .newToken at_s session => newTokenTxn config at_s c.name.val session
    | .web at_s session action => webActTxn config at_s c.name.val session action
    | .api at_s token seq action => apiTxn config at_s c.name.val token seq action

/-- Everything rookery writes with: its commands, and no worker or prune task. -/
def spec : App.Spec RookeryDb RookeryError Cmd where
  handler := cmdHandler config

/-! ## Domain invariants (proved in `Proofs/Domain.lean`, checked part by part as `invariants`) -/

/-- A rate-limit window holds at most `maxPerWindow` posts. -/
def Window.Within (w : Window) : Prop := w.count.toInt ≤ config.maxPerWindow.toInt

instance : DecidablePred (Window.Within config) :=
  fun _ => inferInstanceAs (Decidable (_ ≤ _))

/-- No rate-limit window holds more than `maxPerWindow` posts. -/
def WindowsWithin (db : RookeryDb) : Prop :=
  ∀ k w, db.windows.get k = some w → Window.Within config w

/-- No account holds more than `maxFailures` failed log-ins, and reaching the limit sets `locked`. -/
def FailuresBounded (db : RookeryDb) : Prop :=
  ∀ u r, db.failures.get u = some r → Auth.Attempts.Bounded config.maxFailures.toInt.toNat r.attempts

/-- Every post's author exists in `members`. -/
def PostsForeignKey (db : RookeryDb) : Prop :=
  ∀ k p, db.posts.get k = some p → (db.members.get p.author).isSome = true

/-- Both follower and followee of every follow edge exist in `members`. -/
def FollowsForeignKey (db : RookeryDb) : Prop :=
  ∀ k f, db.follows.get k = some f →
    (db.members.get f.follower).isSome = true ∧ (db.members.get f.followee).isSome = true

/-- Every member row is stored under its own `name`. -/
def MembersKeyed (db : RookeryDb) : Prop :=
  ∀ k m, db.members.get k = some m → m.name = k

/-- Every session row is stored under its own `id`. -/
def SessionsKeyed (db : RookeryDb) : Prop :=
  ∀ k s, db.sessions.get k = some s → s.id = k

/-- Combined rate-limit and failed-login bounds. -/
def Bounded (db : RookeryDb) : Prop :=
  WindowsWithin config db ∧ FailuresBounded config db

/-- Full domain invariant: bounds, `posts` and `follows` foreign keys, and keyed `members` and `sessions`. -/
def Valid (db : RookeryDb) : Prop :=
  Bounded config db ∧ PostsForeignKey db ∧ FollowsForeignKey db ∧ MembersKeyed db ∧ SessionsKeyed db

instance : DecidablePred MembersKeyed := fun db =>
  decidable_of_iff (db.members.EveryEntry fun k m => m.name = k)
    (TableMap.everyEntry_iff_get (fun k (m : Member) => m.name = k) db.members)

instance : DecidablePred SessionsKeyed := fun db =>
  decidable_of_iff (db.sessions.EveryEntry fun k s => s.id = k)
    (TableMap.everyEntry_iff_get (fun k (s : Auth.Rows.SessionRow) => s.id = k) db.sessions)

instance : DecidablePred (WindowsWithin config) := fun db =>
  decidable_of_iff (db.windows.Every (Window.Within config))
    (TableMap.every_iff_get (Window.Within config) db.windows)

instance : DecidablePred (FailuresBounded config) := fun db =>
  have : DecidablePred (fun r : Auth.Rows.AttemptsRow =>
      Auth.Attempts.Bounded config.maxFailures.toInt.toNat r.attempts) :=
    fun _ => inferInstanceAs (Decidable (_ ∧ _))
  decidable_of_iff
    (db.failures.Every fun r => Auth.Attempts.Bounded config.maxFailures.toInt.toNat r.attempts)
    (TableMap.every_iff_get (fun r => Auth.Attempts.Bounded config.maxFailures.toInt.toNat r.attempts) db.failures)

instance : DecidablePred PostsForeignKey := fun db =>
  decidable_of_iff (db.posts.Every fun p => (db.members.get p.author).isSome = true)
    (TableMap.every_iff_get (fun p => (db.members.get p.author).isSome = true) db.posts)

instance : DecidablePred FollowsForeignKey := fun db =>
  decidable_of_iff
    (db.follows.Every fun f =>
      (db.members.get f.follower).isSome = true ∧ (db.members.get f.followee).isSome = true)
    (TableMap.every_iff_get (fun f =>
      (db.members.get f.follower).isSome = true ∧ (db.members.get f.followee).isSome = true) db.follows)

instance : DecidablePred (Bounded config) :=
  fun _ => inferInstanceAs (Decidable (_ ∧ _))

instance : DecidablePred (Valid config) :=
  fun _ => inferInstanceAs (Decidable (_ ∧ _))

def invariants : List (Invariant RookeryDb) :=
  [ { name := "no window holds more than maxPerWindow posts", holds := WindowsWithin config },
    { name := "no account has more than maxFailures failed log-ins", holds := FailuresBounded config },
    { name := "every post's author exists in members", holds := PostsForeignKey },
    { name := "both endpoints of every follow exist in members", holds := FollowsForeignKey },
    { name := "every member is stored under its own name", holds := MembersKeyed },
    { name := "every session is stored under its own id", holds := SessionsKeyed } ]

end Rookery
