import Rookery.Domain.Queries

/-! # Rookery's transactions (`TxnM`): sign-up, sessions, log-in and log-out, tokens, posts and
follows. Each takes the time it is made at (`at_s`) from the request, so that the proofs say
what a transaction commits at every time, and the router judges a session at the time the
request arrived. -/

namespace Rookery

open Lanes Lanes.Db Lanes.Db.DbM

variable (config : Config)

/-- Make the account `n` with the password hash `hash`, unless the name is taken or rookery
holds `maxAccounts` accounts. -/
def signUpTxn (n : Name) (hash : PasswordHash) (kind : Kind) : TxnM RookeryDb RookeryError SignUpReply := do
  let (existing?, count) ← DbM.liftQuery
    (DbM.both (RookeryDb.membersRef.get n) (RookeryDb.membersRef.countWhere .true_))
  if existing?.isSome then return .nameTaken
  if config.maxAccounts ≤ count then return .full
  RookeryDb.membersRef.insert_ { name := n, hash, kind, token := none, lastSeq := 0 }
  return .signedUp

/-- Whether `a` is no newer than `b`, each a time and a number: by time, then by number. -/
def older (a b : Int64 × Int64) : Bool :=
  a.1.toInt < b.1.toInt || (a.1 == b.1 && a.2.toInt ≤ b.2.toInt)

/-- Open a session for `n` at `at_s` under a drawn id. Past `maxSessions`, the account's oldest
sessions are closed, so that a member logging in on one more device never finds every session
taken. -/
def openSessionTxn (at_s : Int64) (n : Name) : TxnM RookeryDb RookeryError Int64 := do
  let id ← DbM.freshId
  if !(← Auth.Rows.Sessions.create RookeryDb.sessionsRef id n.val at_s) then
    DbM.abort .idCollision
  let open_ ← Auth.Rows.Sessions.ofUser RookeryDb.sessionsRef n.val (config.maxSessions + 1)
  let oldest := open_.mergeSort fun a b => older (a.started_s, a.id) (b.started_s, b.id)
  (oldest.take (open_.length - config.maxSessions)).forM fun s =>
    Auth.Rows.Sessions.close RookeryDb.sessionsRef s.id
  return id

/-- Aborts `.staleHash` unless the stored hash is the one the password was checked against. -/
def memberWithTxn (n : Name) (stored : Option PasswordHash) :
    TxnM RookeryDb RookeryError (Option Member) := do
  let found ← RookeryDb.membersRef.get n
  if found.map (·.hash) = stored then return found else DbM.abort .staleHash

/-- Log `n` in with what the password check found: a session when it was right, the account is
not locked, and the hash it was checked against is still the stored one; a wrong password is
counted toward the lock. -/
def logInTxn (at_s : Int64) (n : Name) (checked : Checked) : TxnM RookeryDb RookeryError LogInResult := do
  match ← memberWithTxn n checked.stored with
  | none => return .wrong
  | some m =>
    if ← Auth.Rows.Failures.locked config.failures RookeryDb.failuresRef n.val at_s then
      return .locked
    match checked with
    | .wrong _ =>
      let _ ← Auth.Rows.Failures.failed config.failures RookeryDb.failuresRef n.val at_s
      return .wrong
    | .right _ rehash =>
      Auth.Rows.Failures.succeeded config.failures RookeryDb.failuresRef n.val at_s
      if let some hash := rehash then
        RookeryDb.membersRef.replace_ { m with hash }
      let sid ← openSessionTxn config at_s n
      return .loggedIn sid at_s m.kind

/-- Whether session `sid` is `n`'s and open at `at_s`, its time of use written
(`Sessions.accepts`). -/
def sessionTxn (at_s : Int64) (n : Name) (sid : Int64) : TxnM RookeryDb RookeryError Bool := do
  match ← RookeryDb.sessionsRef.get sid with
  | some r =>
    if r.user = n.val then
      return (← Auth.Rows.Sessions.accepts config.sessions RookeryDb.sessionsRef sid at_s) == some n.val
    else
      return false
  | none => return false

/-- `k`, made under `n`'s session `sid` while it is open at `at_s`; nothing else when it is not. -/
def withSession {α : Type} (at_s : Int64) (n : Name) (sid : Int64)
    (k : TxnM RookeryDb RookeryError α) : TxnM RookeryDb RookeryError (Under α) := do
  if ← sessionTxn config at_s n sid then return .open (← k)
  else return .noSession

/-- Close `n`'s session `sid`, so that its cookie lets no one in on any route. -/
def logOutTxn (at_s : Int64) (n : Name) (sid : Int64) : TxnM RookeryDb RookeryError (Under Unit) :=
  withSession config at_s n sid (Auth.Rows.Sessions.close RookeryDb.sessionsRef sid)

/-- A new API token for `n`'s bot: the next generation, which ends every earlier one. A
person's account takes none. -/
def newTokenTxn (at_s : Int64) (n : Name) (sid : Int64) :
    TxnM RookeryDb RookeryError (Under TokenReply) :=
  withSession config at_s n sid do
    match ← RookeryDb.membersRef.get n with
    | some m =>
      match m.kind with
      | .bot =>
        let next := (m.token.map (· + 1)).getD 1
        RookeryDb.membersRef.replace_ { m with token := some next }
        return .made next
      | .person => return .notBot
    -- An open session is of a stored account: no command removes one.
    | none => return .notBot

/-- Post `body` as `n` at `at_s` under a drawn id, counted in `n`'s window (`Window.step`). -/
def postTxn (at_s : Int64) (n : Name) (body : Body) : TxnM RookeryDb RookeryError ActReply := do
  let (member?, win?) ← DbM.liftQuery
    (DbM.both (RookeryDb.membersRef.get n) (RookeryDb.windowsRef.get n))
  if member?.isNone then return .noSuchAccount
  match Window.step config n at_s win? with
  | none => return .rateLimited
  | some w =>
    let id ← DbM.freshId
    if ← RookeryDb.postsRef.insert { author := n, id, body, posted_s := at_s } then
      RookeryDb.windowsRef.upsert_ w
      return .posted id
    else
      DbM.abort .idCollision

/-- Delete `n`'s post `postId`; a post of another's is not `n`'s to delete. -/
def deleteTxn (n : Name) (postId : Int64) : TxnM RookeryDb RookeryError ActReply := do
  if ← RookeryDb.postsRef.delete (n, postId) then return .deleted
  else return .notYours

/-- `n` follows `whom`, both accounts, under `maxFollowed`. -/
def followTxn (n whom : Name) : TxnM RookeryDb RookeryError ActReply := do
  if whom = n then return .ownAccount
  let (me?, target?, existing?, current) ← DbM.liftQuery <|
    DbM.both4
      (RookeryDb.membersRef.get n)
      (RookeryDb.membersRef.get whom)
      (RookeryDb.followsRef.get (n, whom))
      (RookeryDb.followsRef.scanWhere (follows.col.follower.eq n) .pk maxFollowed)
  if existing?.isSome then return .followed
  if me?.isNone || target?.isNone then return .noSuchAccount
  if current.length ≥ maxFollowed then return .followLimit
  RookeryDb.followsRef.insert_ { follower := n, followee := whom }
  return .followed

/-- `n` stops following `whom`. -/
def unfollowTxn (n whom : Name) : TxnM RookeryDb RookeryError ActReply := do
  RookeryDb.followsRef.delete_ (n, whom)
  return .unfollowed

/-- `n`'s action at `at_s`. -/
def actTxn (at_s : Int64) (n : Name) : Action → TxnM RookeryDb RookeryError ActReply
  | .post body => postTxn config at_s n body
  | .delete postId => deleteTxn n postId
  | .follow whom => followTxn n whom
  | .unfollow whom => unfollowTxn n whom

/-- A browser's action, under its session. -/
def webActTxn (at_s : Int64) (n : Name) (sid : Int64) (op : Action) :
    TxnM RookeryDb RookeryError (Under ActReply) :=
  withSession config at_s n sid (actTxn config at_s n op)

/-- The same `(n, seq)` and action again is answered as recorded and writes nothing; another
action under that `seq` aborts `.reusedSeq`. -/
def apiChangeTxn (at_s : Int64) (n : Name) (m : Member) (seq : Int64) (op : Action) :
    TxnM RookeryDb RookeryError ActReply :=
  apiKeysCodec.once (keyOf n seq) op.text (do
    let reply ← actTxn config at_s n op
    if m.lastSeq < seq then
      RookeryDb.apiKeysRef.delete_ (keyOf n m.lastSeq)
      RookeryDb.membersRef.replace_ { m with lastSeq := seq }
    return reply) .reusedSeq

/-- A bot's action, numbered `seq`, under its token's generation `token`, read again in the
transaction so that a token ended since the router let it in acts on nothing. -/
def apiTxn (at_s : Int64) (n : Name) (token seq : Int64) (op : Action) :
    TxnM RookeryDb RookeryError ApiReply := do
  match ← bearerQuery (E := RookeryError) n token with
  | none => return .badToken
  | some m =>
    if seq < m.lastSeq then return .staleSeq
    else return .replied (← apiChangeTxn config at_s n m seq op)

end Rookery
