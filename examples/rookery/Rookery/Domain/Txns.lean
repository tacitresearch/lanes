import Rookery.Domain.Queries

/-! Pure `TxnM` transactions: sign-up, sessions, log-in and log-out, tokens, posts and follows. -/

namespace Rookery

open Lanes Lanes.Db Lanes.Db.DbM

variable (config : Config)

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
  if !(← Auth.Rows.Sessions.create RookeryDb.sessionsRef id n at_s) then
    DbM.abort .idCollision
  let open_ ← Auth.Rows.Sessions.ofUser RookeryDb.sessionsRef n (config.maxSessions + 1)
  let oldest := open_.mergeSort fun a b => older (a.started_s, a.id) (b.started_s, b.id)
  (oldest.take (open_.length - config.maxSessions)).forM fun s =>
    Auth.Rows.Sessions.close RookeryDb.sessionsRef s.id
  return id

/-- Aborts `.staleHash` unless the stored hash is the one the password was checked against. -/
def memberWithTxn (n : String) (stored : Option String) : TxnM RookeryDb RookeryError (Option Member) := do
  let found ← RookeryDb.membersRef.get n
  if found.map (·.hash) = stored then return found else DbM.abort .staleHash

def logInTxn (at_s : Int64) (n : String) (checked : Checked) : TxnM RookeryDb RookeryError LogInResult := do
  match ← memberWithTxn n checked.stored with
  | none => return .refused
  | some m =>
    if ← Auth.Rows.Failures.locked config.failures RookeryDb.failuresRef n at_s then
      DbM.abort .locked
    match checked with
    | .wrong _ =>
      let _ ← Auth.Rows.Failures.failed config.failures RookeryDb.failuresRef n at_s
      return .refused
    | .right _ rehash =>
      Auth.Rows.Failures.succeeded config.failures RookeryDb.failuresRef n at_s
      if let some hash := rehash then
        RookeryDb.membersRef.replace_ { m with hash }
      let sid ← openSessionTxn config at_s n
      return .loggedIn sid at_s

def sessionTxn (at_s : Int64) (n : String) (sid : Int64) : TxnM RookeryDb RookeryError Bool := do
  match ← RookeryDb.sessionsRef.get sid with
  | some r =>
    if r.user = n then
      return (← Auth.Rows.Sessions.accepts config.sessions RookeryDb.sessionsRef sid at_s) == some n
    else
      return false
  | none => return false

def logOutTxn (at_s : Int64) (n : String) (sid : Int64) : TxnM RookeryDb RookeryError Bool := do
  if ← sessionTxn config at_s n sid then
    Auth.Rows.Sessions.close RookeryDb.sessionsRef sid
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
  apiKeysCodec.once (keyOf n seq) op.text (do
    let reply ← actTxn config at_s n op
    if m.lastSeq < seq then
      RookeryDb.apiKeysRef.delete_ (keyOf n m.lastSeq)
      RookeryDb.membersRef.replace_ { m with lastSeq := seq }
    return reply) .reusedSeq

def apiTxn (at_s : Int64) (n : String) (token seq : Int64) (op : Action) : TxnM RookeryDb RookeryError ActReply := do
  match ← bearerQuery (E := RookeryError) n token with
  | none => DbM.abort .badToken
  | some m =>
    if seq < m.lastSeq then DbM.abort .staleSeq
    else apiChangeTxn config at_s n m seq op

end Rookery
