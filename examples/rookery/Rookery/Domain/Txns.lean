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
  RookeryDb.membersRef.insert_ { name := n, hash, kind, token := none, lastSeq := ⟨0, by decide⟩ }
  return .signedUp

/-- Whether session `a` is no newer than `b`: by when it started, then by number. -/
def older (a b : Auth.Rows.SessionRow) : Bool :=
  a.started_s.toInt < b.started_s.toInt || (a.started_s == b.started_s && a.id.toInt ≤ b.id.toInt)

/-- Open a session for `n` at `at_s` under a drawn id. Past `maxSessions`, the account's oldest
sessions are closed, so that a member logging in on one more device never finds every session
taken. -/
def openSessionTxn (at_s : Int64) (n : Name) : TxnM RookeryDb RookeryError SessionId := do
  let id ← DbM.freshId
  if !(← Auth.Rows.Sessions.create RookeryDb.sessionsRef id n.val at_s) then
    DbM.abort (.retry .idCollision)
  let open_ ← Auth.Rows.Sessions.ofUser RookeryDb.sessionsRef n.val (config.maxSessions + 1)
  let oldest := open_.mergeSort older
  (oldest.take (open_.length - config.maxSessions)).forM fun s =>
    Auth.Rows.Sessions.close RookeryDb.sessionsRef s.id
  return ⟨id⟩

/-- Aborts `.staleHash` unless the stored hash is the one the password was checked against. -/
def memberWithTxn (n : Name) (stored : Option PasswordHash) :
    TxnM RookeryDb RookeryError (Option Member) := do
  let found ← RookeryDb.membersRef.get n
  if found.map (·.hash) = stored then return found else DbM.abort (.retry .staleHash)

/-- Log `n` in from `visitor` with what the password check found: a session when it was right,
the visitor is not locked out, and the hash it was checked against is still the stored one. A
wrong password, or a name with no account, is counted against the visitor in its window
(`FailedLogIns.step`); a right one counts nothing and clears nothing, so that a visitor cannot
reset its count by logging in to an account of its own. A visitor with no row is refused while
the table holds `maxVisitors` rows, before its password is used. -/
def logInTxn (at_s : Int64) (n : Name) (visitor : Visitor) (checked : Checked) :
    TxnM RookeryDb RookeryError LogInResult := do
  let found ← memberWithTxn n checked.stored
  let (row, rows) ← DbM.liftQuery
    (DbM.both (RookeryDb.failuresRef.get visitor.key) (RookeryDb.failuresRef.countWhere .true_))
  if FailedLogIns.locked config at_s row then return .refused .locked
  if row.isNone && config.maxVisitors ≤ rows then return .refused .busy
  match found, checked with
  | some m, .right _ rehash =>
    if let some hash := rehash then
      RookeryDb.membersRef.replace_ { m with hash }
    let sid ← openSessionTxn config at_s n
    return .loggedIn { session := sid, at_s, kind := m.kind }
  | _, _ =>
    RookeryDb.failuresRef.upsert_ (FailedLogIns.step config visitor.key at_s row)
    return .refused .wrong

/-- Remove the failed log-ins of every window begun before `cutoff_ms`: with the cutoff
`Config.lockout_s` before now, as `writes` prunes, each such window has run out and counts
nothing (`FailedLogIns.now`), so the table holds the visitors of the windows running. -/
def pruneFailures (cutoff_ms : Int64) : TxnM RookeryDb RookeryError Nat :=
  RookeryDb.failuresRef.deleteWhereCount (failures.col.start_s.lt (cutoff_ms / 1000))

/-- Whether session `sid` is `n`'s and open at `at_s`, its time of use written
(`Sessions.accepts`). -/
def sessionTxn (at_s : Int64) (n : Name) (sid : SessionId) : TxnM RookeryDb RookeryError Bool := do
  match ← RookeryDb.sessionsRef.get sid.val with
  | some r =>
    -- Checked before `accepts`, which would write another account's row.
    if r.user = n.val then
      return (← Auth.Rows.Sessions.accepts config.sessions RookeryDb.sessionsRef sid.val at_s).isSome
    else
      return false
  | none => return false

/-- `k`, made under `n`'s session `sid` while it is open at `at_s`; nothing else when it is not. -/
def withSession {α : Type} (at_s : Int64) (n : Name) (sid : SessionId)
    (k : TxnM RookeryDb RookeryError α) : TxnM RookeryDb RookeryError (Under α) := do
  if ← sessionTxn config at_s n sid then return .open (← k)
  else return .noSession

/-- Close `n`'s session `sid`, so that its cookie lets no one in on any route. -/
def logOutTxn (at_s : Int64) (n : Name) (sid : SessionId) : TxnM RookeryDb RookeryError (Under Unit) :=
  withSession config at_s n sid (Auth.Rows.Sessions.close RookeryDb.sessionsRef sid.val)

/-- A new API token for `n`'s bot: the next generation, which ends every earlier one. A
person's account takes none. -/
def newTokenTxn (at_s : Int64) (n : Name) (sid : SessionId) :
    TxnM RookeryDb RookeryError (Under TokenReply) :=
  withSession config at_s n sid do
    match ← RookeryDb.membersRef.get n with
    | some m =>
      match m.kind with
      | .bot =>
        let next := (m.token.map Generation.next).getD .first
        RookeryDb.membersRef.replace_ { m with token := some next }
        return .made next
      | .person => return .notBot
    | none => return .noSuchAccount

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
      DbM.abort (.retry .idCollision)

/-- Delete `n`'s post `postId`; a post of another's is not `n`'s to delete. -/
def deleteTxn (n : Name) (postId : PostId) : TxnM RookeryDb RookeryError ActReply := do
  if ← RookeryDb.postsRef.delete (n, postId.val) then return .deleted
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
def webActTxn (at_s : Int64) (n : Name) (sid : SessionId) (op : Action) :
    TxnM RookeryDb RookeryError (Under ActReply) :=
  withSession config at_s n sid (actTxn config at_s n op)

/-- The same `(n, seq)` and action again is answered as recorded and writes nothing; another
action under that `seq` aborts `.reusedSeq`. -/
def apiChangeTxn (at_s : Int64) (n : Name) (m : Member) (seq : Seq) (op : Action) :
    TxnM RookeryDb RookeryError ActReply :=
  apiKeysCodec.once (keyOf n seq) op.text (do
    let reply ← actTxn config at_s n op
    if m.lastSeq.val < seq.val then
      RookeryDb.apiKeysRef.delete_ (keyOf n m.lastSeq)
      RookeryDb.membersRef.replace_ { m with lastSeq := seq }
    return reply) .reusedSeq

/-- A bot's action, numbered `seq`, under its token's generation `token`. The router's scheme let
the token in before the transaction began (`Web.apiAuth`); it is read again here, in the
transaction that acts, so that a token ended in between acts on nothing. -/
def apiTxn (at_s : Int64) (n : Name) (token : Generation) (seq : Seq) (op : Action) :
    TxnM RookeryDb RookeryError ApiReply := do
  match ← bearerQuery (E := RookeryError) n token with
  | none => return .badToken
  | some m =>
    if seq.val < m.lastSeq.val then return .staleSeq
    else return .replied (← apiChangeTxn config at_s n m seq op)

end Rookery
