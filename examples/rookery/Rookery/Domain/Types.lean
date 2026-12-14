import Rookery.Config
import Rookery.Schema

/-! # Rookery's commands' vocabulary: the actions an account asks for, what each command answers,
the aborts that roll one back, and the rate-limit window's step -/

namespace Rookery

open Lanes Lanes.Db Lanes.Db.DbM

/-- The number a bot gives each change it makes through the API, never negative: a change
numbered below the account's last is stale, and one numbered as the last is a retry. -/
abbrev Seq := { n : Int64 // 0 ≤ n }

/-- The idempotency key of `n`'s API change numbered `seq`. -/
def keyOf (n : Name) (seq : Int64) : String :=
  n.val ++ "/" ++ toString seq.toInt

/-- The most accounts one follows. A timeline reads its author and theirs in one
`Column.anyOf`, which takes at most `Sql.Scan.in_max` (512) values: this leaves one for the
author. -/
def maxFollowed : Nat := Sql.Scan.in_max - 1

/-! ## What a command answers -/

/-- Why a transaction was rolled back, with nothing it wrote kept. A command answers every
outcome a member caused as a result; these are left. -/
inductive RookeryError where
  /-- A log-in's stored hash changed after its password was checked against it (`logInTxn`). -/
  | staleHash
  /-- A drawn id is held already (`DbM.freshId`): the store's sequence is not proved to draw
  only free ones (`TRUST.md`). -/
  | idCollision
  /-- An API change's `seq` was used for another change (`IdempotencyKeys.once`). -/
  | reusedSeq
  deriving DecidableEq, Repr, Hashable

/-- Whether a retry may pass where this abort failed: the hash or the id it met may have moved
on. A `seq` used before is used for good. -/
def RookeryError.transient : RookeryError → Bool
  | .staleHash | .idCollision => true
  | .reusedSeq => false

/-- What a sign-up answers. -/
inductive SignUpReply where
  | signedUp
  | nameTaken
  /-- Rookery holds `Config.maxAccounts` accounts already. -/
  | full
  deriving DecidableEq, Repr, Hashable

/-- What the password check found (`Web.check`), with the hash it was checked against, so that a
log-in commits only while that hash is the stored one. -/
lanes_data inductive Checked where
  | wrong (stored : Option PasswordHash)
  /-- Right; `rehash` is the password's hash at the deployment's cost, when the stored one is at
  another. -/
  | right (stored : PasswordHash) (rehash : Option PasswordHash)
  deriving DecidableEq, Repr, Hashable

/-- The hash the check was against: none when no account was found. -/
def Checked.stored : Checked → Option PasswordHash
  | .wrong stored => stored
  | .right stored _ => some stored

/-- What a log-in answers. -/
inductive LogInResult where
  /-- A session opened, numbered `session`, at `at_s`. -/
  | loggedIn (session : Int64) (at_s : Int64) (kind : Kind)
  | wrong
  /-- Too many wrong passwords in a row: refused until the lock lifts. -/
  | locked
  deriving DecidableEq, Repr, Hashable

/-- What a command made under a browser's session answers: `a`, or that the session is not open,
having been logged out, closed past `Config.maxSessions`, or idle or old past its limit. -/
inductive Under (α : Type) where
  | open (a : α)
  | noSession
  deriving DecidableEq, Repr

/-- What asking for a new API token answers. -/
inductive TokenReply where
  /-- The token's generation: every earlier one is ended. -/
  | made (generation : Int64)
  /-- A person's account takes no token: only a bot's does. -/
  | notBot
  /-- The session's account is not stored. No command removes an account, so an open session's
  is always there; this answers the case rather than leaving it to a catch-all. -/
  | noSuchAccount
  deriving DecidableEq, Repr

/-- Where a page of a feed starts: below the post at `before_s` numbered `before_id`, the last of
the page before, in the order feeds show posts (`postOrder`). -/
lanes_data structure TimelineCursor where
  before_s : Int64
  before_id : Int64
  deriving DecidableEq, Repr, Hashable, ToJson, FromJson

/-- What an account does, from the browser or the API. -/
lanes_data inductive Action where
  | post (body : Body)
  | delete (post : Int64)
  | follow (whom : Name)
  | unfollow (whom : Name)
  deriving DecidableEq, Repr, Hashable, TagName, Sample

/-- An action as its idempotency key's fingerprint: two actions under one `seq` are the same
change exactly when their texts are equal. -/
def Action.text : Action → String
  | .post body => "post " ++ body.val
  | .delete id => "delete " ++ toString id.toInt
  | .follow whom => "follow " ++ whom.val
  | .unfollow whom => "unfollow " ++ whom.val

/-- What an action answers. -/
lanes_data inductive ActReply where
  | posted (post : Int64)
  /-- The account's window holds `Config.maxPerWindow` posts already. -/
  | rateLimited
  | deleted
  /-- The account has no post with that number. -/
  | notYours
  | followed
  /-- The account follows `maxFollowed` accounts already. -/
  | followLimit
  /-- An account follows itself already: its timeline holds its own posts. -/
  | ownAccount
  | unfollowed
  | noSuchAccount
  deriving DecidableEq, Repr, Hashable, ToJson, FromJson

/-- What an API change answers: the action's reply, or why the bot's call is not acted on. -/
inductive ApiReply where
  | replied (reply : ActReply)
  /-- The token is not the account's current one: a newer one ended it. -/
  | badToken
  /-- A change with a later `seq` was acted on already. -/
  | staleSeq
  deriving DecidableEq, Repr

/-- The API's idempotency keys, each holding the reply it was first answered with. -/
def apiKeysCodec : IdempotencyKeys RookeryDb ActReply :=
  { ref := RookeryDb.apiKeysRef
    payload := Jobs.Payload.json }

@[simp] theorem apiKeysCodec_ref : apiKeysCodec.ref = RookeryDb.apiKeysRef := rfl

/-! ## The rate limit -/

/-- Where an account's window stands at `at_s`, before a post: its start and the posts counted
in it. The stored window `w?` runs `Config.window_s` from its start; one that has run out, or
none stored, is a new one from `at_s`, with none counted. -/
def Window.now (config : Config) (at_s : Int64) : Option Window → Int64 × Nat
  | some w =>
    if w.start_s.toInt + config.window_s ≤ at_s.toInt then (at_s, 0)
    else (w.start_s, w.count.toInt.toNat)
  | none => (at_s, 0)

/-- `n`'s window once a post at `at_s` is counted in it, or `none` when it holds
`Config.maxPerWindow` posts already. The post transaction and its proofs both read the limit
here. -/
def Window.step (config : Config) (n : Name) (at_s : Int64) (w? : Option Window) : Option Window :=
  let c := Window.now config at_s w?
  if config.maxPerWindow.toInt.toNat ≤ c.2 then none
  else some { name := n, start_s := c.1, count := Int64.ofNat (c.2 + 1) }

end Rookery
