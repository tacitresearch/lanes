import Rookery.Config
import Rookery.Schema

/-! # Rookery's commands' vocabulary: the actions an account asks for, what each command answers,
the aborts that roll one back, and the rate-limit window's step -/

namespace Rookery

open Lanes Lanes.Db Lanes.Db.DbM

/-- The idempotency key of `n`'s API change numbered `seq`. -/
def keyOf (n : Name) (seq : Seq) : String :=
  n.val ++ "/" ++ toString seq.val.toInt

/-- The most accounts one follows. A timeline reads its author and theirs in one
`Column.anyOf`, which takes at most `Sql.Scan.in_max` (512) values: this leaves one for the
author. -/
def maxFollowed : Nat := Sql.Scan.in_max - 1

/-! ## What a command answers -/

/-- Why a transaction met a row that another had changed or taken: the same request again may
pass, as the hash or the id it met may have moved on. -/
inductive Retry where
  /-- A log-in's stored hash changed after its password was checked against it (`logInTxn`). -/
  | staleHash
  /-- A drawn id is held already (`DbM.freshId`): the store's sequence is not proved to draw
  only free ones (`TRUST.md`). -/
  | idCollision
  deriving DecidableEq, Repr, Hashable

/-- Why a transaction was rolled back, with nothing it wrote kept. A command answers every
outcome a member caused as a result; these are left. -/
inductive RookeryError where
  /-- Another request got there first, and a retry may pass: answered as a store fault (`503`). -/
  | retry (why : Retry)
  /-- An API change's `seq` was used for another change (`IdempotencyKeys.once`): used for good. -/
  | reusedSeq
  deriving DecidableEq, Repr, Hashable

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

/-- Who is logging in, as the lockout counts them. A visitor is locked, not an account, so no one
can lock a member out by guessing at their name, which every profile shows. From the client's
address as the router resolves it behind its trusted proxies (`Http.Ctx.client`): an IPv4
address, or an IPv6 one by its `/64`, the least a host is given, so that a client cannot dodge
the count by the addresses of its own network. With no address known, the name logged in as is
counted, so that such visitors do not share one count and lock each other out. -/
inductive Visitor where
  | v4 (addr : Fin (2 ^ 32))
  | v6 (net : Fin (2 ^ 64))
  | name (n : Name)
  deriving DecidableEq, Repr

/-- The visitor at `addr`: an IPv4-mapped IPv6 address (`::ffff:a.b.c.d`) is its IPv4 address. -/
def Visitor.ofAddr : Ip.Addr → Visitor
  | .v4 a => .v4 a
  | .v6 a =>
    if a.val / 2 ^ 32 = 0xffff then .v4 ⟨a.val % 2 ^ 32, Nat.mod_lt _ (by decide)⟩
    else .v6 ⟨a.val / 2 ^ 64, Nat.div_lt_of_lt_mul (by simp)⟩

/-- The visitor's row in the failures table: its address (`/64` after a network), or `@` and the
name, which no address prints as. -/
def Visitor.key : Visitor → String
  | .v4 a => Ip.print (.v4 a)
  | .v6 net => Ip.print (.v6 ⟨net.val * 2 ^ 64, by have := net.isLt; omega⟩) ++ "/64"
  | .name n => "@" ++ n.val

/-- Why a log-in opened no session. -/
inductive LogInRefusal where
  | wrong
  /-- Too many failed log-ins from this visitor in its window: refused until the window ends. -/
  | locked
  /-- The failures table holds `Config.maxVisitors` visitors, and none is this one. -/
  | busy
  deriving DecidableEq, Repr, Hashable

/-- A session a log-in opened: its number, when, and the account's kind. -/
structure Opened where
  session : SessionId
  at_s : Int64
  kind : Kind
  deriving DecidableEq, Repr, Hashable

/-- What a log-in answers. -/
inductive LogInResult where
  | loggedIn (opened : Opened)
  | refused (why : LogInRefusal)
  deriving DecidableEq, Repr, Hashable

/-- What a profile shows: no account, or the account's posts. -/
inductive Profile where
  | noAccount
  | found (posts : List Post)
  deriving DecidableEq, Repr

/-- What a command made under a browser's session answers: `a`, or that the session is not open,
having been logged out, closed past `Config.maxSessions`, or idle or old past its limit. -/
inductive Under (α : Type) where
  | open (a : α)
  | noSession
  deriving DecidableEq, Repr

/-- What asking for a new API token answers. -/
inductive TokenReply where
  /-- The token's generation: every earlier one is ended. -/
  | made (generation : Generation)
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
  | delete (post : PostId)
  | follow (whom : Name)
  | unfollow (whom : Name)
  deriving DecidableEq, Repr, Hashable, TagName, Sample

/-- An action as its idempotency key's fingerprint: two actions under one `seq` are the same
change exactly when their texts are equal. -/
def Action.text : Action → String
  | .post body => "post " ++ body.val
  | .delete id => "delete " ++ toString id.val.toInt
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

/-- The API's idempotency keys are the `api_keys` table. -/
@[simp] theorem apiKeysCodec_ref : apiKeysCodec.ref = RookeryDb.apiKeysRef := rfl

/-! ## The rate limit -/

/-- Where a window stands: when it started, and what is counted in it, the posts of an account's
or the failed log-ins of a visitor's. -/
structure Window.Now where
  start_s : Int64
  counted : Nat

/-- Where an account's window stands at `at_s`. The stored window `w?` runs `Config.window_s` from
its start; one that has run out, or none stored, is a new one from `at_s`, with none counted. -/
def Window.now (config : Config) (at_s : Int64) : Option Window → Window.Now
  | some w =>
    if w.start_s.toInt + config.window_s ≤ at_s.toInt then { start_s := at_s, counted := 0 }
    else { start_s := w.start_s, counted := w.count.toInt.toNat }
  | none => { start_s := at_s, counted := 0 }

/-- `n`'s window once a post at `at_s` is counted in it, or `none` when it holds
`Config.maxPerWindow` posts already. The post transaction and its proofs both read the limit
here. -/
def Window.step (config : Config) (n : Name) (at_s : Int64) (w? : Option Window) : Option Window :=
  let c := Window.now config at_s w?
  if config.maxPerWindow.toInt.toNat ≤ c.counted then none
  else some { name := n, start_s := c.start_s, count := Int64.ofNat (c.counted + 1) }

/-! ## The lockout -/

/-- Where a visitor's window of failed log-ins stands at `at_s`: the stored one `r?` runs
`Config.lockout_s` from its first failure; one that has run out, or none stored, is a new one
from `at_s`, with none counted. -/
def FailedLogIns.now (config : Config) (at_s : Int64) : Option FailedLogIns → Window.Now
  | some r =>
    if r.start_s.toInt + config.lockout_s ≤ at_s.toInt then { start_s := at_s, counted := 0 }
    else { start_s := r.start_s, counted := r.count.toInt.toNat }
  | none => { start_s := at_s, counted := 0 }

/-- Whether the visitor is locked out at `at_s`: its window holds `Config.maxFailures` failures. -/
def FailedLogIns.locked (config : Config) (at_s : Int64) (r? : Option FailedLogIns) : Bool :=
  config.maxFailures.toInt.toNat ≤ (FailedLogIns.now config at_s r?).counted

/-- The visitor `key`'s row once a failed log-in at `at_s` is counted in its window. The log-in
transaction counts one only while the visitor is not locked out, and its proofs read the bound
here. -/
def FailedLogIns.step (config : Config) (key : String) (at_s : Int64) (r? : Option FailedLogIns) :
    FailedLogIns :=
  let w := FailedLogIns.now config at_s r?
  { visitor := key, start_s := w.start_s, count := Int64.ofNat (w.counted + 1) }

end Rookery
