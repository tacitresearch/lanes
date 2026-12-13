import Rookery.Schema

/-! Rookery's configuration, typed errors, the actions an account asks for, and the replies. -/

namespace Rookery

open Lanes Lanes.Db Lanes.Db.DbM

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

-- Leaves one slot for the viewer in `Column.anyOf`'s `Sql.Scan.in_max` (512) author filter.
def maxFollowed : Nat := Sql.Scan.in_max - 1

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

def apiKeysCodec : IdempotencyKeys RookeryDb ActReply :=
  { ref := RookeryDb.apiKeysRef
    payload := Jobs.Payload.json }

@[simp] theorem apiKeysCodec_ref : apiKeysCodec.ref = RookeryDb.apiKeysRef := rfl

end Rookery
