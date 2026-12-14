import Rookery.Config
import Rookery.Schema

/-! Rookery's configuration, typed errors, the actions an account asks for, and the replies. -/

namespace Rookery

open Lanes Lanes.Db Lanes.Db.DbM

/-- The number a bot gives each change it makes through the API, never negative: a change
numbered below the account's last is stale, and one numbered as the last is a retry. -/
abbrev Seq := { n : Int64 // 0 ≤ n }

/-- Key of an account's API change numbered `seq`. -/
def keyOf (n : String) (seq : Int64) : String :=
  n ++ "/" ++ toString seq.toInt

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

/-- Whether a retry may pass where this abort failed: the stored hash changed under the check,
or a drawn id was taken. The others a retry meets again. -/
def RookeryError.transient : RookeryError → Bool
  | .staleHash | .idCollision => true
  | _ => false

/-- Where a page of a feed starts: below the post at `before_s` numbered `before_id`, the last of
the page before, in the order feeds show posts (`postOrder`). -/
lanes_data structure TimelineCursor where
  before_s : Int64
  before_id : Int64
  deriving DecidableEq, Repr, Hashable, ToJson, FromJson

lanes_data inductive Action where
  | post (body : Body)
  | delete (post : Int64)
  | follow (whom : Name)
  | unfollow (whom : Name)
  deriving DecidableEq, Repr, Hashable, TagName, Sample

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
