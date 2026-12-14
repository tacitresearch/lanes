import Rookery.Domain.Types

/-! # Rookery's reads (`QueryM`): a stored hash, a member by token, posts and timelines. None
aborts, so each is read at `Empty` (`HandlerM.total`). -/

namespace Rookery

open Lanes Lanes.Db Lanes.Db.DbM

variable (config : Config)

/-- The order feeds show posts in: newest first, then by number. -/
def postOrder : OrderBy posts :=
  posts.col.posted_s.desc ++ posts.col.id.desc

/-- The password hash stored for `n`, if `n` has an account. -/
def storedHashQuery (n : Name) : QueryM RookeryDb Empty (Option PasswordHash) := do
  return (← RookeryDb.membersRef.get n).map (·.hash)

/-- `n`'s row while `token` is the generation of its current API token. -/
def bearerQuery {E : Type} (n : Name) (token : Generation) : QueryM RookeryDb E (Option Member) := do
  return (← RookeryDb.membersRef.get n).filter (·.token == some token)

/-- The keyset a feed's page after `c` starts below, in `postOrder`. -/
def TimelineCursor.keyset (c : TimelineCursor) : KeysetCursor posts :=
  KeysetCursor.of2 posts.col.posted_s c.before_s posts.col.id c.before_id .desc

/-- A page of `n`'s posts, newest first, after `cursor?`. -/
def postsOf (n : Name) (cursor? : Option TimelineCursor := none) :
    QueryM RookeryDb Empty (List Post) :=
  RookeryDb.postsRef.scanKeyset (posts.col.author.eq n) postOrder (cursor?.map (·.keyset))
    config.timelineMax

/-- A page of `n`'s timeline, newest first, after `cursor?`: the posts of `n` and of whom `n`
follows. -/
def timelineQuery (n : Name) (cursor? : Option TimelineCursor := none) :
    QueryM RookeryDb Empty (List Post) := do
  let following ← RookeryDb.followsRef.scanWhere (follows.col.follower.eq n) .pk maxFollowed
  let authors := n :: following.map (·.followee)
  RookeryDb.postsRef.scanKeyset (posts.col.author.anyOf authors) postOrder (cursor?.map (·.keyset))
    config.timelineMax

/-- What `n`'s profile shows: whether `n` has an account, and its posts. Of the member's row it
reads only that it is there, so nothing of its hash, token or API counter reaches a profile. -/
def profileQuery (n : Name) (cursor? : Option TimelineCursor := none) :
    QueryM RookeryDb Empty Profile :=
  (fun (found, posts) => if found then .found posts else .noAccount) <$>
    DbM.both (RookeryDb.membersRef.contains n) (postsOf config n cursor?)

/-- `viewer`'s follow row of `n`, if they follow `n`; none when no one is logged in. -/
def followsQuery (viewer : Option Name) (n : Name) : QueryM RookeryDb Empty (Option Follow) :=
  match viewer with
  | none => return none
  | some v => RookeryDb.followsRef.get (v, n)

/-- The timeline of `n`, while session `sid` is `n`'s open, live session at `at_s`. It reads the
session with `holder`, which leaves its row as it was, so the live page that asks it writes
nothing, and a page open when its session is logged out shows the timeline no more. -/
def watchTimelineQuery (at_s : Int64) (n : Name) (sid : SessionId)
    (cursor? : Option TimelineCursor := none) : QueryM RookeryDb Empty (Under (List Post)) := do
  if (← Auth.Rows.Sessions.holder config.sessions RookeryDb.sessionsRef sid.val at_s) == some n.val then
    return .open (← timelineQuery config n cursor?)
  else
    return .noSession

end Rookery
