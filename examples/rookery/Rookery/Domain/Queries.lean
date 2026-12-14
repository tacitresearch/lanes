import Rookery.Domain.Types

/-! Pure `QueryM` queries: hashes, members by token, posts and timelines. -/

namespace Rookery

open Lanes Lanes.Db Lanes.Db.DbM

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

/-- Whether `n` has an account, and its posts: what a profile shows. Of the member's row it reads
only that it is there, so nothing of its hash, token or API counter reaches a profile. -/
def profileQuery (n : String) (cursor? : Option TimelineCursor := none) :
    QueryM RookeryDb RookeryError (Bool × List Post) :=
  DbM.both (RookeryDb.membersRef.contains n) (postsOf config n cursor?)

/-- `viewer`'s follow row of `n`, if they follow `n`; none when no one is logged in. -/
def followsQuery (viewer : Option String) (n : String) : QueryM RookeryDb RookeryError (Option Follow) :=
  match viewer with
  | none => return none
  | some v => RookeryDb.followsRef.get (v, n)

/-- Reads the session with `holder`, which leaves its row as it was. -/
def watchTimelineQuery (at_s : Int64) (n : String) (sid : Int64)
    (cursor? : Option TimelineCursor := none) : QueryM RookeryDb RookeryError (Option (List Post)) := do
  if (← Auth.Rows.Sessions.holder config.sessions RookeryDb.sessionsRef sid at_s) == some n then
    return some (← timelineQuery config n cursor?)
  else
    return none

def apiTimelineQuery (n : String) (token : Int64)
    (cursor? : Option TimelineCursor := none) : QueryM RookeryDb RookeryError (List Post) := do
  match ← bearerQuery n token with
  | none => DbM.abort .badToken
  | some _ => timelineQuery config n cursor?

end Rookery
