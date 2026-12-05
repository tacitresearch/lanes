import Lanes

/-!
# rookery's tables and transactions

What rookery keeps is rows of PostgreSQL: its members, their posts, who follows whom, each
member's rate-limit window, how many members there are, the API changes acted on, and, through
`Lanes/Web/Auth/Rows.lean`, the failed log-ins and the open sessions. A request is one
transaction (`handler`), pure: the store runs it at `SERIALIZABLE` and tries it again on a
conflict. A profile, a bot's timeline and the browser's live timeline only read: each is a query, named in `queries`, and the live one is a live route (`docs/LIVE.md`). The process keeps nothing, so a restart loses nothing, and several instances behind a
load balancer serve one site.

A post's id and a session's are the call's fresh id (`Handler.Ctx.id`), which the store draws
from a sequence a block at a time. So two members who post at once read and write no row in
common. An instance takes ids from several blocks in turn, and two instances' interleave, so
what is newest is said by time first: a profile and a timeline are ordered by `posted_s` and
then id, and the oldest session is the one that began first.

Every bound is in `Config`, and the transactions say what happens at it: a sign-up
past `maxAccounts` is `full`, a post past `maxPosts` kept is `tooManyPosts`, past
`maxPerWindow` in a window `rateLimited`, a follow past `maxFollows` `tooManyFollows`; a log-in
past `maxSessions` closes the oldest session.

A row of a member's is keyed by the member's name: `members` by it, `posts`, `follows` and
`windows` by it first, the failed log-ins by it, and an API change by the name and its `seq`.
Each write a request makes as `n` is to a row keyed by `n` (`Rookery.Proofs`), so no request
changes another member's rows.

Time is the request's: when the server read it (`Http.Request.arrived_ms`), in seconds. A
window is `window_s` from its first post; a lock lifts at the first log-in `lockout_s` after it
locked; a session ends `idle_s` after it was last used or `absolute_s` after it began
(`Auth.Rows.Sessions`).

An API change carries a sequence number its bot chooses. The change is acted on once for each
number (`Keys.once`): the same change again is answered as the first time, without acting,
another change with that number gets `reused`, and an older number than the last acted on gets
`stale`. Acting on a newer number forgets the older one's key, so a member has at most one.
-/

namespace Rookery

open Lanes Lanes.Db

/-- An account's name: one to twenty lowercase letters, digits and `_`, so that it is a path
segment, a cookie payload and text all at once without escaping, and has no `/`. -/
def Name.valid (s : String) : Bool :=
  0 < s.length && s.length ≤ 20 && s.toList.all fun c => c.isLower || c.isDigit || c == '_'

abbrev Name := {s : String // Name.valid s}

def Name.ofString? (s : String) : Option Name :=
  if h : Name.valid s then some ⟨s, h⟩ else none

/-- What a post may say: one to 280 characters. -/
def Body.valid (s : String) : Bool :=
  0 < s.length && s.length ≤ 280

abbrev Body := {s : String // Body.valid s}

def Body.ofString? (s : String) : Option Body :=
  if h : Body.valid s then some ⟨s, h⟩ else none

/-! ## The tables -/

/-- A member. `hash` is the PHC string of its password (`Auth.Stored`); `token` the generation of
its API token, `0` before the first; `lastSeq` the newest API change acted on; `lockedAt_s` when
its log-ins last locked. -/
lanes_data structure Member where
  name : String
  hash : String
  bot : Bool
  token : Int64
  lastSeq : Int64
  lockedAt_s : Int64
  deriving DecidableEq, Repr, Hashable
  table members key name

/-- A post, keyed by its author and its id: only a request made as its author names its key. Its
id is the fresh id of the call that made it. `posts.byTime` gives a member's posts by when they
were posted. -/
lanes_data structure Post where
  author : String
  id : Int64
  body : String
  posted_s : Int64
  deriving DecidableEq, Repr, Hashable
  table posts key author, id
    index byTime on author, posted_s

lanes_data structure Follow where
  follower : String
  followee : String
  deriving DecidableEq, Repr, Hashable
  table follows key follower, followee

/-- A member's rate-limit window: when it began, and the posts accepted in it. -/
lanes_data structure Window where
  name : String
  start_s : Int64
  count : Int64
  deriving DecidableEq, Repr, Hashable
  table windows key name

/-- A number that only grows: the members so far, which only a sign-up reads and writes. -/
lanes_data structure Counter where
  name : String
  next : Int64
  deriving DecidableEq, Repr, Hashable
  table counters key name

/-- What an API change was answered: the reply's code and number (`Reply.code`), and the change
(`Action.text`). -/
abbrev Remembered := Int64 × Int64 × String

def keys : Keys Remembered :=
  { name := "api_keys"
    payload := .pair .int64 (.pair .int64 .text Jobs.Payload.int64_colon) Jobs.Payload.int64_colon }

/-- The key of a member's API change numbered `seq`. -/
def keyOf (n : String) (seq : Int64) : String := n ++ "/" ++ toString seq.toInt

/-- The settings the transactions are built with. Every bound is here. -/
structure Config where
  maxAccounts : Nat := 1000
  maxSessions : Nat := 4
  maxFailures : Nat := 5
  maxFailures_lt : maxFailures < 2 ^ 63 := by decide
  /-- Posts a member keeps: one more is refused until it deletes one. -/
  maxPosts : Nat := 100
  maxFollows : Nat := 99
  timelineLimit_le : maxPosts * (maxFollows + 1) ≤ Scan.limit_max := by decide
  maxFollows_in : maxFollows + 1 ≤ Scan.in_max := by decide
  maxPerWindow : Nat := 10
  maxPerWindow_lt : maxPerWindow < 2 ^ 63 := by decide
  timelineMax : Nat := 50
  window_s : Nat := 60
  lockout_s : Nat := 300
  /-- A session ends this long after it was last used, and after it began. -/
  idle_s : Nat := 86400
  absolute_s : Nat := 2592000

def Config.failures (config : Config) : Auth.Rows.Failures.Config :=
  { limit := config.maxFailures, limit_lt := config.maxFailures_lt, lockout_s := config.lockout_s }

def Config.sessions (config : Config) : Auth.Rows.Sessions.Config :=
  { idle_s := config.idle_s, absolute_s := config.absolute_s }

def schema (config : Config) : Schema :=
  [members.table, posts.table, follows.table, windows.table, counters.table, keys.table,
    (Auth.Rows.Failures.table config.failures).table, (Auth.Rows.Sessions.table config.sessions).table]


end Rookery
