import Lanes

/-! Rookery's tables: members, posts, follows, rate-limit windows, API keys, failed log-ins and sessions, and the refined names and bodies they hold. -/

namespace Rookery

open Lanes Lanes.Db

/-! ## Refined domain types -/

/-- The most characters a name has. -/
def Name.max : Nat := 20

/-- A name: one to `Name.max` lowercase letters, digits and underscores, so it is its own
profile's path segment. -/
def Name.valid (s : String) : Bool :=
  0 < s.length && s.length ≤ Name.max && s.toList.all fun c => c.isLower || c.isDigit || c == '_'

abbrev Name := { s : String // Name.valid s }

def Name.ofString? (s : String) : Option Name :=
  if h : Name.valid s then some ⟨s, h⟩ else none

/-- The most characters a post has. -/
def Body.max : Nat := 280

/-- A post's text: one to `Body.max` characters. -/
def Body.valid (s : String) : Bool :=
  0 < s.length && s.length ≤ Body.max

abbrev Body := { s : String // Body.valid s }

def Body.ofString? (s : String) : Option Body :=
  if h : Body.valid s then some ⟨s, h⟩ else none

/-- A post's number as a request names it: never negative, as no drawn id is
(`DbM.freshId`). -/
abbrev PostId := { n : Int64 // 0 ≤ n }

/-! ## Tables and schema -/

lanes_data structure Member where
  name : String
  hash : String
  bot : Bool
  token : Int64
  lastSeq : Int64
  deriving DecidableEq, Repr, Hashable
  table members key name

lanes_data structure Post where
  author : String
  id : Int64
  body : String
  posted_s : Int64
  deriving DecidableEq, Repr, Hashable, ToJson, FromJson
  live table posts key author, id
    index byTime on author, posted_s

lanes_data structure Follow where
  follower : String
  followee : String
  deriving DecidableEq, Repr, Hashable
  live table follows key follower, followee

lanes_data structure Window where
  name : String
  start_s : Int64
  count : Int64
  deriving DecidableEq, Repr, Hashable
  table windows key name

abbrev sessionsTable : TableCodec Int64 Auth.Rows.SessionRow :=
  let c := Auth.Rows.Sessions.tableCodec {}
  { c with table := { c.table with live := true } }

lanes_data schema RookeryDb where
  members
  posts
  follows
  windows
  apiKeys : (IdempotencyKeys.Entry.tableCodec "api_keys")
  failures : (Auth.Rows.Failures.tableCodec {})
  sessions : sessionsTable

end Rookery
