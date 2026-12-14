import Rookery.Domain.Types

/-! # What holds of every `RookeryDb` the store reaches (`Valid`), each part a decidable
predicate over a table, checked as `invariants` and proved in `Proofs/` -/

namespace Rookery

open Lanes Lanes.Db

variable (config : Config)

/-- No rate-limit window holds more than `maxPerWindow` posts. -/
def WindowsWithin (db : RookeryDb) : Prop :=
  db.windows.Every fun w => w.count.toInt ≤ config.maxPerWindow.toInt
  deriving Decidable

/-- No visitor holds more than `maxFailures` failed log-ins in its window. -/
def FailuresBounded (db : RookeryDb) : Prop :=
  db.failures.Every fun r => r.count.toInt ≤ config.maxFailures.toInt
  deriving Decidable

/-- The failures table holds at most `maxVisitors` visitors. -/
def FailuresCapped (db : RookeryDb) : Prop :=
  db.failures.size ≤ config.maxVisitors
  deriving Decidable

/-- Every post's author has an account. -/
def PostsForeignKey (db : RookeryDb) : Prop :=
  db.posts.Every fun p => (db.members.get p.author).isSome = true
  deriving Decidable

/-- Both accounts of every follow exist. -/
def FollowsForeignKey (db : RookeryDb) : Prop :=
  db.follows.Every fun f =>
    (db.members.get f.follower).isSome = true ∧ (db.members.get f.followee).isSome = true
  deriving Decidable

/-- Every account is stored under its own name. -/
def MembersKeyed (db : RookeryDb) : Prop :=
  db.members.EveryEntry fun k m => m.name = k
  deriving Decidable

/-- Every session is stored under its own id. -/
def SessionsKeyed (db : RookeryDb) : Prop :=
  db.sessions.EveryEntry fun k s => s.id = k
  deriving Decidable

/-- The rate-limit and failed-log-in bounds. -/
def Bounded (db : RookeryDb) : Prop :=
  WindowsWithin config db ∧ FailuresBounded config db ∧ FailuresCapped config db
  deriving Decidable

/-- What holds of every database rookery's commands reach: the bounds, the `posts` and `follows`
foreign keys, and `members` and `sessions` keyed by their rows. -/
def Valid (db : RookeryDb) : Prop :=
  Bounded config db ∧ PostsForeignKey db ∧ FollowsForeignKey db ∧ MembersKeyed db ∧ SessionsKeyed db
  deriving Decidable

/-- Every remembered API change is its account's last, so that `api_keys` holds one row an
account at most. Checked by the search of `Tests/Service.lean`, not proved, so not part of
`Valid`. -/
def LastKeys (db : RookeryDb) : Prop :=
  db.apiKeys.EveryEntry fun k _ => ∃ m ∈ db.members.rows, k = keyOf m.name m.lastSeq
  deriving Decidable

/-- `Valid`, part by part, as the tests check it, with `LastKeys`. -/
def invariants : List (Invariant RookeryDb) :=
  [ { name := "no window holds more than maxPerWindow posts", holds := WindowsWithin config },
    { name := "no visitor has more than maxFailures failed log-ins", holds := FailuresBounded config },
    { name := "the failures table holds at most maxVisitors visitors", holds := FailuresCapped config },
    { name := "every post's author exists in members", holds := PostsForeignKey },
    { name := "both endpoints of every follow exist in members", holds := FollowsForeignKey },
    { name := "every member is stored under its own name", holds := MembersKeyed },
    { name := "every session is stored under its own id", holds := SessionsKeyed },
    { name := "every remembered API key is its member's last", holds := LastKeys } ]

end Rookery
