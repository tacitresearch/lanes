import Rookery.Schema

/-! # The migrations that build `RookeryDb`, run at start. Each is pinned as it was written: a
change to a table is a new migration (`0002_…`) appended here, never an edit of one before. -/

namespace Rookery

open Lanes Lanes.Db

/-- Day-1 `members`. -/
def membersV1 : Db.Sql.Table :=
  { name := "members"
    columns :=
      [ { name := "name", ty := .text }, { name := "hash", ty := .text }
      , { name := "kind", ty := .text }, { name := "token", ty := .int, nullable := true }
      , { name := "last_seq", ty := .int } ]
    key := 1 }

/-- Day-1 `posts`, with its index by author and time. -/
def postsV1 : Db.Sql.Table :=
  { name := "posts"
    columns :=
      [ { name := "author", ty := .text }, { name := "id", ty := .int }
      , { name := "body", ty := .text }, { name := "posted_s", ty := .int } ]
    key := 2
    indexes := [{ name := "by_time", columns := [0, 3] }]
    live := true }

/-- Day-1 `follows`. -/
def followsV1 : Db.Sql.Table :=
  { name := "follows"
    columns := [ { name := "follower", ty := .text }, { name := "followee", ty := .text } ]
    key := 2
    live := true }

/-- Day-1 `windows`. -/
def windowsV1 : Db.Sql.Table :=
  { name := "windows"
    columns :=
      [ { name := "name", ty := .text }, { name := "start_s", ty := .int }
      , { name := "count", ty := .int } ]
    key := 1 }

/-- Day-1 `api_keys`, the API's idempotency keys (`IdempotencyKeys.Entry`). -/
def apiKeysV1 : Db.Sql.Table :=
  { name := "api_keys"
    columns :=
      [ { name := "key", ty := .text }, { name := "request_hash", ty := .text }
      , { name := "answer", ty := .text }, { name := "created_at_ms", ty := .int } ]
    key := 1
    indexes := [{ name := "by_created", columns := [3] }] }

/-- Day-1 `login_attempts` (`Auth.Rows.Failures`). -/
def loginAttemptsV1 : Db.Sql.Table :=
  { name := "login_attempts"
    columns :=
      [ { name := "account", ty := .text }, { name := "failures", ty := .int }
      , { name := "locked", ty := .bool }, { name := "locked_at_s", ty := .int } ]
    key := 1 }

/-- Day-1 `sessions` (`Auth.Rows.Sessions`). -/
def sessionsV1 : Db.Sql.Table :=
  { name := "sessions"
    columns :=
      [ { name := "id", ty := .int }, { name := "account", ty := .text }
      , { name := "started_s", ty := .int }, { name := "used_s", ty := .int } ]
    key := 1
    indexes := [{ name := "by_user", columns := [1] }]
    live := true }

/-- Append-only: a new migration goes after the last. -/
def migrations : List Db.Migration :=
  [ Migration.ofOps "0001_initial"
      ([membersV1, postsV1, followsV1, windowsV1, apiKeysV1, loginAttemptsV1, sessionsV1].map
        .createTable ++ [.createSequence]) ]

/-- The migrations build the schema the application declares. -/
example : migrations.foldl (fun s m => m.schema s) [] = RookeryDb.schema := by decide

end Rookery
