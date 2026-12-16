import Shelf.Schema

/-! The migrations that build `ShelfDb`, run at start. -/

namespace Shelf

open Lanes Lanes.Db

/-- The migrations, from the first: a schema change adds a new entry, and an existing database
keeps the checksums of those it ran. `0001_initial` creates `uploads`, `oauth_states` and
`lanes_ids`; `0002_sessions` adds `sessions` (`Auth.Rows.Sessions`); `0003_deletes` adds the
`deletes` outbox (`Jobs.JobRow` table) for S3 `DELETE`. -/
def migrations : List Migration :=
  [ Migration.ofOps "0001_initial"
      [ .createTable
          { name := "uploads", key := 2
            columns := [{ name := "owner", ty := .text }, { name := "id", ty := .int },
              { name := "state", ty := .int, nullable := true }, { name := "begun_ms", ty := .int }]
            indexes := [{ name := "by_id", columns := [1] }] },
        .createTable
          { name := "oauth_states", key := 1
            columns := [{ name := "state", ty := .text }, { name := "expires_ms", ty := .int }] },
        .createSequence ],
    Migration.ofOps "0002_sessions"
      [ .createTable
          { name := "sessions", key := 1
            columns :=
              [ { name := "id", ty := .int }, { name := "account", ty := .text },
                { name := "started_s", ty := .int }, { name := "used_s", ty := .int } ]
            indexes := [{ name := "by_user", columns := [1] }] } ],
    Migration.ofOps "0003_deletes"
      [ .createTable
          { name := "deletes"
            columns :=
              [ { name := "id", ty := .int }, { name := "key", ty := .text }, { name := "work", ty := .text }
              , { name := "due_ms", ty := .int }, { name := "status", ty := .int }
              , { name := "attempts", ty := .int }, { name := "lease", ty := .int }
              , { name := "every_ms", ty := .int }, { name := "note", ty := .text }
              , { name := "created_at_ms", ty := .int }, { name := "runs", ty := .int } ]
            key := 1
            indexes :=
              [ { name := "by_key", columns := [1], unique := true }
              , { name := "by_due", columns := [4, 3, 0] } ] } ] ]

end Shelf
