import Shelf.Schema

/-! The migrations that build `ShelfDb`, run at start. -/

namespace Shelf

open Lanes Lanes.Db

/-- The migrations, from the first: a schema change adds a `0002_...` entry, and an existing
database keeps the checksums of those it ran. `0001_initial` creates `uploads`, `oauth_states` and
`lanes_ids`; `0002_sessions` adds `sessions` (`Auth.Rows.Sessions`). -/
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
            indexes := [{ name := "by_user", columns := [1] }] } ] ]

end Shelf
