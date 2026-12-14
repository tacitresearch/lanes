import Shelf.Schema

/-! The migrations that build `ShelfDb`, run at start. -/

namespace Shelf

open Lanes Lanes.Db

/-- Append-only database migrations; add new `0002_...` entries for schema changes rather than
editing earlier ones so existing databases keep their recorded migration checksums. The first
creates the two tables and `lanes_ids`, the sequence `begin` draws upload ids from. -/
def migrations : List Migration :=
  [ Migration.ofOps "0001_initial"
      [ .createTable
          { name := "uploads", key := 2
            columns := [{ name := "owner", ty := .text }, { name := "id", ty := .int },
              { name := "state", ty := .int, nullable := true }]
            indexes := [{ name := "by_id", columns := [1] }] },
        .createTable
          { name := "oauth_states", key := 1
            columns := [{ name := "state", ty := .text }, { name := "expires_ms", ty := .int }] },
        .createSequence ] ]

end Shelf
