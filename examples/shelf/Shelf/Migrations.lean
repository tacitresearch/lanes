import Shelf.Schema

/-! The migrations that build `ShelfDb`, run at start. -/

namespace Shelf

open Lanes Lanes.Db

/-- The migrations, from the first: a schema change adds a `0002_...` entry, and an existing
database keeps the checksums of those it ran. Before Lanes 1.0 the first is still rewritten in
place, and a database made by an earlier one is made again (README.md, "Upgrading"). It creates
the two tables and `lanes_ids`, the sequence `begin` draws upload ids from. -/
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
        .createSequence ] ]

end Shelf
