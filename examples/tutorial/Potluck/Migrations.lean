import Potluck.Schema

/-! The migrations that build `PotluckDb`, run at start. -/

namespace Potluck

open Lanes Lanes.Db

/-- Append-only database migrations; add new `0002_...` entries for schema changes rather than
editing earlier ones so existing databases keep their recorded migration checksums. -/
def migrations : List Migration :=
  [ Migration.ofOps "0001_initial"
      [ .createTable
          { name := "guests", key := 1
            columns := [{ name := "name", ty := .text }, { name := "dish", ty := .text }] } ] ]

end Potluck
