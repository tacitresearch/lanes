import Counter.Schema

/-! The migrations that build `CounterDb`, run at start. -/

namespace Counter

open Lanes Lanes.Db

/-- Append-only database migrations; add new `0002_...` entries for schema changes rather than
editing earlier ones so existing databases keep their recorded migration checksums. -/
def migrations : List Migration :=
  [ Migration.ofOps "0001_initial"
      [ .createTable
          { name := "counts", key := 1
            columns := [{ name := "name", ty := .text }, { name := "value", ty := .int }] } ] ]

end Counter
