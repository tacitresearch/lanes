import Shelf.Schema

/-! The migrations that build `ShelfDb`, run at start. -/

namespace Shelf

open Lanes Lanes.Db

def migrations : List Db.Migration :=
  [ Db.Migration.ofSchema "0001_initial" ShelfDb.schema ]

end Shelf
