import Rookery.Schema

/-! The migrations that build `RookeryDb`, run at start. -/

namespace Rookery

open Lanes Lanes.Db

def migrations : List Db.Migration :=
  [Db.Migration.ofSchema "0001_initial" RookeryDb.schema [.createSequence]]

example : migrations.foldl (fun s m => m.schema s) [] = RookeryDb.schema := by decide

end Rookery
