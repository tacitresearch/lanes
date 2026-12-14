import Lanes

/-! The counter tables: `Count` rows in `CounterDb`. -/

namespace Counter

open Lanes Lanes.Db

/-- A count, under its name: a row of the live table `counts`, which `/_lanes/live` watches so
that a page showing it refreshes when it changes. -/
lanes_data structure Count where
  name : String
  value : Int64
  deriving DecidableEq, Repr, Hashable, ToJson, FromJson
  live table counts key name

/-- The application's database: its one table. -/
lanes_data schema CounterDb where
  counts

end Counter
