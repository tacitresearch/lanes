import Lanes

/-! The counter tables: `Count` rows in `CounterDb`. -/

namespace Counter

open Lanes Lanes.Db

lanes_data structure Count where
  name : String
  value : Int64
  deriving DecidableEq, Repr, Hashable, ToJson, FromJson
  live table counts key name

lanes_data schema CounterDb where
  counts

end Counter
