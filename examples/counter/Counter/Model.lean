import Lanes.Check
import Counter.Web

/-! `Counter` as `Check.Service.model` runs it, and the properties its model check searches.
The proofs and the tests both import it; `Main` does not. -/

namespace Counter

open Lanes Lanes.Db Lanes.Check

/-- The router's commands as the store runs them. -/
def routes (config : Config) :
    Service.Routes CounterDb CounterError Cmd Unit Unit where
  cmd c := (cmdHandler config).run c

/-- `Counter` as `Check.Service.model` runs it: each request is a task of what `Web.router`
decides, answered with the response's status. -/
def service (config : Config) (origin : String) (requests : List Http.Request)
    (faults : Service.Faults := {}) : Service.Closed Http.Request CounterDb CounterError Nat where
  task := (routes config).decide (Web.router origin) (·.status)
  db := CounterDb.empty
  todo := requests
  faults

abbrev State := Service.State Http.Request CounterDb Unit Nat Unit

def value (s : State) : Int := ((s.db.counts.get mainKey).map (·.value.toInt)).getD 0

def properties (config : Config) : List (Check.Property State) :=
  [ (within config).always (·.db),
    .sometimes "the count reaches the limit" fun s => value s == config.limit.toInt,
    .sometimes "an increment at the limit is refused" fun s => s.results.any (·.2 == 422),
    .sometimes "a request from another origin is refused" fun s => s.results.any (·.2 == 403) ]

end Counter
