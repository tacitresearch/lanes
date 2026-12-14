import Lanes.Check
import Counter.Web

/-! `counter` as `Check.Service.model` runs it, and the properties its model check searches.
The proofs and the tests both import it; `Main` does not. -/

namespace Counter

open Lanes Lanes.Db Lanes.Check

/-- The router's commands as the store runs them. -/
def routes (config : Config) :
    Service.Routes CounterDb CounterError Cmd Unit Unit where
  cmd c := (cmdHandler config).run c

/-- A request as a task: what `Web.router` decides for it, answered as `observe` reads the
response. -/
def route {R : Type} (config : Config) (origin : String) (observe : Http.Response → R)
    (request : Http.Request) : Workflow CounterDb CounterError Unit Unit R :=
  (routes config).decide (Web.router origin) observe request

/-- `counter` as `Check.Service.model` runs it: each of `requests` a task (`route`) from the empty
database, answered with the response's status, under `faults`. -/
def service (config : Config) (origin : String) (requests : List Http.Request)
    (faults : Service.Faults := {}) : Service.Closed Http.Request CounterDb CounterError Nat where
  task := route config origin (·.status)
  db := CounterDb.empty
  todo := requests
  faults

/-- A state of `service`'s runs. -/
abbrev State := Service.State Http.Request CounterDb Unit Nat Unit

/-- The count in `s`, `0` when none is stored. -/
def value (s : State) : Int := ((s.db.counts.get mainKey).map (·.value.toInt)).getD 0

/-- What the model check searches for: `within` in every state, and states where the count
reaches the limit, an increment at the limit is refused, and a request from another origin is
refused, so that the search is seen to reach each. -/
def properties (config : Config) : List (Check.Property State) :=
  [ (within config).always (·.db),
    .sometimes "the count reaches the limit" fun s => value s == config.limit.val,
    .sometimes "an increment at the limit is refused" fun s => s.results.any (·.2 == 422),
    .sometimes "a request from another origin is refused" fun s => s.results.any (·.2 == 403) ]

end Counter
