import Lanes.Check
import Potluck.Web

/-! `potluck` as `Check.Service.model` runs it, and the properties its model check searches.
The proofs and the tests both import it; `Main` does not. -/

namespace Potluck

open Lanes Lanes.Db Lanes.Check

/-- The router's commands as the store runs them. -/
def routes (config : Config) :
    Service.Routes PotluckDb PotluckError Cmd Unit Unit where
  cmd c := (cmdHandler config).run c

/-- A request as a task: what `Web.router` decides for it, answered as `observe` reads the
response. -/
def route {R : Type} (config : Config) (origin : String) (observe : Http.Response → R)
    (request : Http.Request) : Workflow PotluckDb PotluckError Unit Unit R :=
  (routes config).decide (Web.router config origin) observe request

/-- `potluck` as `Check.Service.model` runs it: each of `requests` a task (`route`) from the empty
database, answered with the response's status, under `faults`. -/
def service (config : Config) (origin : String) (requests : List Http.Request)
    (faults : Service.Faults := {}) : Service.Closed Http.Request PotluckDb PotluckError Nat where
  task := route config origin (·.status)
  db := PotluckDb.empty
  todo := requests
  faults

/-- A state of `service`'s runs. -/
abbrev State := Service.State Http.Request PotluckDb Unit Nat Unit

/-- What the model check searches for: `seated` in every state, and states where every seat is
taken, a sign-up is refused for it, and a request from another origin is refused, so that the
search is seen to reach each. -/
def properties (config : Config) : List (Check.Property State) :=
  [ (seated config).always (·.db),
    .sometimes "every seat is taken" fun s => s.db.guests.size == config.seats.val,
    .sometimes "a sign-up is refused" fun s => s.results.any (·.2 == 422),
    .sometimes "a request from another origin is refused" fun s => s.results.any (·.2 == 403) ]

end Potluck
