import Lanes.Check
import Rookery.Web

/-! # Rookery as `Check.Service.model` runs it, and the properties its model checks search. The
proofs and the tests both import it; `Main` does not. -/

namespace Rookery

open Lanes Lanes.Db Lanes.Check

/-- Rookery's commands as the store runs them, with `draws` the bytes `randomBytes` draws. -/
def routes (config : Config) (draws : List ByteArray := []) :
    Service.Routes RookeryDb RookeryError Cmd Unit Unit where
  cmd c := (cmdHandler config).run c
  draws := draws

/-- A request to rookery as a task: the router's own decision. -/
def route {R : Type} (settings : Web.Settings)
    (observe : Http.Response → R) (request : Http.Request) (draws : List ByteArray := []) :
    Workflow RookeryDb RookeryError Unit Unit R :=
  (routes settings.config draws).decide (Web.router settings) observe request

/-- Rookery as `Check.Service.model` runs it: each of `requests` a task of what `Web.router`
decides, answered with the response's status, from `db` at `now_ms`, with `faults` and the salts
`draws`. -/
def service (settings : Web.Settings) (db : RookeryDb) (now_ms : Nat) (requests : List Http.Request)
    (faults : Service.Faults := {}) (draws : List ByteArray := []) :
    Service.Closed Http.Request RookeryDb RookeryError Nat where
  task request := route settings (·.status) request draws
  db
  todo := requests
  now_ms
  faults

/-- A state of `service`'s runs. -/
abbrev State := Service.State Http.Request RookeryDb Unit Nat Unit

/-- `Valid`, part by part, and `LastKeys`, in every state the model reaches. -/
def properties (config : Config) : List (Check.Property State) :=
  (invariants config).map (·.always (·.db))

end Rookery
