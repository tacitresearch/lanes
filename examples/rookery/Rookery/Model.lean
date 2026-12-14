import Lanes.Check
import Rookery.Web

/-! Rookery as `Check.Service.model` runs it: each task a request through `Web.router`. The proofs
and the tests both import it; `Main` does not. -/

namespace Rookery

open Lanes Lanes.Db Lanes.Check

/-- Rookery's routes as tasks: what `Web.router` decides, its commands run by `cmdHandler`. -/
def routes (config : Config) (draws : List ByteArray := []) :
    Service.Routes RookeryDb RookeryError Cmd Unit Unit where
  cmd c := (cmdHandler config).run c
  draws := draws

/-- A request to rookery as a task: the router's own decision. -/
def route {R : Type} (settings : Web.Settings)
    (observe : Http.Response → R) (request : Http.Request) (draws : List ByteArray := []) :
    Workflow RookeryDb RookeryError Unit Unit R :=
  (routes settings.config draws).decide (Web.router settings) observe request

end Rookery
