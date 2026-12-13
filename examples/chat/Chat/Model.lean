import Lanes.Check
import Chat.Web

/-! The room as `Check.Service.model` runs it: each task a request through its router. The proofs
and the tests both import it; `Main` does not. -/

namespace Chat

open Lanes Lanes.Db Lanes.Check

/-- The room's routes as tasks: what `Web.router` decides, its commands run by `cmdHandler`. -/
def routes : Service.Routes ChatDb ChatError Cmd Unit Unit where
  cmd c := cmdHandler.run c

/-- A request to the room as a task: the router's own decision. With keys, its live queries are
given the token a server with those keys mints. -/
def route {R : Type} (origin : String) (observe : Http.Response → R) (request : Http.Request)
    (keys : Option Auth.Keys := none) : Workflow ChatDb ChatError Unit Unit R :=
  ((keys.map fun keys => routes.serving {} keys 0 request).getD routes).decide (Web.router origin) observe request

end Chat
