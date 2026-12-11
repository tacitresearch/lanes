import Proofs.Domain

/-! The room as a service: every request through its router, and every line stored valid. -/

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

/-- **Every stored line is valid, whatever is asked.** In every state `Check.Service.model`
reaches of an application that starts on the empty room and whose every task is a request
through `Web.router`: every line stored is at most `line_max` bytes, on one line, with no NUL
byte. Every interleaving of the requests' steps is a run, with crashes, store calls failed or
not answered that commit late or never, and moves of the clock. -/
theorem valid_served {X R D OE : Type} [BEq X] (origin : String)
    (app : Service.Setup X ChatDb ChatError Unit Unit R D OE) (hdb : app.db = ChatDb.empty)
    (htask : ∀ x, ∃ observe request keys, app.task x = route origin observe request keys)
    (htaskAt : app.taskAt = none := by rfl) :
    (Service.model app).toSpec.Invariant fun s => ValidDb s.db :=
  Service.invariant app (hdb ▸ first_keeps) (fun x => by
    obtain ⟨observe, request, keys, h⟩ := htask x
    rw [h]
    cases keys <;> exact Service.Routes.task_preserves _ observe (fun c => preserves c) _)
    (htaskAt := htaskAt)

/-- **Every stored line is valid with the room's windows live.** In every state
`Check.Service.Live.model` reaches of the room served with live routes, whose every task is a
request through `Web.router`: every line stored is valid. Its runs are those of `valid_served`
with the windows' fetches, their streams cut, instances started again and announcements lost. -/
theorem valid_live {X R D OE : Type} [BEq X] (origin : String)
    (lv : Service.Live.Served X ChatDb ChatError Unit Unit R D OE) (hdb : lv.app.db = ChatDb.empty)
    (htask : ∀ x, ∃ observe request keys, lv.app.task x = route origin observe request keys)
    (htaskAt : lv.app.taskAt = none := by rfl) :
    (Service.Live.model lv).toSpec.Invariant fun s => ValidDb s.base.db :=
  Service.Live.invariant_of_served lv (valid_served origin lv.served hdb htask htaskAt)

end Chat
