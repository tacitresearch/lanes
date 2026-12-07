import Proofs.Domain

/-! The room as a service: every request through its router, and every line stored valid. -/

namespace Chat

open Lanes Lanes.Db Lanes.Check

/-- The room's routes as tasks: what `Web.router` decides, its commands run by `cmdHandler`. -/
def routes : Service.Routes ChatQuery ChatCmd Http.Effect.NoExt ChatDb ChatError Unit Unit where
  query q := q
  cmd c := cmdHandler.run c
  ext op := nomatch op

/-- A request to the room as a task: the router's own decision. -/
def route {R : Type} (observe : Http.Response → R) (request : Http.Request) :
    Program ChatDb ChatError Unit Unit R :=
  routes.decide Web.router observe request

/-- **Every stored line is valid, whatever is asked.** In every state `Check.Service.model`
reaches of an application that starts on the empty room and whose every task is a request
through `Web.router`: every line stored is at most `line_max` bytes, on one line, with no NUL
byte. Every interleaving of the requests' steps is a run, with crashes, store calls failed or
not answered that commit late or never, and moves of the clock. -/
theorem valid_served {X R D OE : Type} [BEq X]
    (app : Service.App X ChatDb ChatError Unit Unit R D OE) (hdb : app.db = ChatDb.empty)
    (htask : ∀ x, ∃ observe request, app.task x = route observe request) :
    (Service.model app).toSpec.Invariant fun s => ValidDb s.db :=
  Service.invariant app (hdb ▸ first_keeps) fun x => by
    obtain ⟨observe, request, h⟩ := htask x
    rw [h]
    exact routes.task_keeps observe (fun c => preserves c) _

end Chat
