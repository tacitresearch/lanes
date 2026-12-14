import Lanes.Proofs
import Proofs.Domain
import Chat.Model

/-! The room as a service: every request through its router, and every line stored valid. -/

namespace Chat

open Lanes Lanes.Db Lanes.Check

/-- **Every stored line is valid, whatever is asked.** In every state `Check.Service.model`
reaches of an application that starts on the empty room and whose every task is a request
through `Web.router`: every line stored is valid text under its own id, at most `config.kept`
of them. Every interleaving of the requests' steps is a run, with crashes, store calls failed or
not answered that commit late or never, and moves of the clock. -/
theorem valid_served {X R D OE : Type} [BEq X] (config : Config) (origin : String)
    (app : Service.Setup X ChatDb ChatError Unit Unit R D OE) (hdb : app.db = ChatDb.empty)
    (htask : ∀ x, ∃ observe request keys, app.task x = route config origin observe request keys)
    (htaskAt : app.taskAt = none := by rfl) :
    (Service.model app).toSpec.Invariant fun s => Valid config s.db :=
  Service.invariant app (hdb ▸ first_keeps config) (fun x => by
    obtain ⟨observe, request, keys, h⟩ := htask x
    rw [h]
    cases keys <;> exact Service.Routes.task_preserves _ observe (cmd_preserves config) _)
    (htaskAt := htaskAt)

/-- **Every stored line is valid with the room's windows live.** In every state
`Check.Service.Live.model` reaches of the room served with live routes, whose every task is a
request through `Web.router`: every line stored is valid. Its runs are those of `valid_served`
with the windows' fetches, their streams cut, instances started again and announcements lost. -/
theorem valid_live {X R D OE : Type} [BEq X] (config : Config) (origin : String)
    (lv : Service.Live.Served X ChatDb ChatError Unit Unit R D OE) (hdb : lv.app.db = ChatDb.empty)
    (htask : ∀ x, ∃ observe request keys, lv.app.task x = route config origin observe request keys)
    (htaskAt : lv.app.taskAt = none := by rfl) :
    (Service.Live.model lv).toSpec.Invariant fun s => Valid config s.base.db :=
  Service.Live.invariant_of_served lv (valid_served config origin lv.served hdb htask htaskAt)

end Chat
