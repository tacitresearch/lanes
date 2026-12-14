import Proofs.Service
import Tests.Service

/-! The theorems are of the runs `lake test` checks. The tests do not import the proofs, so the
proofs import the tests' setups and say so here. -/

namespace Chat.ServiceTests

open Lanes Lanes.Db Lanes.Check Chat

/-- The theorem `Chat.valid_served` is of these runs: the requests are tasks of the router's. -/
example (asks : List Ask) (faults : Service.Faults) :
    (Service.model (service testOrigin asks faults)).toSpec.Invariant fun s => Valid s.db :=
  valid_served testOrigin _ rfl fun _ => ⟨_, _, _, rfl⟩

/-- The theorems are of these runs: `Chat.valid_live`, and of every application served live,
`Service.Live.recorded` and `Service.Live.shown_forward`. -/
example (asks : List Ask) (windows instances : Nat) (faults : Service.Faults) (live : Service.Live.Faults) :
    (Service.Live.model (room testOrigin asks windows instances faults live)).toSpec.Invariant fun s =>
      Valid s.base.db ∧ Service.Live.Recorded (room testOrigin asks windows instances faults live) s :=
  fun s hs => ⟨(valid_live testOrigin _ rfl (fun _ => ⟨_, _, _, rfl⟩)) s hs, Service.Live.recorded _ s hs⟩

end Chat.ServiceTests
