import Lanes.Proofs
import Proofs.Service
import Tests.Service

/-! The theorems are of the runs `lake test` checks. The tests do not import the proofs, so the
proofs import the tests' setups and say so here. -/

namespace Chat.ServiceTests

open Lanes Lanes.Check Chat

/-- `Chat.valid_served` is of the runs the model check searches: its asks are tasks of the
router's. -/
example : (Service.model checked).toSpec.Invariant fun s => Valid config s.db :=
  valid_served config testOrigin checked rfl fun x => ⟨(·.status), Ask.request x, none, rfl⟩

/-- The theorems are of the live runs the tests check: `Chat.valid_live`, and of every application
served live, `Service.Live.recorded`. -/
example (asks : List Ask) (windows instances : Nat) (faults : Service.Faults) (live : Service.Live.Faults) :
    (Service.Live.model (room config testOrigin Ask.request asks windows instances faults live)).toSpec.Invariant fun s =>
      Valid config s.base.db ∧ Service.Live.Recorded (room config testOrigin Ask.request asks windows instances faults live) s :=
  fun s hs => ⟨(valid_live config testOrigin _ rfl (fun x => ⟨id, Ask.request x, some keys, rfl⟩)) s hs, Service.Live.recorded _ s hs⟩

end Chat.ServiceTests
