import Proofs.Service

/-! The theorems are of the runs `lake test` checks: `Tests.Service` searches runs of
`Rookery.service`, and the tests do not import the proofs, so the proofs say so here. -/

namespace Rookery

open Lanes Lanes.Check

/-- `Rookery.valid_served` is of every run `Rookery.service` makes: its requests are tasks of the
router's. -/
example (settings : Web.Settings) (db : RookeryDb) (hdb : Valid settings.config db) (now_ms : Nat)
    (requests : List Http.Request) (faults : Service.Faults) (draws : List ByteArray) :
    (Service.model (service settings db now_ms requests faults draws)).toSpec.Invariant
      fun s => Valid settings.config s.db :=
  valid_served _ settings hdb fun _ => ⟨_, _, _, rfl⟩

end Rookery
