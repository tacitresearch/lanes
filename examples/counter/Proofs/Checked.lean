import Lanes.Proofs
import Proofs.Domain
import Tests.Service

/-! The theorems are of the runs `lake test` checks. The tests do not import the proofs, so the
proofs import the tests' setups and say so here. -/

namespace Counter.ServiceTests

open Lanes Lanes.Check Counter

/-- `Counter.within_served` is of the runs the model check searches: its requests are tasks of
the router's. -/
example : (Service.model checked).toSpec.Invariant fun s => Within config.limit s.db :=
  within_served config testOrigin checked rfl fun _ => ⟨_, _, rfl⟩

end Counter.ServiceTests
