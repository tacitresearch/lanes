import Proofs.Domain
import Tests.Service

/-! The theorems are of the runs `lake test` checks. The tests do not import the proofs, so the
proofs import the tests' setups and say so here. -/

namespace Shelf.Tests

open Lanes Lanes.Check Shelf

/-- The theorem `Shelf.oneOwner_served` is of these runs: the requests are tasks of the router's,
with any answers of the outside and any faults. -/
example (answers : List Head) (faults : Service.Faults) :
    (Service.model (service config settings noSignIn requests answers faults)).toSpec.Invariant
      fun s => OneOwner s.db :=
  oneOwner_served config settings noSignIn requests answers faults

end Shelf.Tests
