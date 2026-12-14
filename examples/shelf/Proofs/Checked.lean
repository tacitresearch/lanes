import Proofs.Domain
import Tests.Service

/-! The theorems are of the runs `lake test` checks. The tests do not import the proofs, so the
proofs import the tests' setups and say so here. -/

namespace Shelf.Tests

open Lanes Lanes.Check Shelf Shelf.Web

/-- `Shelf.oneOwner_served` is of the runs the model check searches: its requests are tasks of
the router's. -/
example : (Service.model checked).toSpec.Invariant fun s => OneOwner s.db :=
  oneOwner_served config settings noSignIn checked rfl fun _ => ⟨_, _, rfl⟩

end Shelf.Tests
