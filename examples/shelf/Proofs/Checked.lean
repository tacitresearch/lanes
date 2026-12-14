import Lanes.Proofs
import Proofs.Domain
import Tests.Service

/-! The theorems are of the runs `lake test` checks. The tests do not import the proofs, so the
proofs import the tests' setups and say so here. -/

namespace Shelf.Tests

open Lanes Lanes.Check Shelf Shelf.Web

/-- `Shelf.shelfInv_served` is of the runs the model check searches: its requests are tasks of
the router's, and its prunes the prune of pending uploads. -/
example : (Service.model checked).toSpec.Invariant fun s => ShelfInv config s.db :=
  shelfInv_served config settings noSignIn checked rfl fun
    | .request _ => .inl ⟨_, _, rfl⟩
    | .prune _ => .inr ⟨_, _, rfl⟩

end Shelf.Tests
