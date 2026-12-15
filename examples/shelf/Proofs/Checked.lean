import Lanes.Proofs
import Proofs.Domain
import Proofs.Service
import Tests.Service

/-! The theorems are of the runs `lake test` checks. The tests do not import the proofs, so the
proofs import the tests' setups and say so here. -/

namespace Shelf.Tests

open Lanes Lanes.Check Shelf Shelf.Web

/-- `Shelf.shelfInv_served` is of the runs the model check searches: its requests are tasks of
the router's, its prunes the prune of pending uploads, and its outside writes calls to
`objectStore`. -/
example : (Service.model checked).toSpec.Invariant fun s => ShelfInv config s.db :=
  shelfInv_served config settings noSignIn checked rfl fun
    | .request _ => .inl ⟨_, _, rfl⟩
    | .prune _ => .inr (.inl ⟨_, _, rfl⟩)
    | .upload .. | .put .. | .deleteObject _ => .inr (.inr ⟨_, _, _, rfl⟩)

/-- `Shelf.listed_held_sent` is of the runs the model check searches (`checked`). -/
example : (Service.model checked).toSpec.Invariant fun st =>
    Outside.ObjectStore.HeldSent st.outside ∧
    ∀ k u, st.db.uploads.get k = some u → ∀ bytes, u.state = .stored bytes →
      Web.objectKey u.id ∈ st.outside.held ∧
        ∃ v, (Web.objectKey u.id, v) ∈ st.outside.sent :=
  listed_held_sent config settings noSignIn checked rfl rfl fun
    | .request _ => .inl ⟨_, _, rfl⟩
    | .prune _ => .inr (.inl ⟨_, _, rfl⟩)
    | .upload .. | .put .. | .deleteObject _ => .inr (.inr ⟨_, _, _, rfl⟩)

/-- `Shelf.listed_held_sent` is also of the bucket-delete scenario (`withBucketDelete`). -/
example : (Service.model withBucketDelete).toSpec.Invariant fun st =>
    Outside.ObjectStore.HeldSent st.outside ∧
    ∀ k u, st.db.uploads.get k = some u → ∀ bytes, u.state = .stored bytes →
      Web.objectKey u.id ∈ st.outside.held ∧
        ∃ v, (Web.objectKey u.id, v) ∈ st.outside.sent :=
  listed_held_sent config settings noSignIn withBucketDelete rfl rfl fun
    | .request _ => .inl ⟨_, _, rfl⟩
    | .prune _ => .inr (.inl ⟨_, _, rfl⟩)
    | .upload .. | .put .. | .deleteObject _ => .inr (.inr ⟨_, _, _, rfl⟩)

end Shelf.Tests
