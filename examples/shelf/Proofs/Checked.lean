import Lanes.Proofs
import Proofs.Domain
import Proofs.Service
import Tests.Service

/-! The theorems are of the runs `lake test` checks. The tests do not import the proofs, so the
proofs import the tests' setups and say so here. -/

namespace Shelf.Tests

open Lanes Lanes.Check Shelf Shelf.Web

private theorem seededDb_inv : ShelfInv config seededDb :=
  first_keeps config

/-- `Shelf.shelfInv_served` is of the runs the model check searches: its requests are tasks of
the router's, its prunes the prunes of pending uploads and sessions, its sign-ins `openSession`,
and its outside writes calls to `objectStore`. -/
example : (Service.model checked).toSpec.Invariant fun s => ShelfInv config s.db :=
  shelfInv_served config settings noSignIn checked seededDb_inv fun
    | .request _ => .inl ⟨_, _, rfl⟩
    | .prune _ => .inr (.inl ⟨_, _, rfl⟩)
    | .pruneSessions _ => .inr (.inr (.inl ⟨_, _, rfl⟩))
    | .signIn .. => .inr (.inr (.inr (.inl ⟨_, _, _, rfl⟩)))
    | .upload .. | .put .. | .deleteObject _ => .inr (.inr (.inr (.inr ⟨_, _, _, rfl⟩)))

/-- `Shelf.listed_held_sent` is of the runs the model check searches (`checked`). -/
example : (Service.model checked).toSpec.Invariant fun st =>
    Outside.ObjectStore.HeldSent st.outside ∧
    ∀ k u, st.db.uploads.get k = some u → ∀ bytes, u.state = .stored bytes →
      Web.objectKey u.id ∈ st.outside.held ∧
        ∃ v, (Web.objectKey u.id, v) ∈ st.outside.sent :=
  listed_held_sent config settings noSignIn checked rfl rfl fun
    | .request _ => .inl ⟨_, _, rfl⟩
    | .prune _ => .inr (.inl ⟨_, _, rfl⟩)
    | .pruneSessions _ => .inr (.inr (.inl ⟨_, _, rfl⟩))
    | .signIn .. => .inr (.inr (.inr (.inl ⟨_, _, _, rfl⟩)))
    | .upload .. | .put .. | .deleteObject _ => .inr (.inr (.inr (.inr ⟨_, _, _, rfl⟩)))

/-- `Shelf.listed_held_sent` is also of the bucket-delete scenario (`withBucketDelete`). -/
example : (Service.model withBucketDelete).toSpec.Invariant fun st =>
    Outside.ObjectStore.HeldSent st.outside ∧
    ∀ k u, st.db.uploads.get k = some u → ∀ bytes, u.state = .stored bytes →
      Web.objectKey u.id ∈ st.outside.held ∧
        ∃ v, (Web.objectKey u.id, v) ∈ st.outside.sent :=
  listed_held_sent config settings noSignIn withBucketDelete rfl rfl fun
    | .request _ => .inl ⟨_, _, rfl⟩
    | .prune _ => .inr (.inl ⟨_, _, rfl⟩)
    | .pruneSessions _ => .inr (.inr (.inl ⟨_, _, rfl⟩))
    | .signIn .. => .inr (.inr (.inr (.inl ⟨_, _, _, rfl⟩)))
    | .upload .. | .put .. | .deleteObject _ => .inr (.inr (.inr (.inr ⟨_, _, _, rfl⟩)))

/-- `Shelf.shelfInv_served` and `Shelf.listed_held_sent` are also of the sign-in + upload +
sign-out scenario (`withSignOut`). -/
example : (Service.model withSignOut).toSpec.Invariant fun s => ShelfInv config s.db :=
  shelfInv_served config settings noSignIn withSignOut (first_keeps config) fun
    | .request _ => .inl ⟨_, _, rfl⟩
    | .prune _ => .inr (.inl ⟨_, _, rfl⟩)
    | .pruneSessions _ => .inr (.inr (.inl ⟨_, _, rfl⟩))
    | .signIn .. => .inr (.inr (.inr (.inl ⟨_, _, _, rfl⟩)))
    | .upload .. | .put .. | .deleteObject _ => .inr (.inr (.inr (.inr ⟨_, _, _, rfl⟩)))

example : (Service.model withSignOut).toSpec.Invariant fun st =>
    Outside.ObjectStore.HeldSent st.outside ∧
    ∀ k u, st.db.uploads.get k = some u → ∀ bytes, u.state = .stored bytes →
      Web.objectKey u.id ∈ st.outside.held ∧
        ∃ v, (Web.objectKey u.id, v) ∈ st.outside.sent :=
  listed_held_sent config settings noSignIn withSignOut rfl rfl fun
    | .request _ => .inl ⟨_, _, rfl⟩
    | .prune _ => .inr (.inl ⟨_, _, rfl⟩)
    | .pruneSessions _ => .inr (.inr (.inl ⟨_, _, rfl⟩))
    | .signIn .. => .inr (.inr (.inr (.inl ⟨_, _, _, rfl⟩)))
    | .upload .. | .put .. | .deleteObject _ => .inr (.inr (.inr (.inr ⟨_, _, _, rfl⟩)))

end Shelf.Tests
