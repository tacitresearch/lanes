import Proofs.Domain

/-!
The axiom gate: each headline theorem depends only on Lean's three standard axioms.
-/

/-- info: 'Shelf.only_uploader_deletes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Shelf.only_uploader_deletes

/-- info: 'Shelf.claimOAuthState_preserves_uploads' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Shelf.claimOAuthState_preserves_uploads

/-- info: 'Shelf.keyed_always' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Shelf.keyed_always

/-- info: 'Shelf.router_routesDisjoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Shelf.router_routesDisjoint
