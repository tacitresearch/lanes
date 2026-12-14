import Proofs.Domain
import Proofs.Web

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

/-- info: 'Shelf.begin_full' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Shelf.begin_full

/-- info: 'Shelf.begin_stores' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Shelf.begin_stores

/-- info: 'Shelf.seen_lists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Shelf.seen_lists

/-- info: 'Shelf.seen_unknown' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Shelf.seen_unknown

/-- info: 'Shelf.delete_removes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Shelf.delete_removes

/-- info: 'Shelf.delete_refused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Shelf.delete_refused

/-- info: 'Shelf.list_seen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Shelf.list_seen

/-- info: 'Shelf.claimOAuthState_once' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Shelf.claimOAuthState_once

/-- info: 'Shelf.commands_as_caller' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Shelf.commands_as_caller
