import Lanes.Proofs
import Proofs.Checked
import Proofs.Web

/-!
The axiom gate: each headline theorem depends only on Lean's three standard axioms. If a `sorry`
or a new axiom reaches one, this file stops compiling.
-/

/-- info: 'Shelf.commands_isolated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Shelf.commands_isolated

/-- info: 'Shelf.Web.commands_as_caller' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Shelf.Web.commands_as_caller

/-- info: 'Shelf.cmd_preserves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Shelf.cmd_preserves

/-- info: 'Shelf.first_keeps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Shelf.first_keeps

/-- info: 'Shelf.shelfInv_always' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Shelf.shelfInv_always

/-- info: 'Shelf.shelfInv_served' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Shelf.shelfInv_served

/-- info: 'Shelf.begin_full' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Shelf.begin_full

/-- info: 'Shelf.begin_stores' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Shelf.begin_stores

/-- info: 'Shelf.seen_lists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Shelf.seen_lists

/-- info: 'Shelf.seen_missing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Shelf.seen_missing

/-- info: 'Shelf.seen_unknown' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Shelf.seen_unknown

/-- info: 'Shelf.delete_removes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Shelf.delete_removes

/-- info: 'Shelf.delete_refused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Shelf.delete_refused

/-- info: 'Shelf.listed_stored' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Shelf.listed_stored

/-- info: 'Shelf.claimOAuthState_once' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Shelf.claimOAuthState_once

/-- info: 'Shelf.Web.router_routesDisjoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Shelf.Web.router_routesDisjoint

/-- info: 'Shelf.Web.router_enforces_csrf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Shelf.Web.router_enforces_csrf

/-- info: 'Shelf.Web.router_405_on_wrong_method' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Shelf.Web.router_405_on_wrong_method

/-- info: 'Shelf.Web.router_requires_session' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Shelf.Web.router_requires_session

/-- info: 'Shelf.Web.home_shows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Shelf.Web.home_shows

/-- info: 'Shelf.prunePending_preserves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Shelf.prunePending_preserves

/-- info: 'Shelf.prunePending_takes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Shelf.prunePending_takes

/-- info: 'Shelf.pendingPrune_spares' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Shelf.pendingPrune_spares

/-- info: 'Shelf.admits_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Shelf.admits_iff

/-- info: 'Shelf.admits_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Shelf.admits_nil

/-- info: 'Shelf.Web.memberOf_inj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Shelf.Web.memberOf_inj

/-- info: 'Shelf.Web.signedIn_refuses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Shelf.Web.signedIn_refuses

/-- info: 'Shelf.Web.signedIn_admits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Shelf.Web.signedIn_admits

/-- info: 'Shelf.claimOAuthState_replay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Shelf.claimOAuthState_replay

/-- info: 'Shelf.domain_needs_attestation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Shelf.domain_needs_attestation

/-- info: 'Shelf.writes_prunes_pending' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Shelf.writes_prunes_pending

/-- info: 'Shelf.listed_held_sent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Shelf.listed_held_sent
