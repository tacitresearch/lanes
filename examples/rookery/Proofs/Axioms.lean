import Proofs.Domain
import Proofs.Web

/-!
The axiom gate: each headline theorem depends only on Lean's three standard
axioms. If a `sorry` or a new axiom reaches one, this file stops compiling.
-/

/-- info: 'Rookery.others_kept' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rookery.others_kept

/-- info: 'Rookery.bounded_always' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rookery.bounded_always

/-- info: 'Rookery.valid_always' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rookery.valid_always

/-- info: 'Rookery.valid_outside' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rookery.valid_outside

/-- info: 'Rookery.postsForeignKey_always' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rookery.postsForeignKey_always

/-- info: 'Rookery.followsForeignKey_always' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rookery.followsForeignKey_always

/-- info: 'Rookery.social_invariant_sql' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rookery.social_invariant_sql

/-- info: 'Rookery.logIn_against' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rookery.logIn_against

/-- info: 'Rookery.api_again' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rookery.api_again

/-- info: 'Rookery.api_reused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rookery.api_reused

/-- info: 'Rookery.router_requires_auth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rookery.router_requires_auth

/-- info: 'Rookery.router_enforces_csrf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rookery.router_enforces_csrf

/-- info: 'Rookery.hashSignUp_hashes_password' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rookery.hashSignUp_hashes_password

/-- info: 'Rookery.checkLogIn_against_stored' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rookery.checkLogIn_against_stored
