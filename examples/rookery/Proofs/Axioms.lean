import Lanes.Proofs
import Proofs.Domain
import Proofs.Fresh
import Proofs.Web
import Proofs.Service

/-!
The axiom gate: each headline theorem depends only on Lean's three standard
axioms. If a `sorry` or a new axiom reaches one, this file stops compiling.
-/

/-- info: 'Rookery.others_kept' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rookery.others_kept

/-- info: 'Rookery.valid_always' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rookery.valid_always

/-- info: 'Rookery.valid_served' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rookery.valid_served

/-- info: 'Rookery.cmd_preserves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rookery.cmd_preserves

/-- info: 'Rookery.first_keeps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rookery.first_keeps

/-- info: 'Rookery.logIn_against' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rookery.logIn_against

/-- info: 'Rookery.logIn_locked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rookery.logIn_locked

/-- info: 'Rookery.logIn_right_keeps_failures' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rookery.logIn_right_keeps_failures

/-- info: 'Rookery.pruneFailures_preserves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rookery.pruneFailures_preserves

/-- info: 'Rookery.pruneFailures_takes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rookery.pruneFailures_takes

/-- info: 'Rookery.logInAgainst_current' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rookery.logInAgainst_current

/-- info: 'Rookery.signUp_stores_hash' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rookery.signUp_stores_hash

/-- info: 'Rookery.check_stored' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rookery.check_stored

/-- info: 'Rookery.api_again' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rookery.api_again

/-- info: 'Rookery.api_reused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rookery.api_reused

/-- info: 'Rookery.Web.router_requires_auth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rookery.Web.router_requires_auth

/-- info: 'Rookery.Web.router_enforces_csrf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rookery.Web.router_enforces_csrf

/-- info: 'Rookery.valid_ofApp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rookery.valid_ofApp

/-- info: 'Rookery.Web.api_commands_as_token' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rookery.Web.api_commands_as_token

/-- info: 'Rookery.Web.profile_confidential' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rookery.Web.profile_confidential

/-- info: 'Rookery.Web.router_routesDisjoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rookery.Web.router_routesDisjoint

/-- info: 'Rookery.Web.router_405_on_wrong_method' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rookery.Web.router_405_on_wrong_method

/-- info: 'Rookery.Web.home_shows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rookery.Web.home_shows

/-- info: 'Rookery.signUp_commits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rookery.signUp_commits

/-- info: 'Rookery.logIn_commits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rookery.logIn_commits

/-- info: 'Rookery.logOut_commits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rookery.logOut_commits

/-- info: 'Rookery.newToken_commits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rookery.newToken_commits

/-- info: 'Rookery.newToken_person' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rookery.newToken_person

/-- info: 'Rookery.webAct_post_commits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rookery.webAct_post_commits

/-- info: 'Rookery.webAct_follow_commits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rookery.webAct_follow_commits

/-- info: 'Rookery.webAct_delete_commits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rookery.webAct_delete_commits

/-- info: 'Rookery.webAct_unfollow_commits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rookery.webAct_unfollow_commits

/-- info: 'Rookery.api_post_commits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rookery.api_post_commits

/-- info: 'Rookery.api_follow_commits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rookery.api_follow_commits

/-- info: 'Rookery.api_delete_commits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rookery.api_delete_commits

/-- info: 'Rookery.api_unfollow_commits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rookery.api_unfollow_commits

/-- info: 'Rookery.Web.timeline_confidential' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rookery.Web.timeline_confidential

/-- info: 'Rookery.Web.home_confidential' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rookery.Web.home_confidential

/-- info: 'Rookery.Web.api_timeline_confidential' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rookery.Web.api_timeline_confidential

/-- info: 'Rookery.Web.api_profile_confidential' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rookery.Web.api_profile_confidential

/-- info: 'Rookery.Web.browser_session_open' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rookery.Web.browser_session_open

/-- info: 'Rookery.Web.api_admits_token_member' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rookery.Web.api_admits_token_member

/-- info: 'Rookery.Web.browser_commands_as_session_member' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rookery.Web.browser_commands_as_session_member
