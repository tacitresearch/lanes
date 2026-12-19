import Lanes.Proofs
import Proofs.Domain
import Proofs.Fresh
import Proofs.Web
import Proofs.Service

/-!
The axiom gate: each headline theorem depends only on Lean's three standard
axioms. If a `sorry` or a new axiom reaches one, this file stops compiling.
-/

lanes_gate [
  Rookery.others_kept,
  Rookery.valid_always,
  Rookery.valid_served,
  Rookery.cmd_preserves,
  Rookery.first_keeps,
  Rookery.logIn_against,
  Rookery.logIn_locked,
  Rookery.logIn_right_keeps_failures,
  Rookery.pruneFailures_preserves,
  Rookery.pruneFailures_takes,
  Rookery.pruneSessions_preserves,
  Rookery.pruneSessions_takes,
  Rookery.writes_prunes_sessions,
  Rookery.logInAgainst_current,
  Rookery.signUp_stores_hash,
  Rookery.check_stored,
  Rookery.api_again,
  Rookery.api_reused,
  Rookery.Web.router_requires_auth,
  Rookery.Web.router_enforces_csrf,
  Rookery.valid_ofApp,
  Rookery.Web.api_commands_as_token,
  Rookery.Web.profile_confidential,
  Rookery.Web.router_routesDisjoint,
  Rookery.Web.router_405_on_wrong_method,
  Rookery.Web.home_shows,
  Rookery.signUp_commits,
  Rookery.logIn_commits,
  Rookery.logOut_commits,
  Rookery.newToken_commits,
  Rookery.newToken_person,
  Rookery.webAct_post_commits,
  Rookery.webAct_follow_commits,
  Rookery.webAct_delete_commits,
  Rookery.webAct_unfollow_commits,
  Rookery.api_post_commits,
  Rookery.api_follow_commits,
  Rookery.api_delete_commits,
  Rookery.api_unfollow_commits,
  Rookery.Web.timeline_confidential,
  Rookery.Web.home_confidential,
  Rookery.Web.api_timeline_confidential,
  Rookery.Web.api_profile_confidential,
  Rookery.Web.browser_session_open,
  Rookery.Web.api_admits_token_member,
  Rookery.Web.browser_commands_as_session_member
]
