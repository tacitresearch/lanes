import Lanes.Proofs
import Proofs.Checked
import Proofs.Web

/-!
The axiom gate: each headline theorem depends only on Lean's three standard axioms. If a `sorry`
or a new axiom reaches one, this file stops compiling.
-/

lanes_gate [
  Shelf.commands_isolated,
  Shelf.Web.commands_as_caller,
  Shelf.cmd_preserves,
  Shelf.first_keeps,
  Shelf.shelfInv_always,
  Shelf.shelfInv_served,
  Shelf.begin_full,
  Shelf.begin_tooManyPending,
  Shelf.PendingBounded.of_member,
  Shelf.begin_stores,
  Shelf.seen_lists,
  Shelf.seen_refuses_already_stored,
  Shelf.seen_missing,
  Shelf.seen_unknown,
  Shelf.delete_removes,
  Shelf.delete_queues_object_delete,
  Shelf.delete_queues_fresh,
  Shelf.delete_refused,
  Shelf.cmd_deletes_grew,
  Shelf.deleteWorker_preserves,
  Shelf.listed_stored,
  Shelf.claimOAuthState_once,
  Shelf.openSession_stores,
  Shelf.closeSession_commits,
  Shelf.closeSession_revokes,
  Shelf.pruneSessions_preserves,
  Shelf.pruneSessions_takes,
  Shelf.writes_prunes_sessions,
  Shelf.Web.router_routesDisjoint,
  Shelf.Web.router_enforces_csrf,
  Shelf.Web.router_405_on_wrong_method,
  Shelf.Web.router_requires_session,
  Shelf.Web.shelfAuth_session_open,
  Shelf.Web.signOut_revokes_cookie,
  Shelf.Web.signOut_closes_session,
  Shelf.Web.home_shows,
  Shelf.prunePending_preserves,
  Shelf.prunePending_takes,
  Shelf.pendingPrune_spares,
  Shelf.admits_iff,
  Shelf.admits_nil,
  Shelf.Web.memberOf_inj,
  Shelf.Web.signedIn_refuses,
  Shelf.Web.signedIn_admits,
  Shelf.claimOAuthState_replay,
  Shelf.domain_needs_attestation,
  Shelf.writes_prunes_pending,
  Shelf.listed_held_sent
]
