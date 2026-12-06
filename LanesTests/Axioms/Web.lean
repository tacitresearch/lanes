/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lanes.Semantics
import Lanes.Web.Html.SanitizeSound
import Lanes.Web.Http.WebSocketSound
import Lanes.Web.Http.WebSocketSessionSound

/-! The axiom gate (see `LanesTests/Axioms.lean`) for the theorems of `Lanes/Web/`. -/

-- Lanes.Web.Auth.Callback
/-- info: 'Lanes.OAuth.Callback.arrived_ok_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.OAuth.Callback.arrived_ok_iff

/-- info: 'Lanes.OAuth.Callback.arrived_denied' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.OAuth.Callback.arrived_denied

/-- info: 'Lanes.OAuth.Callback.known_ok_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.OAuth.Callback.known_ok_iff

/-- info: 'Lanes.OAuth.Callback.done_ok_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.OAuth.Callback.done_ok_iff

/-- info: 'Lanes.OAuth.Callback.done_used' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.OAuth.Callback.done_used

/-- info: 'Lanes.OAuth.Callback.accepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.OAuth.Callback.accepted

/-- info: 'Lanes.OAuth.Callback.claim_ok_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.OAuth.Callback.claim_ok_iff

/-- info: 'Lanes.OAuth.Callback.accepted_of_claim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.OAuth.Callback.accepted_of_claim

-- Lanes.Web.Auth.IdToken
/-- info: 'Lanes.OAuth.IdToken.Accepted.issuer' does not depend on any axioms -/
#guard_msgs in #print axioms Lanes.OAuth.IdToken.Accepted.issuer

/-- info: 'Lanes.OAuth.IdToken.Accepted.audience' does not depend on any axioms -/
#guard_msgs in #print axioms Lanes.OAuth.IdToken.Accepted.audience

/-- info: 'Lanes.OAuth.IdToken.Accepted.authorizedParty' does not depend on any axioms -/
#guard_msgs in #print axioms Lanes.OAuth.IdToken.Accepted.authorizedParty

/-- info: 'Lanes.OAuth.IdToken.Accepted.nonce' does not depend on any axioms -/
#guard_msgs in #print axioms Lanes.OAuth.IdToken.Accepted.nonce

/-- info: 'Lanes.OAuth.IdToken.Accepted.started' does not depend on any axioms -/
#guard_msgs in #print axioms Lanes.OAuth.IdToken.Accepted.started

/-- info: 'Lanes.OAuth.IdToken.Accepted.unexpired' does not depend on any axioms -/
#guard_msgs in #print axioms Lanes.OAuth.IdToken.Accepted.unexpired

/-- info: 'Lanes.OAuth.DisplayName.length_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.OAuth.DisplayName.length_le

/-- info: 'Lanes.OAuth.IdToken.check_ok_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.OAuth.IdToken.check_ok_iff

/-- info: 'Lanes.OAuth.IdToken.verify_accepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.OAuth.IdToken.verify_accepted

/-- info: 'Lanes.OAuth.IdToken.accept_ok_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.OAuth.IdToken.accept_ok_iff

-- Lanes.Web.Auth.Jose
/-- info: 'Lanes.Jose.Alg.parse?_eq_some' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Jose.Alg.parse?_eq_some

/-- info: 'Lanes.Jose.readHeader_alg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Jose.readHeader_alg

/-- info: 'Lanes.Jose.Compact.read_alg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Jose.Compact.read_alg

/-- info: 'Lanes.Jose.verify_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Jose.verify_ok

/-- info: 'Lanes.Jose.Compact.verify_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Jose.Compact.verify_ok

-- Lanes.Web.Auth.Login
/-- info: 'Lanes.Auth.Attempts.bounded_fail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Auth.Attempts.bounded_fail

/-- info: 'Lanes.Auth.Attempts.bounded_succeed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Auth.Attempts.bounded_succeed

/-- info: 'Lanes.Auth.Attempts.fail_repeat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Auth.Attempts.fail_repeat

/-- info: 'Lanes.Auth.Attempts.locked_unlock_repeat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Auth.Attempts.locked_unlock_repeat

/-- info: 'Lanes.Auth.Attempts.locked_stays' depends on axioms: [propext] -/
#guard_msgs in #print axioms Lanes.Auth.Attempts.locked_stays

-- Lanes.Web.Auth.OAuth
/-- info: 'Lanes.OAuth.same_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.OAuth.same_iff

/-- info: 'Lanes.OAuth.check_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.OAuth.check_ok

/-- info: 'Lanes.OAuth.Used.length_claim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.OAuth.Used.length_claim

/-- info: 'Lanes.OAuth.Used.claim_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.OAuth.Used.claim_ok

/-- info: 'Lanes.OAuth.Used.claim_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.OAuth.Used.claim_holds

/-- info: 'Lanes.OAuth.Used.claim_ok_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.OAuth.Used.claim_ok_holds

/-- info: 'Lanes.OAuth.Used.accepted_later' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.OAuth.Used.accepted_later

/-- info: 'Lanes.OAuth.Used.accepted_once' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.OAuth.Used.accepted_once

/-- info: 'Lanes.OAuth.Identity.under_cons' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.OAuth.Identity.under_cons

/-- info: 'Lanes.OAuth.Keys.lookup_fetch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.OAuth.Keys.lookup_fetch

/-- info: 'Lanes.OAuth.Keys.no_fetch_within' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.OAuth.Keys.no_fetch_within

/-- info: 'Lanes.OAuth.Keys.claim_once' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.OAuth.Keys.claim_once

-- Lanes.Web.Auth.Password
/-- info: 'Lanes.Auth.Phc.parse?_encode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Auth.Phc.parse?_encode

/-- info: 'Lanes.Auth.Stored.read?_text' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Auth.Stored.read?_text

/-- info: 'Lanes.Auth.Password.verify_hash' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Auth.Password.verify_hash

/-- info: 'Lanes.Auth.Password.verify_phc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Auth.Password.verify_phc

-- Lanes.Web.Auth.RowsSound
/-- info: 'Lanes.Auth.Rows.Failures.bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Auth.Rows.Failures.bounded

/-- info: 'Lanes.Auth.Rows.Failures.failed_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Auth.Rows.Failures.failed_run

/-- info: 'Lanes.Auth.Rows.Failures.kept' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Auth.Rows.Failures.kept

/-- info: 'Lanes.Auth.Rows.Failures.locked_unlock_failed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Auth.Rows.Failures.locked_unlock_failed

/-- info: 'Lanes.Auth.Rows.Failures.locked_stays' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Auth.Rows.Failures.locked_stays

/-- info: 'Lanes.Auth.Rows.Failures.lock_expires' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Auth.Rows.Failures.lock_expires

/-- info: 'Lanes.Auth.Rows.Sessions.accepts_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Auth.Rows.Sessions.accepts_run

/-- info: 'Lanes.Auth.Rows.Sessions.closed_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Auth.Rows.Sessions.closed_run

/-- info: 'Lanes.Auth.Rows.Sessions.over_refused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Auth.Rows.Sessions.over_refused

/-- info: 'Lanes.Auth.Rows.Sessions.accepts_reads' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Auth.Rows.Sessions.accepts_reads

-- Lanes.Web.Auth.Token
/-- info: 'Lanes.Auth.verify_sign' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Auth.verify_sign

/-- info: 'Lanes.Auth.checkForm_formToken' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Auth.checkForm_formToken

/-- info: 'Lanes.Auth.verify_expired' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Auth.verify_expired

/-- info: 'Lanes.Auth.verify_rotate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Auth.verify_rotate

-- Lanes.Web.Auth.TokenSound
/-- info: 'Lanes.Auth.verify_eq_some' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Auth.verify_eq_some

/-- info: 'Lanes.Auth.message_inj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Auth.message_inj

/-- info: 'Lanes.Auth.verify_sign_other' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Auth.verify_sign_other

/-- info: 'Lanes.Auth.checkForm_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Auth.checkForm_iff

/-- info: 'Lanes.Auth.checkForm_other' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Auth.checkForm_other

/-- info: 'Lanes.Auth.formMessage_inj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Auth.formMessage_inj

/-- info: 'Lanes.Auth.formMessage_ne_message' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Auth.formMessage_ne_message

/-- info: 'Lanes.Auth.frame_append_inj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Auth.frame_append_inj

/-- info: 'Lanes.Auth.boxAd_inj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Auth.boxAd_inj

/-- info: 'Lanes.Auth.boxNonceInput_inj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Auth.boxNonceInput_inj

/-- info: 'Lanes.Auth.boxNonceInput_boxAd_inj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Auth.boxNonceInput_boxAd_inj

/-- info: 'Lanes.Auth.boxNonceInput_ne_message' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Auth.boxNonceInput_ne_message

-- Lanes.Web.Html.Basic
/-- info: 'Lanes.Html.escape_safe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Html.escape_safe

-- Lanes.Web.Html.SanitizeSound
/-- info: 'Lanes.Html.sanitize_safe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Html.sanitize_safe

/-- info: 'Lanes.Html.lex_sanitize' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Html.lex_sanitize

-- Lanes.Web.Html.BasicSound
/-- info: 'Lanes.Html.lex_render' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Html.lex_render

/-- info: 'Lanes.Html.nameChar_safe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Html.nameChar_safe

/-- info: 'Lanes.Html.mem_safeName' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Html.mem_safeName

/-- info: 'Lanes.Html.render_void' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Html.render_void

/-- info: 'Lanes.Html.safeUrl_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Html.safeUrl_eq

/-- info: 'Lanes.Html.safeUrl_scheme' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Html.safeUrl_scheme

-- Lanes.Web.Html.HtmxSound
/-- info: 'Lanes.Hx.methodAttr_inj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Hx.methodAttr_inj

/-- info: 'Lanes.Hx.request_match?' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Hx.request_match?

/-- info: 'Lanes.Hx.mem_eventName' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Hx.mem_eventName

/-- info: 'Lanes.Hx.eventName_plain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Hx.eventName_plain

/-- info: 'Lanes.Hx.render_plain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Hx.render_plain

-- Lanes.Web.Http.OffloadSound
/-- info: 'Lanes.Http.Offload.take_isSome' depends on axioms: [propext] -/
#guard_msgs in #print axioms Lanes.Http.Offload.take_isSome

/-- info: 'Lanes.Http.Offload.finish_start' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Offload.finish_start

/-- info: 'Lanes.Http.Offload.finish_lookup' does not depend on any axioms -/
#guard_msgs in #print axioms Lanes.Http.Offload.finish_lookup

/-- info: 'Lanes.Http.Offload.classify_enter' depends on axioms: [propext] -/
#guard_msgs in #print axioms Lanes.Http.Offload.classify_enter

/-- info: 'Lanes.Http.Offload.runs_iff' depends on axioms: [propext] -/
#guard_msgs in #print axioms Lanes.Http.Offload.runs_iff

/-- info: 'Lanes.Http.Offload.World.begin_waits' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Offload.World.begin_waits

/-- info: 'Lanes.Http.Offload.World.sound_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Offload.World.sound_run

/-- info: 'Lanes.Http.Offload.World.step_stopsEntry' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Offload.World.step_stopsEntry

-- Lanes.Web.Http.AcceptSound

/-- info: 'Lanes.Http.Acceptor.place_fewest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Acceptor.place_fewest

/-- info: 'Lanes.Http.Acceptor.step_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Acceptor.step_sound

/-- info: 'Lanes.Http.Acceptor.run_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Acceptor.run_sound

/-- info: 'Lanes.Http.Acceptor.place_room' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Acceptor.place_room

/-- info: 'Lanes.Http.Acceptor.settle_taken' does not depend on any axioms -/
#guard_msgs in #print axioms Lanes.Http.Acceptor.settle_taken

/-- info: 'Lanes.Http.Acceptor.place_some' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Acceptor.place_some

/-- info: 'Lanes.Http.Acceptor.decide_refuse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Acceptor.decide_refuse

/-- info: 'Lanes.Http.Acceptor.place_balanced' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Acceptor.place_balanced

-- Lanes.Web.Http.Gate

/-- info: 'Lanes.Http.Gate.admit_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Gate.admit_bounded

/-- info: 'Lanes.Http.Gate.receive_bounded' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Gate.receive_bounded

/-- info: 'Lanes.Http.Gate.expire_bounded' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Gate.expire_bounded

/-- info: 'Lanes.Http.Gate.admit_arrive' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Gate.admit_arrive

/-- info: 'Lanes.Http.Gate.admit_refused' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Gate.admit_refused

/-- info: 'Lanes.Http.Gate.receive_absent' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Gate.receive_absent

-- Lanes.Web.Http.GateSound

/-- info: 'Lanes.Http.Gate.Pending.holds_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Gate.Pending.holds_empty

/-- info: 'Lanes.Http.Gate.Pending.admit_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Gate.Pending.admit_holds

/-- info: 'Lanes.Http.Gate.Pending.receive_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Gate.Pending.receive_holds

/-- info: 'Lanes.Http.Gate.Pending.expire_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Gate.Pending.expire_holds

/-- info: 'Lanes.Http.Gate.Pending.Holds.size_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Gate.Pending.Holds.size_le

-- Lanes.Web.Http.Basic
/-- info: 'Lanes.Http.parseForm_encodeForm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.parseForm_encodeForm

/-- info: 'Lanes.Http.Request.param?_eq_lookup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Request.param?_eq_lookup

/-- info: 'Lanes.Http.Request.header?_eq_lookup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Request.header?_eq_lookup

/-- info: 'Lanes.Http.Request.field?_eq_lookup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Request.field?_eq_lookup

/-- info: 'Lanes.Http.Request.form_encodeForm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Request.form_encodeForm

-- Lanes.Web.Http.ConnSound
/-- info: 'Lanes.Http.Conn.wantsInput_room' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms Lanes.Http.Conn.wantsInput_room

/-- info: 'Lanes.Http.Conn.wantsInput_watching' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms Lanes.Http.Conn.wantsInput_watching

/-- info: 'Lanes.Http.Conn.run_writes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Conn.run_writes

/-- info: 'Lanes.Http.Conn.run_submits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Conn.run_submits

/-- info: 'Lanes.Http.Conn.run_buffer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Conn.run_buffer

/-- info: 'Lanes.Http.Conn.run_slots' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Conn.run_slots

/-- info: 'Lanes.Http.Conn.step_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Conn.step_closed

/-- info: 'Lanes.Http.Conn.step_notReading' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Conn.step_notReading

/-- info: 'Lanes.Http.Conn.step_reading' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Conn.step_reading

/-- info: 'Lanes.Http.Conn.step_tick' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Conn.step_tick

/-- info: 'Lanes.Http.Conn.answer_ignored' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Conn.answer_ignored

/-- info: 'Lanes.Http.Conn.answer_waiting' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Conn.answer_waiting

/-- info: 'Lanes.Http.Conn.step_submit_read' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Conn.step_submit_read

/-- info: 'Lanes.Http.Conn.sendable_writable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Conn.sendable_writable

/-- info: 'Lanes.Http.Conn.read_encode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Conn.read_encode

/-- info: 'Lanes.Http.Conn.sendable_date' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Conn.sendable_date

/-- info: 'Lanes.Http.Conn.step_refused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Conn.step_refused

/-- info: 'Lanes.Http.Conn.take_refused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Conn.take_refused

/-- info: 'Lanes.Http.Conn.expire_refused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Conn.expire_refused

/-- info: 'Lanes.Http.Conn.look_more_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Conn.look_more_iff

/-- info: 'Lanes.Http.Conn.look_more' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Conn.look_more

/-- info: 'Lanes.Http.Conn.look_rest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Conn.look_rest

/-- info: 'Lanes.Http.Conn.step_remembers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Conn.step_remembers

/-- info: 'Lanes.Http.Conn.run_remembers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Conn.run_remembers

/-- info: 'Lanes.Http.Conn.Count.admit_le' depends on axioms: [propext] -/
#guard_msgs in #print axioms Lanes.Http.Conn.Count.admit_le

/-- info: 'Lanes.Http.Conn.Count.admit_stopping' depends on axioms: [propext] -/
#guard_msgs in #print axioms Lanes.Http.Conn.Count.admit_stopping

/-- info: 'Lanes.Http.Conn.read_streamed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Conn.read_streamed

/-- info: 'Lanes.Http.Conn.respond_opens' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Conn.respond_opens

/-- info: 'Lanes.Http.Conn.respond_ignored' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Conn.respond_ignored

/-- info: 'Lanes.Http.Conn.respond_upgrading' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Conn.respond_upgrading

/-- info: 'Lanes.Http.Conn.flushSwitch_switch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Conn.flushSwitch_switch

/-- info: 'Lanes.Http.Conn.pulled_part' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Conn.pulled_part

/-- info: 'Lanes.Http.Conn.pulled_ignored' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Conn.pulled_ignored

/-- info: 'Lanes.Http.Conn.pulled_large' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Conn.pulled_large

/-- info: 'Lanes.Http.Conn.flushStream_ended' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms Lanes.Http.Conn.flushStream_ended

/-- info: 'Lanes.Http.Conn.step_ended_events' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Conn.step_ended_events

/-- info: 'Lanes.Http.Conn.step_ending' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Conn.step_ending

/-- info: 'Lanes.Http.Conn.step_stop_ending' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Conn.step_stop_ending

/-- info: 'Lanes.Http.Conn.step_responded_ending_events' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Conn.step_responded_ending_events

/-- info: 'Lanes.Http.Conn.step_responded_ending_bytes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Conn.step_responded_ending_bytes

/-- info: 'Lanes.Http.Conn.flushStream_going' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Conn.flushStream_going

/-- info: 'Lanes.Http.Conn.pump_piece' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Conn.pump_piece

/-- info: 'Lanes.Http.Conn.gather_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Conn.gather_length

/-- info: 'Lanes.Http.Conn.run_handed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Conn.run_handed

/-- info: 'Lanes.Http.Conn.wakeStream_bounded' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms Lanes.Http.Conn.wakeStream_bounded

/-- info: 'Lanes.Http.Conn.wakeStream_remembers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Conn.wakeStream_remembers

/-- info: 'Lanes.Http.Stream.msg?_of_tokens' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Stream.msg?_of_tokens

/-- info: 'Lanes.Http.Stream.msg?_piece' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Stream.msg?_piece

/-- info: 'Lanes.Http.Stream.msg?_pull' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Stream.msg?_pull

/-- info: 'Lanes.Http.Stream.msg?_abort' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Stream.msg?_abort

-- Lanes.Web.Http.CookieSound
/-- info: 'Lanes.Http.readSetCookie_header' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.readSetCookie_header

/-- info: 'Lanes.Http.setCookie_read' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.setCookie_read

/-- info: 'Lanes.Http.parseCookies_cookieHeader' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.parseCookies_cookieHeader

/-- info: 'Lanes.Http.Request.sameOrigin_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Request.sameOrigin_iff

/-- info: 'Lanes.Http.Request.bodyWithin_iff' depends on axioms: [propext] -/
#guard_msgs in #print axioms Lanes.Http.Request.bodyWithin_iff

-- Lanes.Web.Http.HubSound
/-- info: 'Lanes.Http.Hub.State.Within.empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Hub.State.Within.empty

/-- info: 'Lanes.Http.Hub.State.Consistent.empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Hub.State.Consistent.empty

/-- info: 'Lanes.Http.Hub.State.subscribe_within' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Hub.State.subscribe_within

/-- info: 'Lanes.Http.Hub.State.subscribe_consistent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Hub.State.subscribe_consistent

/-- info: 'Lanes.Http.Hub.State.subscribe_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Hub.State.subscribe_mem

/-- info: 'Lanes.Http.Hub.State.unsubscribe_within' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Hub.State.unsubscribe_within

/-- info: 'Lanes.Http.Hub.State.unsubscribe_consistent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Hub.State.unsubscribe_consistent

/-- info: 'Lanes.Http.Hub.State.unsubscribe_not_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Hub.State.unsubscribe_not_mem

/-- info: 'Lanes.Http.Hub.State.leave_within' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Hub.State.leave_within

/-- info: 'Lanes.Http.Hub.State.leave_consistent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Hub.State.leave_consistent

/-- info: 'Lanes.Http.Hub.State.leave_not_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Hub.State.leave_not_mem

/-- info: 'Lanes.Http.Hub.State.leave_other' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Hub.State.leave_other

/-- info: 'Lanes.Http.Hub.Mailboxes.Bounded.empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Hub.Mailboxes.Bounded.empty

/-- info: 'Lanes.Http.Hub.Mailboxes.push_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Hub.Mailboxes.push_bounded

/-- info: 'Lanes.Http.Hub.Mailboxes.push_isolates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Hub.Mailboxes.push_isolates

/-- info: 'Lanes.Http.Hub.Mailboxes.remove_isolates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Hub.Mailboxes.remove_isolates

-- Lanes.Web.Http.Grammar
/-- info: 'Lanes.Http.visible_of_tokenChar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.visible_of_tokenChar

/-- info: 'Lanes.Http.plain_of_visible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.plain_of_visible

-- Lanes.Web.Http.Ops
/-- info: 'Lanes.Http.Ops.route?_default' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Ops.route?_default

/-- info: 'Lanes.Http.Ops.route?_some' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Ops.route?_some

/-- info: 'Lanes.Http.Ops.allows_eq_true' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Ops.allows_eq_true

/-- info: 'Lanes.Http.Ops.route?_metrics' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Ops.route?_metrics

/-- info: 'Lanes.Http.Ops.route?_metrics_loopback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Ops.route?_metrics_loopback

/-- info: 'Lanes.Http.Ops.route?_hidden' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Ops.route?_hidden

/-- info: 'Lanes.Http.Ops.route?_peer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Ops.route?_peer

/-- info: 'Lanes.Http.Ops.answer_ready' depends on axioms: [propext] -/
#guard_msgs in #print axioms Lanes.Http.Ops.answer_ready

/-- info: 'Lanes.Http.Ops.lookup_bumpKey' depends on axioms: [propext] -/
#guard_msgs in #print axioms Lanes.Http.Ops.lookup_bumpKey

/-- info: 'Lanes.Http.Ops.RequestId.accept?_eq_some' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Ops.RequestId.accept?_eq_some

/-- info: 'Lanes.Http.Ops.RequestId.accept?_ofBytes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Ops.RequestId.accept?_ofBytes

/-- info: 'Lanes.Http.Ops.RequestId.header_tag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Ops.RequestId.header_tag

/-- info: 'Lanes.Http.Ops.route?_allowed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Ops.route?_allowed

-- Lanes.Web.Http.OpsSound
/-- info: 'Lanes.Http.Ops.Access.parse_line' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Ops.Access.parse_line

/-- info: 'Lanes.Http.Ops.Access.oneLine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Ops.Access.oneLine

/-- info: 'Lanes.Http.Ops.Refused.parse_line' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Ops.Refused.parse_line

/-- info: 'Lanes.Http.Ops.Refused.oneLine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Ops.Refused.oneLine

-- Lanes.Web.Http.ReadRequestSound
/-- info: 'Lanes.Http.findL_lines' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.findL_lines

/-- info: 'Lanes.Http.Request.read_extract' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Request.read_extract

/-- info: 'Lanes.Http.Request.read_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Request.read_append

/-- info: 'Lanes.Http.Request.scanHead_more' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Request.scanHead_more

/-- info: 'Lanes.Http.Request.scanHead_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Request.scanHead_holds

/-- info: 'Lanes.Http.Request.Chunked.Holds.more' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Request.Chunked.Holds.more

/-- info: 'Lanes.Http.Request.Chunked.Holds.next' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Request.Chunked.Holds.next

/-- info: 'Lanes.Http.Request.read_more' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Request.read_more

/-- info: 'Lanes.Http.Request.read_done' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Request.read_done

/-- info: 'Lanes.Http.Request.read_wire' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Request.read_wire

/-- info: 'Lanes.Http.Request.read_wire_extract' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Request.read_wire_extract

/-- info: 'Lanes.Http.Request.readHead_headWire' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Request.readHead_headWire

/-- info: 'Lanes.Http.Request.read_lengthAndCoding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Request.read_lengthAndCoding

/-- info: 'Lanes.Http.Request.read_twoLengths' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Request.read_twoLengths

/-- info: 'Lanes.Http.Request.read_blankInName' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Request.read_blankInName

/-- info: 'Lanes.Http.Request.read_fold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Request.read_fold

/-- info: 'Lanes.Http.Request.read_bareCR' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Request.read_bareCR

/-- info: 'Lanes.Http.Request.read_bareLF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Request.read_bareLF

/-- info: 'Lanes.Http.Request.read_badChunkSize' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Request.read_badChunkSize

/-- info: 'Lanes.Http.Request.readHead_tokens' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Request.readHead_tokens

/-- info: 'Lanes.Http.Request.read_tokens' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Request.read_tokens

-- Lanes.Web.Http.Route
/-- info: 'Lanes.Http.Route.match?_link' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Route.match?_link

-- Lanes.Web.Http.RouteSound
/-- info: 'Lanes.Http.Slug.ofString?_text' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Slug.ofString?_text

/-- info: 'Lanes.Http.Slug.ofString?_eq_some' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Slug.ofString?_eq_some

/-- info: 'Lanes.Http.Route.link_target' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Route.link_target

/-- info: 'Lanes.Http.Route.match?_target' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Route.match?_target

/-- info: 'Lanes.Http.dispatch_eq_some' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.dispatch_eq_some

/-- info: 'Lanes.Http.dispatch_eq_none' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.dispatch_eq_none

/-- info: 'Lanes.Http.dispatch_link' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.dispatch_link

-- Lanes.Web.Http.SseSound
/-- info: 'Lanes.Http.Sse.parse_written' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Sse.parse_written

/-- info: 'Lanes.Http.Sse.Event.ofResponse_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Sse.Event.ofResponse_valid

-- Lanes.Web.Http.SigV4Sound
/-- info: 'Lanes.SigV4.encode_chunks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.SigV4.encode_chunks

/-- info: 'Lanes.SigV4.decodePath_canonicalPath' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.SigV4.decodePath_canonicalPath

/-- info: 'Lanes.SigV4.sortQuery_perm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.SigV4.sortQuery_perm

/-- info: 'Lanes.SigV4.sortQuery_sorted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.SigV4.sortQuery_sorted

/-- info: 'Lanes.SigV4.canonicalQuery_sortQuery' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.SigV4.canonicalQuery_sortQuery

/-- info: 'Lanes.SigV4.canonicalHeaders_sorted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.SigV4.canonicalHeaders_sorted

/-- info: 'Lanes.SigV4.mem_canonicalHeaders' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.SigV4.mem_canonicalHeaders

/-- info: 'Lanes.SigV4.canonicalHeaders_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.SigV4.canonicalHeaders_lower

/-- info: 'Lanes.SigV4.target_sign' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.SigV4.target_sign

-- Lanes.Web.Http.Waiting
/-- info: 'Lanes.Http.Waiting.exec_handed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Waiting.exec_handed

/-- info: 'Lanes.Http.Waiting.exec_handed_nodup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Waiting.exec_handed_nodup

/-- info: 'Lanes.Http.Waiting.exec_waiting' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Waiting.exec_waiting

/-- info: 'Lanes.Http.Waiting.exec_answered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Waiting.exec_answered

/-- info: 'Lanes.Http.Waiting.exec_drain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Waiting.exec_drain

-- Lanes.Web.Http.Wire
/-- info: 'Lanes.Http.Request.fields_framing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Request.fields_framing

/-- info: 'Lanes.Http.Request.head_plain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Request.head_plain

/-- info: 'Lanes.Http.Request.fields_token' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Request.fields_token

/-- info: 'Lanes.Http.Request.target_visible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Request.target_visible

/-- info: 'Lanes.Http.Response.read_ended' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Response.read_ended

/-- info: 'Lanes.Http.Request.headOnly_plain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Request.headOnly_plain

/-- info: 'Lanes.Http.Response.readHead_ended' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Response.readHead_ended

-- Lanes.Web.Http.WebSocketSound
/-- info: 'Lanes.WebSocket.decode_encode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.WebSocket.decode_encode

/-- info: 'Lanes.WebSocket.applyMask_applyMask' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.WebSocket.applyMask_applyMask

-- Lanes.Web.Http.WireSound
/-- info: 'Lanes.Http.Response.read_more' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Response.read_more

/-- info: 'Lanes.Http.Response.read_some' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Response.read_some

/-- info: 'Lanes.Http.Response.read_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Response.read_append

/-- info: 'Lanes.Http.Response.Seen.holds_start' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Response.Seen.holds_start

/-- info: 'Lanes.Http.Response.resume_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Response.resume_holds

/-- info: 'Lanes.Http.Response.resume_read' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Response.resume_read

/-- info: 'Lanes.Http.Response.look_more_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Response.look_more_iff

/-- info: 'Lanes.Http.Response.Reader.receive_read' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Response.Reader.receive_read

/-- info: 'Lanes.Http.Response.read_wire' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Response.read_wire

/-- info: 'Lanes.Http.Response.read_wire_extract' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Response.read_wire_extract

/-- info: 'Lanes.Http.Response.read_wireChunked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Response.read_wireChunked

/-- info: 'Lanes.Http.Response.read_wireChunked_extract' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Response.read_wireChunked_extract

/-- info: 'Lanes.Http.Response.read_wireAfter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Response.read_wireAfter

/-- info: 'Lanes.Http.Response.read_wireAfter_extract' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Response.read_wireAfter_extract

/-- info: 'Lanes.Http.Response.read_wireToEnd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Response.read_wireToEnd

/-- info: 'Lanes.Http.Response.read_wireToEnd_open' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Response.read_wireToEnd_open

-- Lanes.Web.Http.WebSocketSessionSound
/-- info: 'Lanes.WebSocket.size_closePayload' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.WebSocket.size_closePayload

/-- info: 'Lanes.WebSocket.Conn.receive_sends' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.WebSocket.Conn.receive_sends

/-- info: 'Lanes.WebSocket.Session.step_writes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.WebSocket.Session.step_writes

/-- info: 'Lanes.WebSocket.Session.step_submits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.WebSocket.Session.step_submits

/-- info: 'Lanes.WebSocket.Session.step_withSystem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.WebSocket.Session.step_withSystem

/-- info: 'Lanes.WebSocket.msg?_of_tokens' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.WebSocket.msg?_of_tokens

/-- info: 'Lanes.WebSocket.msg?_message' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.WebSocket.msg?_message

/-- info: 'Lanes.WebSocket.msg?_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.WebSocket.msg?_closed

/-- info: 'Lanes.WebSocket.Session.fragments_carries' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.WebSocket.Session.fragments_carries

/-- info: 'Lanes.WebSocket.Session.start_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.WebSocket.Session.start_inv

/-- info: 'Lanes.WebSocket.Session.step_pushed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.WebSocket.Session.step_pushed

/-- info: 'Lanes.WebSocket.Session.step_pushed_full' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.WebSocket.Session.step_pushed_full

/-- info: 'Lanes.WebSocket.Session.start_outboxBounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.WebSocket.Session.start_outboxBounded

/-- info: 'Lanes.WebSocket.Session.step_outboxBounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.WebSocket.Session.step_outboxBounded

/-- info: 'Lanes.WebSocket.Session.step_write_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.WebSocket.Session.step_write_bounded

/-- info: 'Lanes.WebSocket.Session.stepTyped_writes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.WebSocket.Session.stepTyped_writes

-- Lanes.Web.Http.MultipartSound
/-- info: 'Lanes.Multipart.parse_write' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Multipart.parse_write

/-- info: 'Lanes.Multipart.parse_tooLarge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Multipart.parse_tooLarge

/-- info: 'Lanes.Multipart.length_le_of_parse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Multipart.length_le_of_parse

/-- info: 'Lanes.Multipart.headers_le_of_parse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Multipart.headers_le_of_parse

/-- info: 'Lanes.Multipart.name?_field' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Multipart.name?_field

/-- info: 'Lanes.Multipart.filename?_file' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Multipart.filename?_file

-- Lanes.Web.Http.MediaTypeSound
/-- info: 'Lanes.MediaType.parse_format' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.MediaType.parse_format

/-- info: 'Lanes.MediaType.parse_format_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.MediaType.parse_format_eq

/-- info: 'Lanes.MediaType.parse_print' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.MediaType.parse_print

/-- info: 'Lanes.MediaType.isQdtext_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.MediaType.isQdtext_of

/-- info: 'Lanes.MediaType.quoted_esc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.MediaType.quoted_esc
-- Lanes.Web.Http.Shutdown
/-- info: 'Lanes.Http.Shutdown.step_signal' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms Lanes.Http.Shutdown.step_signal

/-- info: 'Lanes.Http.Shutdown.step_stopping' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms Lanes.Http.Shutdown.step_stopping

/-- info: 'Lanes.Http.Shutdown.step_stop' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms Lanes.Http.Shutdown.step_stop

/-- info: 'Lanes.Http.Shutdown.step_deadline' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms Lanes.Http.Shutdown.step_deadline

-- Lanes.Web.Http.LiveWireSound
/-- info: 'Lanes.Http.Live.within_meets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Live.within_meets

/-- info: 'Lanes.Http.Live.covered_touches' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Live.covered_touches

/-- info: 'Lanes.Http.Live.next_changed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Live.next_changed

/-- info: 'Lanes.Http.Live.next_refused' depends on axioms: [propext] -/
#guard_msgs in #print axioms Lanes.Http.Live.next_refused

/-- info: 'Lanes.Http.Live.next_some' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Live.next_some

/-- info: 'Lanes.Http.Live.stream_fits' does not depend on any axioms -/
#guard_msgs in #print axioms Lanes.Http.Live.stream_fits

-- Lanes.Web.Http.StreamingSound
/-- info: 'Lanes.Http.Streaming.Heads.lookup_enter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Streaming.Heads.lookup_enter

/-- info: 'Lanes.Http.Streaming.switches_switch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Streaming.switches_switch

/-- info: 'Lanes.Http.Streaming.switches_some' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Streaming.switches_some

/-- info: 'Lanes.Http.Streaming.Heads.mem_enter' depends on axioms: [propext] -/
#guard_msgs in #print axioms Lanes.Http.Streaming.Heads.mem_enter

/-- info: 'Lanes.Http.Streaming.ask_pull' depends on axioms: [propext] -/
#guard_msgs in #print axioms Lanes.Http.Streaming.ask_pull

/-- info: 'Lanes.Http.Streaming.ask_piece' depends on axioms: [propext] -/
#guard_msgs in #print axioms Lanes.Http.Streaming.ask_piece

/-- info: 'Lanes.Http.Streaming.ask_abort' depends on axioms: [propext] -/
#guard_msgs in #print axioms Lanes.Http.Streaming.ask_abort

/-- info: 'Lanes.Http.Streaming.ask_begin' does not depend on any axioms -/
#guard_msgs in #print axioms Lanes.Http.Streaming.ask_begin

/-- info: 'Lanes.Http.Streaming.ask_submit' does not depend on any axioms -/
#guard_msgs in #print axioms Lanes.Http.Streaming.ask_submit

/-- info: 'Lanes.Http.Streaming.event_pull' does not depend on any axioms -/
#guard_msgs in #print axioms Lanes.Http.Streaming.event_pull

/-- info: 'Lanes.Http.Streaming.event_piece' does not depend on any axioms -/
#guard_msgs in #print axioms Lanes.Http.Streaming.event_piece

/-- info: 'Lanes.Http.Streaming.event_head' does not depend on any axioms -/
#guard_msgs in #print axioms Lanes.Http.Streaming.event_head

/-- info: 'Lanes.Http.Streaming.event_whole' does not depend on any axioms -/
#guard_msgs in #print axioms Lanes.Http.Streaming.event_whole

/-- info: 'Lanes.Http.Streaming.sentDue_taken' depends on axioms: [propext] -/
#guard_msgs in #print axioms Lanes.Http.Streaming.sentDue_taken

/-- info: 'Lanes.Http.Streaming.sentDue_of' depends on axioms: [propext] -/
#guard_msgs in #print axioms Lanes.Http.Streaming.sentDue_of

/-- info: 'Lanes.Http.Streaming.Heads.mem_enter_of' depends on axioms: [propext] -/
#guard_msgs in #print axioms Lanes.Http.Streaming.Heads.mem_enter_of

/-- info: 'Lanes.Http.Streaming.Heads.after_head' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Streaming.Heads.after_head

-- Lanes.Web.Store
/-- info: 'Lanes.Http.Offloaded.result_committed' depends on axioms: [propext] -/
#guard_msgs in #print axioms Lanes.Http.Offloaded.result_committed

/-- info: 'Lanes.Http.Offloaded.result_unavailable' depends on axioms: [propext] -/
#guard_msgs in #print axioms Lanes.Http.Offloaded.result_unavailable

-- Lanes.Web.Http.Flash
/-- info: 'Lanes.Http.Flash.decode_encode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Flash.decode_encode

/-- info: 'Lanes.Http.Flash.decode_encode_expired' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Flash.decode_encode_expired

-- Lanes.Web.Http.Static
/-- info: 'Lanes.Http.Static.serve_non_get' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Static.serve_non_get

/-- info: 'Lanes.Http.Static.respond_not_modified' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Static.respond_not_modified

/-- info: 'Lanes.Http.Static.respond_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Static.respond_ok

-- Lanes.Web.Html.Form
/-- info: 'Lanes.Form.runData_ok_valid' depends on axioms: [propext] -/
#guard_msgs in #print axioms Lanes.Form.runData_ok_valid

-- Lanes.Web.Http.RouteSound
/-- info: 'Lanes.Http.Route.disjoint_of_method' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Route.disjoint_of_method

/-- info: 'Lanes.Http.Route.disjoint_of_pre' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Route.disjoint_of_pre

/-- info: 'Lanes.Http.Route.handle_none_of_disjoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Route.handle_none_of_disjoint

-- Lanes.Web.Http.RouterSound
/-- info: 'Lanes.Http.Router.guard_maxBody' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Router.guard_maxBody

/-- info: 'Lanes.Http.Router.guard_requires_auth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Router.guard_requires_auth

/-- info: 'Lanes.Http.Router.guard_enforces_csrf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Router.guard_enforces_csrf

/-- info: 'Lanes.Http.Router.decide_preflight_no_db' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Router.decide_preflight_no_db

/-- info: 'Lanes.Http.Router.decide_requires_auth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Router.decide_requires_auth

/-- info: 'Lanes.Http.Router.decide_enforces_csrf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Router.decide_enforces_csrf

/-- info: 'Lanes.Http.Router.decide_enforces_maxBody' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Router.decide_enforces_maxBody

/-- info: 'Lanes.Http.Router.endpoint_liveQuery_readOnly' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Router.endpoint_liveQuery_readOnly

/-- info: 'Lanes.Http.Router.endpoint_liveQueryAuth_readOnly' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Router.endpoint_liveQueryAuth_readOnly

/-- info: 'Lanes.Http.Router.endpoint_query_readOnly' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Router.endpoint_query_readOnly

/-- info: 'Lanes.Http.Router.endpoint_queryAuth_readOnly' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Router.endpoint_queryAuth_readOnly

/-- info: 'Lanes.Http.Router.endpoint_static_readOnly' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Router.endpoint_static_readOnly

/-- info: 'Lanes.Http.Router.checkCsrf_none_origin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Router.checkCsrf_none_origin

/-- info: 'Lanes.Http.Router.checkCsrf_bearer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Router.checkCsrf_bearer

/-- info: 'Lanes.Http.Router.checkCsrf_cookie_none_keys' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Router.checkCsrf_cookie_none_keys

/-- info: 'Lanes.Http.Router.checkCsrf_missing_origin_headers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Router.checkCsrf_missing_origin_headers

/-- info: 'Lanes.Http.Router.checkCsrf_anon_none_keys' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Router.checkCsrf_anon_none_keys

/-- info: 'Lanes.Http.Router.checkCsrf_anon_missing_cookie' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Router.checkCsrf_anon_missing_cookie

/-- info: 'Lanes.Http.Router.anonCsrf_verify_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Router.anonCsrf_verify_valid

/-- info: 'Lanes.Http.Router.anonCsrf_verify_expired' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Router.anonCsrf_verify_expired

/-- info: 'Lanes.Http.Router.action_map_readOnly' does not depend on any axioms -/
#guard_msgs in #print axioms Lanes.Http.Router.action_map_readOnly

/-- info: 'Lanes.Http.Router.stripPrefix_eq_some' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Router.stripPrefix_eq_some

/-- info: 'Lanes.Http.Router.endpoint_prefixPath_match?_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Router.endpoint_prefixPath_match?_iff

/-- info: 'Lanes.Http.Router.endpoint_prefixPath_readOnly' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Router.endpoint_prefixPath_readOnly

/-- info: 'Lanes.Http.Router.endpoint_map_readOnly' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Router.endpoint_map_readOnly

-- Lanes.Web.Http.CorsSound
/-- info: 'Lanes.Http.Cors.never_wildcard_with_credentials' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Cors.never_wildcard_with_credentials

/-- info: 'Lanes.Http.Cors.allowList_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Cors.allowList_exact

/-- info: 'Lanes.Http.Cors.duplicate_origin_disallowed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Cors.duplicate_origin_disallowed

/-- info: 'Lanes.Http.Cors.disallowed_origin_unchanged' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Cors.disallowed_origin_unchanged

/-- info: 'Lanes.Http.Cors.preflight_disallowed_forbidden' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Cors.preflight_disallowed_forbidden

-- Lanes.Web.Http.Ops
/-- info: 'Lanes.Http.Ops.TraceParent.accept?_safe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Ops.TraceParent.accept?_safe

-- Lanes.Web.Auth.Token
/-- info: 'Lanes.Auth.unbox?_box' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Auth.unbox?_box

/-- info: 'Lanes.Auth.unbox?_box_rotate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Auth.unbox?_box_rotate

/-- info: 'Lanes.Auth.unbox?_box_expired' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Auth.unbox?_box_expired

-- Lanes.Web.Http.Wire
/-- info: 'Lanes.Http.Request.fieldsKeepAlive_framing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Request.fieldsKeepAlive_framing

/-- info: 'Lanes.Http.Response.keepAlive_not_ended' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Response.keepAlive_not_ended

/-- info: 'Lanes.Http.Response.keepAlive_exact_end' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Response.keepAlive_exact_end

/-- info: 'Lanes.Http.Response.keepAlive_no_close' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Response.keepAlive_no_close

/-- info: 'Lanes.Http.Response.keepAlive_not_toEnd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Response.keepAlive_not_toEnd

-- Lanes.Web.Http.Proxy
/-- info: 'Lanes.Http.Client.Proxy.connectAuthority_visible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Client.Proxy.connectAuthority_visible

/-- info: 'Lanes.Http.Client.Proxy.connectLines_plain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Client.Proxy.connectLines_plain

/-- info: 'Lanes.Http.Client.Proxy.readConnectResponse_ended' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Client.Proxy.readConnectResponse_ended

/-- info: 'Lanes.Http.Client.Proxy.readConnectResponse_established_2xx' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Client.Proxy.readConnectResponse_established_2xx

/-- info: 'Lanes.Http.Client.Proxy.readConnectResponse_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Client.Proxy.readConnectResponse_limit

-- Lanes.Web.Http.LiveWireSound
/-- info: 'Lanes.Http.Live.span?_wholeTable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Live.span?_wholeTable

/-- info: 'Lanes.Http.Live.subHandle?_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Live.subHandle?_valid

/-- info: 'Lanes.Http.Live.SubRequest.ofJson?_toJson' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Live.SubRequest.ofJson?_toJson

/-- info: 'Lanes.Http.Live.SubResponse.ofJson?_toJson' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Live.SubResponse.ofJson?_toJson

-- Lanes.Web.Http.Basic
/-- info: 'Lanes.Http.Request.form_parseMultipart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Request.form_parseMultipart

/-- info: 'Lanes.Http.Request.file?_parseMultipart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Request.file?_parseMultipart

-- Lanes.Web.Http.TrustedProxy
/--
info: 'Lanes.Http.TrustedProxyConfig.resolveClient_untrusted_ignores_xff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms Lanes.Http.TrustedProxyConfig.resolveClient_untrusted_ignores_xff

/--
info: 'Lanes.Http.TrustedProxyConfig.resolveClient_none_peer_ignores_xff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms Lanes.Http.TrustedProxyConfig.resolveClient_none_peer_ignores_xff

/--
info: 'Lanes.Http.TrustedProxyConfig.resolveClient_empty_trusted_ignores_xff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms Lanes.Http.TrustedProxyConfig.resolveClient_empty_trusted_ignores_xff

-- Lanes.Web.Http.Negotiate
/-- info: 'Lanes.Http.prefersJson_no_accept' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.prefersJson_no_accept

/-- info: 'Lanes.Http.formatError_json_accept' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.formatError_json_accept

/-- info: 'Lanes.Http.formatError_text_default' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.formatError_text_default

-- Lanes.Web.Http.Route
/-- info: 'Lanes.Http.Path.parseInt64?_printInt64' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Path.parseInt64?_printInt64

/-- info: 'Lanes.Http.Path.printInt64_of_parseInt64?' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Path.printInt64_of_parseInt64?

/-- info: 'Lanes.Http.RoutePath.match?_link' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.RoutePath.match?_link

/-- info: 'Lanes.Http.Route.under_link' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Route.under_link

/-- info: 'Lanes.Http.TypedRoute.match?_link' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.TypedRoute.match?_link

-- Lanes.Web.Http.RouteSound
/-- info: 'Lanes.Http.RoutePath.link_target' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.RoutePath.link_target

/-- info: 'Lanes.Http.TypedRoute.match?_target' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.TypedRoute.match?_target

-- Lanes.Web.Http.Static
/-- info: 'Lanes.Http.Static.respond_not_modified_since' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Static.respond_not_modified_since

/-- info: 'Lanes.Http.Static.respond_partial_content' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Static.respond_partial_content

/-- info: 'Lanes.Http.Static.respond_range_not_satisfiable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Static.respond_range_not_satisfiable

-- Lanes.Web.Http.RouterSound
/-- info: 'Lanes.Http.Router.forall_endpoints' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Router.forall_endpoints

/-- info: 'Lanes.Http.Router.decide_methodNotAllowed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Router.decide_methodNotAllowed

/-- info: 'Lanes.Http.Router.rateLimit_check_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Router.rateLimit_check_bounded

-- Lanes.Web.Http.EffectRouter
/-- info: 'Lanes.Http.Effect.guard_maxBody' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Effect.guard_maxBody

/-- info: 'Lanes.Http.Effect.guard_auth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Effect.guard_auth

/-- info: 'Lanes.Http.Effect.guard_csrf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Effect.guard_csrf

/-- info: 'Lanes.Http.Effect.guard_authz' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Effect.guard_authz

-- Lanes.Web.Http.EffectRouterSound
/-- info: 'Lanes.Http.Effect.ws_origin_fail_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Effect.ws_origin_fail_closed

/-- info: 'Lanes.Http.Effect.RouteEff.bind_pure' depends on axioms: [Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Effect.RouteEff.bind_pure

/-- info: 'Lanes.Http.Effect.RouteEff.bind_assoc' depends on axioms: [Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Effect.RouteEff.bind_assoc

/-- info: 'Lanes.Http.Effect.EffectRouter.decide_requires_auth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Effect.EffectRouter.decide_requires_auth

/-- info: 'Lanes.Http.Effect.EffectRouter.decide_enforces_csrf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Effect.EffectRouter.decide_enforces_csrf

/-- info: 'Lanes.Http.Effect.EffectRouter.decide_enforces_maxBody' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Effect.EffectRouter.decide_enforces_maxBody

/-- info: 'Lanes.Http.Effect.EffectRouter.decide_enforces_authz' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Effect.EffectRouter.decide_enforces_authz

/-- info: 'Lanes.Http.Effect.EffectRouter.methodNotAllowed_405' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Effect.EffectRouter.methodNotAllowed_405

/-- info: 'Lanes.Http.Effect.EffectRouter.trailingSlash_redirect_308' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Effect.EffectRouter.trailingSlash_redirect_308

/-- info: 'Lanes.Http.Effect.EffectRouter.forall_routes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Effect.EffectRouter.forall_routes

/-- info: 'Lanes.Http.Effect.EffectRouter.forall_routes_auth_pure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Effect.EffectRouter.forall_routes_auth_pure

-- Lanes.Web.Http.LiveWireSound
/-- info: 'Lanes.Http.Live.subCookie_scoped' does not depend on any axioms -/
#guard_msgs in #print axioms Lanes.Http.Live.subCookie_scoped

-- Lanes.Web.Auth.RowsSound
/-- info: 'Lanes.Auth.Rows.Sessions.closeM_refuses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Auth.Rows.Sessions.closeM_refuses

/-- info: 'Lanes.Auth.Rows.Failures.failedM_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Auth.Rows.Failures.failedM_bounded
