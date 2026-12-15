/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lanes.Proofs
import Lanes.Web.Html.SanitizeSound
import Lanes.Web.Http.WebSocketSound
import Lanes.Web.Http.WebSocketSessionSound

/-! The axiom gate (see `LanesTests/Axioms.lean`) for the theorems of `Lanes/Web/`. -/

-- Lanes.Web.Auth.Callback
/-- info: 'Lanes.OAuth.Callback.validate_denied' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.OAuth.Callback.validate_denied

/-- info: 'Lanes.OAuth.Callback.known_ok_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.OAuth.Callback.known_ok_iff

/-- info: 'Lanes.OAuth.Callback.validate_ok_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.OAuth.Callback.validate_ok_iff

/-- info: 'Lanes.OAuth.Callback.accepted_of_validate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.OAuth.Callback.accepted_of_validate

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

/-- info: 'Lanes.OAuth.Ticket.ofCookie_toCookie' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.OAuth.Ticket.ofCookie_toCookie

/-- info: 'Lanes.OAuth.Identity.under_cons' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.OAuth.Identity.under_cons

/-- info: 'Lanes.OAuth.Keys.lookup_fetch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.OAuth.Keys.lookup_fetch

/-- info: 'Lanes.OAuth.Keys.lookup_use_fresh' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.OAuth.Keys.lookup_use_fresh

/-- info: 'Lanes.OAuth.Keys.put_failed_old' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.OAuth.Keys.put_failed_old

/-- info: 'Lanes.OAuth.Keys.no_fetch_within' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.OAuth.Keys.no_fetch_within

/-- info: 'Lanes.OAuth.Keys.failed_fetch_again' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.OAuth.Keys.failed_fetch_again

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
/-- info: 'Lanes.Auth.Rows.Failures.failRow_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Auth.Rows.Failures.failRow_bounded

/-- info: 'Lanes.Auth.Rows.Failures.succeedRow_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Auth.Rows.Failures.succeedRow_bounded

/-- info: 'Lanes.Auth.Rows.Failures.auto_unlock_after_window' depends on axioms: [propext] -/
#guard_msgs in #print axioms Lanes.Auth.Rows.Failures.auto_unlock_after_window

/-- info: 'Lanes.Auth.Rows.Sessions.holder_runQuery_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Auth.Rows.Sessions.holder_runQuery_congr

/-- info: 'Lanes.Auth.Rows.SingleUseTokens.claim_once' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Auth.Rows.SingleUseTokens.claim_once

/-- info: 'Lanes.Auth.Rows.SingleUseTokens.claim_expired' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Auth.Rows.SingleUseTokens.claim_expired

/--
info: 'Lanes.Auth.Rows.SingleUseTokens.pruneBefore_preserves_unexpired' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms Lanes.Auth.Rows.SingleUseTokens.pruneBefore_preserves_unexpired

/-- info: 'Lanes.Auth.Rows.SingleUseTokens.issue_writesOnly' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Auth.Rows.SingleUseTokens.issue_writesOnly

/-- info: 'Lanes.Auth.Rows.SingleUseTokens.claim_writesOnly' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Auth.Rows.SingleUseTokens.claim_writesOnly

/-- info: 'Lanes.Auth.Rows.SingleUseTokens.pruneBefore_writesOnly' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Auth.Rows.SingleUseTokens.pruneBefore_writesOnly

-- Lanes.Web.Auth.Scheme
/-- info: 'Lanes.Auth.cookieScheme_viaCookie' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Auth.cookieScheme_viaCookie

/-- info: 'Lanes.Auth.bearerScheme_viaHeader' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Auth.bearerScheme_viaHeader

-- Lanes.Web.Auth.TotpSound
/-- info: 'Lanes.Auth.Totp.verify_in_window' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Auth.Totp.verify_in_window

/-- info: 'Lanes.Auth.Totp.verify_step_strictly_advances' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Auth.Totp.verify_step_strictly_advances

/-- info: 'Lanes.Auth.Totp.verify_codeAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Auth.Totp.verify_codeAt

/-- info: 'Lanes.Auth.Totp.decodeSecret_encodeSecret' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Auth.Totp.decodeSecret_encodeSecret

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

/-- info: 'Lanes.Html.escapeRaw_no_comment_open' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Html.escapeRaw_no_comment_open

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

-- Lanes.Runtime.OffloadSound
/-- info: 'Lanes.Runtime.Offload.take_isSome' depends on axioms: [propext] -/
#guard_msgs in #print axioms Lanes.Runtime.Offload.take_isSome

/-- info: 'Lanes.Runtime.Offload.finish_start' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Runtime.Offload.finish_start

/-- info: 'Lanes.Runtime.Offload.finish_lookup' does not depend on any axioms -/
#guard_msgs in #print axioms Lanes.Runtime.Offload.finish_lookup

/-- info: 'Lanes.Runtime.Offload.runs_iff' depends on axioms: [propext] -/
#guard_msgs in #print axioms Lanes.Runtime.Offload.runs_iff

/-- info: 'Lanes.Runtime.Offload.World.begin_waits' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Runtime.Offload.World.begin_waits

/-- info: 'Lanes.Runtime.Offload.World.sound_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Runtime.Offload.World.sound_run

/-- info: 'Lanes.Runtime.Offload.World.step_stopsEntry' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Runtime.Offload.World.step_stopsEntry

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

/-- info: 'Lanes.Http.Gate.Pending.stop_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Gate.Pending.stop_holds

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

/-- info: 'Lanes.Http.Conn.answer_opens' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Conn.answer_opens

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
/-- info: 'Lanes.Http.Conn.answer_opens_plain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Conn.answer_opens_plain

/-- info: 'Lanes.Http.Conn.Outflow.frame_last' depends on axioms: [propext] -/
#guard_msgs in #print axioms Lanes.Http.Conn.Outflow.frame_last

/-- info: 'Lanes.Http.Conn.take_unsent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Conn.take_unsent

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

/-- info: 'Lanes.Http.Conn.Count.admit_le' does not depend on any axioms -/
#guard_msgs in #print axioms Lanes.Http.Conn.Count.admit_le

/-- info: 'Lanes.Http.Conn.Count.admit_iff' depends on axioms: [propext] -/
#guard_msgs in #print axioms Lanes.Http.Conn.Count.admit_iff

/-- info: 'Lanes.Http.Conn.read_streamed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Conn.read_streamed

/-- info: 'Lanes.Http.Conn.pulled_part' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Conn.pulled_part

/-- info: 'Lanes.Http.Conn.pulled_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Conn.pulled_empty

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

/-- info: 'Lanes.Http.Conn.step_answered_ending_events' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Conn.step_answered_ending_events

/-- info: 'Lanes.Http.Conn.step_answered_ending_bytes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Conn.step_answered_ending_bytes

/-- info: 'Lanes.Http.Conn.flushStream_going' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Conn.flushStream_going

/-- info: 'Lanes.Http.Conn.run_handed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Conn.run_handed

/-- info: 'Lanes.Http.Conn.wakeStream_bounded' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms Lanes.Http.Conn.wakeStream_bounded

/-- info: 'Lanes.Http.Conn.wakeStream_remembers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Conn.wakeStream_remembers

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

-- Lanes.Web.Http.RouteSound
/-- info: 'Lanes.Http.Slug.ofString?_text' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Slug.ofString?_text

/-- info: 'Lanes.Http.Slug.ofString?_eq_some' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Slug.ofString?_eq_some

/-- info: 'Lanes.Http.Route.link_target' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Route.link_target

/-- info: 'Lanes.Http.Route.link_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Route.link_injective

/-- info: 'Lanes.Http.Path.map_parse_eq_some' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Path.map_parse_eq_some

/-- info: 'Lanes.Http.Path.refine_parse_eq_some' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Path.refine_parse_eq_some

/-- info: 'Lanes.Http.Path.refine_parse_eq_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Path.refine_parse_eq_none

/-- info: 'Lanes.Http.RoutePath.print_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.RoutePath.print_injective

/-- info: 'Lanes.Http.Route.decode_link_segments' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Route.decode_link_segments

-- Lanes.Web.Http.Router.ServingSound
/-- info: 'Lanes.Http.Serving.step_pull_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Serving.step_pull_one

/-- info: 'Lanes.Http.Serving.step_stepped_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Serving.step_stepped_one

/-- info: 'Lanes.Http.Serving.step_ended_drops' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Serving.step_ended_drops

/-- info: 'Lanes.Http.Serving.step_ended' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Serving.step_ended

/-- info: 'Lanes.Http.Serving.step_lost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Serving.step_lost

/-- info: 'Lanes.Http.Serving.step_worked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Serving.step_worked

/-- info: 'Lanes.Http.Serving.step_closed_drops' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Serving.step_closed_drops

/-- info: 'Lanes.Http.Serving.step_closed_releases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Serving.step_closed_releases

/-- info: 'Lanes.Http.Serving.step_cancel_drops' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Serving.step_cancel_drops

/-- info: 'Lanes.Http.Serving.step_cancel_releases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Serving.step_cancel_releases

/-- info: 'Lanes.Http.Serving.step_resumed_late' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Serving.step_resumed_late

/-- info: 'Lanes.Http.Serving.step_lost_late' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Serving.step_lost_late

/-- info: 'Lanes.Http.Serving.step_lost_answers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Serving.step_lost_answers

/-- info: 'Lanes.Http.Serving.step_subscribed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Serving.step_subscribed

/-- info: 'Lanes.Http.Serving.enter_topRateLimit_refuses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Serving.enter_topRateLimit_refuses

/-- info: 'Lanes.Http.Serving.enter_subRateLimit_cors' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Serving.enter_subRateLimit_cors

/-- info: 'Lanes.Http.Serving.enter_mounts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Serving.enter_mounts

/-- info: 'Lanes.Http.Serving.enter_mounts_of_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Serving.enter_mounts_of_ne

/-- info: 'Lanes.Http.Serving.step_stop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Serving.step_stop

/-- info: 'Lanes.Http.Serving.finish_response' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Serving.finish_response

/-- info: 'Lanes.Http.Serving.finish_streamPull' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Serving.finish_streamPull

-- Lanes.Web.Http.SseSound
/-- info: 'Lanes.Http.Sse.parse_written' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Sse.parse_written

/-- info: 'Lanes.Http.Sse.Event.sanitize_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Sse.Event.sanitize_valid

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

/-- info: 'Lanes.WebSocket.Session.step_delivers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.WebSocket.Session.step_delivers

/-- info: 'Lanes.WebSocket.Session.step_withSystem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.WebSocket.Session.step_withSystem

/-- info: 'Lanes.WebSocket.Session.fragments_carries' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.WebSocket.Session.fragments_carries

/-- info: 'Lanes.WebSocket.Session.start_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.WebSocket.Session.start_inv

/-- info: 'Lanes.WebSocket.Session.step_push' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.WebSocket.Session.step_push

/-- info: 'Lanes.WebSocket.Session.step_push_full' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.WebSocket.Session.step_push_full

/-- info: 'Lanes.WebSocket.Session.start_outboxBounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.WebSocket.Session.start_outboxBounded

/-- info: 'Lanes.WebSocket.Session.step_outboxBounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.WebSocket.Session.step_outboxBounded

/-- info: 'Lanes.WebSocket.Session.step_write_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.WebSocket.Session.step_write_bounded

/-- info: 'Lanes.WebSocket.Session.step_writes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.WebSocket.Session.step_writes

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

/-- info: 'Lanes.Http.Live.next_share' depends on axioms: [propext] -/
#guard_msgs in #print axioms Lanes.Http.Live.next_share

/-- info: 'Lanes.Http.Live.next_some' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Live.next_some

-- Lanes.Web.LiveStateSound
/-- info: 'Lanes.Http.Live.StreamTable.undoUpsert_other' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Live.StreamTable.undoUpsert_other

/-- info: 'Lanes.Http.Live.StreamTable.upsertSub_undo_other' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Live.StreamTable.upsertSub_undo_other

/-- info: 'Lanes.Http.Live.StreamTable.undoUpsert_index' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Live.StreamTable.undoUpsert_index

/-- info: 'Lanes.Http.Live.StreamTable.disconnect_releases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Live.StreamTable.disconnect_releases

/-- info: 'Lanes.Http.Live.StreamTable.evict_absent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Live.StreamTable.evict_absent

/-- info: 'Lanes.Http.Live.StreamTable.told_releases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Live.StreamTable.told_releases

/-- info: 'Lanes.Http.Live.StreamTable.claim_once' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Live.StreamTable.claim_once

/-- info: 'Lanes.Http.Live.StreamTable.room_of_under' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Live.StreamTable.room_of_under

/-- info: 'Lanes.Http.Live.StreamTable.room_share' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Live.StreamTable.room_share

-- Lanes.Web.Http.StreamingSound
/-- info: 'Lanes.Http.Streaming.Heads.lookup_enter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Streaming.Heads.lookup_enter

/-- info: 'Lanes.Http.Streaming.Heads.mem_enter' depends on axioms: [propext] -/
#guard_msgs in #print axioms Lanes.Http.Streaming.Heads.mem_enter

/-- info: 'Lanes.Http.Streaming.ask_pull' depends on axioms: [propext] -/
#guard_msgs in #print axioms Lanes.Http.Streaming.ask_pull

/-- info: 'Lanes.Http.Streaming.ask_submit' does not depend on any axioms -/
#guard_msgs in #print axioms Lanes.Http.Streaming.ask_submit

/-- info: 'Lanes.Http.Streaming.event_pull' does not depend on any axioms -/
#guard_msgs in #print axioms Lanes.Http.Streaming.event_pull

/-- info: 'Lanes.Http.Streaming.event_whole' does not depend on any axioms -/
#guard_msgs in #print axioms Lanes.Http.Streaming.event_whole

/-- info: 'Lanes.Http.Streaming.sentDue_taken' depends on axioms: [propext] -/
#guard_msgs in #print axioms Lanes.Http.Streaming.sentDue_taken

/-- info: 'Lanes.Http.Streaming.sentDue_of' depends on axioms: [propext] -/
#guard_msgs in #print axioms Lanes.Http.Streaming.sentDue_of

/-- info: 'Lanes.Http.Streaming.frontStream_replaces' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Streaming.frontStream_replaces

/-- info: 'Lanes.Http.Streaming.frontStream_keeps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Streaming.frontStream_keeps

/-- info: 'Lanes.Http.Streaming.Heads.mem_enter_of' depends on axioms: [propext] -/
#guard_msgs in #print axioms Lanes.Http.Streaming.Heads.mem_enter_of

-- Lanes.Web.Http.SealedCookieSound
/-- info: 'Lanes.Http.SealedCookie.make_eq_some' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.SealedCookie.make_eq_some

/-- info: 'Lanes.Http.SealedCookie.make_eq_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.SealedCookie.make_eq_none

/-- info: 'Lanes.Http.SealedCookie.make_attributes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.SealedCookie.make_attributes

/-- info: 'Lanes.Http.SealedCookie.clear_attributes' depends on axioms: [propext] -/
#guard_msgs in #print axioms Lanes.Http.SealedCookie.clear_attributes

/-- info: 'Lanes.Http.SealedCookie.read_make' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.SealedCookie.read_make

/-- info: 'Lanes.Http.SealedCookie.read_make_expired' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.SealedCookie.read_make_expired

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

/-- info: 'Lanes.Form.overrideMethod_nonForm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Form.overrideMethod_nonForm

-- Lanes.Web.Http.RouteSound
/-- info: 'Lanes.Http.Route.disjoint_of_method' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Route.disjoint_of_method

/-- info: 'Lanes.Http.Route.disjoint_of_pre' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Route.disjoint_of_pre

-- Lanes.Web.Http.RouterSound
/-- info: 'Lanes.Http.defaultCheckCsrf_none_origin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.defaultCheckCsrf_none_origin

/-- info: 'Lanes.Http.defaultCheckCsrf_bearer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.defaultCheckCsrf_bearer

/-- info: 'Lanes.Http.defaultCheckCsrf_cookie_none_keys' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.defaultCheckCsrf_cookie_none_keys

/-- info: 'Lanes.Http.defaultCheckCsrf_missing_origin_headers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.defaultCheckCsrf_missing_origin_headers

/-- info: 'Lanes.Http.defaultCheckCsrf_anon_none_keys' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.defaultCheckCsrf_anon_none_keys

/-- info: 'Lanes.Http.defaultCheckCsrf_anon_missing_cookie' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.defaultCheckCsrf_anon_missing_cookie

/-- info: 'Lanes.Http.AuthScheme.checkCsrf_eq_default' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.AuthScheme.checkCsrf_eq_default

/-- info: 'Lanes.WebSocket.Session.push_close' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.WebSocket.Session.push_close

/-- info: 'Lanes.Http.checkCsrf_none_origin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.checkCsrf_none_origin

/-- info: 'Lanes.Http.defaultCheckCsrf_cross_origin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.defaultCheckCsrf_cross_origin

/-- info: 'Lanes.Http.defaultCheckCsrf_cookie_token' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.defaultCheckCsrf_cookie_token

/-- info: 'Lanes.Http.AuthScheme.checkCsrf_cross_origin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.AuthScheme.checkCsrf_cross_origin

/-- info: 'Lanes.Http.AuthScheme.checkCsrf_cookie_token' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.AuthScheme.checkCsrf_cookie_token

/-- info: 'Lanes.Http.AuthScheme.extract_of_verify' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.AuthScheme.extract_of_verify

/-- info: 'Lanes.Http.AuthScheme.extract_viaCookie' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.AuthScheme.extract_viaCookie

/-- info: 'Lanes.Http.checkCsrf_bearer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.checkCsrf_bearer

/-- info: 'Lanes.Http.checkCsrf_cookie_none_keys' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.checkCsrf_cookie_none_keys

/-- info: 'Lanes.Http.checkCsrf_missing_origin_headers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.checkCsrf_missing_origin_headers

/-- info: 'Lanes.Http.checkCsrf_anon_none_keys' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.checkCsrf_anon_none_keys

/-- info: 'Lanes.Http.checkCsrf_anon_missing_cookie' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.checkCsrf_anon_missing_cookie

/-- info: 'Lanes.Http.anonCsrf_verify_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.anonCsrf_verify_valid

/-- info: 'Lanes.Http.anonCsrf_verify_expired' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.anonCsrf_verify_expired

/-- info: 'Lanes.Http.stripPrefix_eq_some' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.stripPrefix_eq_some

/-- info: 'Lanes.Http.rateLimit_check_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.rateLimit_check_bounded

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

/-- info: 'Lanes.Auth.Box.box_eq_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Auth.Box.box_eq_none

/-- info: 'Lanes.Auth.Box.box_eq_some_of_size' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Auth.Box.box_eq_some_of_size

/-- info: 'Lanes.Auth.Box.unbox?_box' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Auth.Box.unbox?_box

/-- info: 'Lanes.Auth.Box.unbox?_box_rotate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Auth.Box.unbox?_box_rotate

/-- info: 'Lanes.Auth.Box.unbox?_box_expired' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Auth.Box.unbox?_box_expired

/-- info: 'Lanes.Auth.Box.unbox?_eq_some' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Auth.Box.unbox?_eq_some

/-- info: 'Lanes.Auth.Box.unbox?_oversize' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Auth.Box.unbox?_oversize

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

/-- info: 'Lanes.Http.Route.match?_link' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Route.match?_link

-- Lanes.Web.Http.RouteSound
/-- info: 'Lanes.Http.RoutePath.link_target' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.RoutePath.link_target

/-- info: 'Lanes.Http.Route.match?_target' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Route.match?_target

-- Lanes.Web.Http.Static
/-- info: 'Lanes.Http.Static.respond_not_modified_since' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Static.respond_not_modified_since

/-- info: 'Lanes.Http.Static.respond_partial_content' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Static.respond_partial_content

/-- info: 'Lanes.Http.Static.respond_stale_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Static.respond_stale_range

/-- info: 'Lanes.Http.Static.respond_range_not_satisfiable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Static.respond_range_not_satisfiable

/-- info: 'Lanes.Http.Static.fingerprintPath_ne_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Static.fingerprintPath_ne_nil

/-- info: 'Lanes.Http.Static.Asset.fingerprinted_path_nonempty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Static.Asset.fingerprinted_path_nonempty

/-- info: 'Lanes.Http.Static.Asset.fingerprinted_serves_url' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Static.Asset.fingerprinted_serves_url

/-- info: 'Lanes.Http.Static.Asset.fingerprinted_not_modified' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Static.Asset.fingerprinted_not_modified

-- Lanes.Web.Http.Router
/-- info: 'Lanes.Http.guard_maxBody' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.guard_maxBody

/-- info: 'Lanes.Http.guard_auth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.guard_auth

/-- info: 'Lanes.Http.guard_csrf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.guard_csrf

/-- info: 'Lanes.Http.guard_authz' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.guard_authz

-- Lanes.Web.Http.RouterSound
/-- info: 'Lanes.Http.Router.decide_requires_auth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Router.decide_requires_auth

/-- info: 'Lanes.Http.Router.decide_enforces_csrf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Router.decide_enforces_csrf

/-- info: 'Lanes.Http.Router.decide_enforces_maxBody' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Router.decide_enforces_maxBody

/-- info: 'Lanes.Http.Router.decide_enforces_authz' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Router.decide_enforces_authz

/-- info: 'Lanes.Http.Router.methodNotAllowed_405' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Router.methodNotAllowed_405

/-- info: 'Lanes.Http.Router.findEndpoint_eq_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Router.findEndpoint_eq_none

/-- info: 'Lanes.Http.Router.subPreflight?_eq_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Router.subPreflight?_eq_none

/-- info: 'Lanes.Http.Router.trailingSlash_redirect_308' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Router.trailingSlash_redirect_308

/--
info: 'Lanes.Http.TrailingSlashPolicy.redirectTarget?_not_protocolRelative' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms Lanes.Http.TrailingSlashPolicy.redirectTarget?_not_protocolRelative

/-- info: 'Lanes.Http.Router.forall_routes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Router.forall_routes

/-- info: 'Lanes.Http.Router.forall_routes_auth_pure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Router.forall_routes_auth_pure

/-- info: 'Lanes.Http.Router.findEndpoint_head_allowHead' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Router.findEndpoint_head_allowHead

-- Lanes.Web.Http.Router.Policy
/-- info: 'Lanes.Http.guard_authz_checkDb' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.guard_authz_checkDb

/-- info: 'Lanes.Http.guard_db_admits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.guard_db_admits

/-- info: 'Lanes.Http.AuthScheme.admittedBy_db' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.AuthScheme.admittedBy_db

-- Lanes.Web.Http.RouterSound
/-- info: 'Lanes.Http.Router.prepareRequest_get' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Router.prepareRequest_get

/-- info: 'Lanes.Http.Router.lowercaseHeaders_lowercaseHeaders' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Router.lowercaseHeaders_lowercaseHeaders

/-- info: 'Lanes.Http.Router.prepareRequest_lowercaseHeaders' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Router.prepareRequest_lowercaseHeaders

/-- info: 'Lanes.Http.Router.normalizeReq_strict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Router.normalizeReq_strict

/-- info: 'Lanes.Http.SubRouter.mem_mount' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.SubRouter.mem_mount

/-- info: 'Lanes.Http.Router.mem_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Router.mem_of

/-- info: 'Lanes.Http.Router.forall_mem_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Router.forall_mem_of

/-- info: 'Lanes.Http.Router.decide_of_findEndpoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Router.decide_of_findEndpoint

/-- info: 'Lanes.Http.Router.decide_enforces_authz_checkDb' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Router.decide_enforces_authz_checkDb

/-- info: 'Lanes.Http.Router.commands_allowed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Router.commands_allowed

/-- info: 'Lanes.Http.guard_commandsHold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.guard_commandsHold

/-- info: 'Lanes.Http.AuthScheme.Resolves.names' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.AuthScheme.Resolves.names

/-- info: 'Lanes.Http.AuthScheme.resolves_of_admittedBy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.AuthScheme.resolves_of_admittedBy

/-- info: 'Lanes.Http.Loopback.ReadFault.answer_answers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Loopback.ReadFault.answer_answers

/-- info: 'Lanes.Http.Loopback.ofSchema_runQuery_answers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Loopback.ofSchema_runQuery_answers

/-- info: 'Lanes.Http.PathPat.disjoint_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.PathPat.disjoint_sound

/-- info: 'Lanes.Http.Route.disjoint_of_pattern' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Route.disjoint_of_pattern

/-- info: 'Lanes.Http.MountedEndpoint.disjoint_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.MountedEndpoint.disjoint_sound

/-- info: 'Lanes.Http.PathPat.accepts_exact_lit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.PathPat.accepts_exact_lit

/-- info: 'Lanes.Http.Router.findEndpoint_of_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Router.findEndpoint_of_mem

/-- info: 'Lanes.Http.Router.findEndpoint_of_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Router.findEndpoint_of_unique

/-- info: 'Lanes.Http.SubRouter.mountEndpoint_run_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.SubRouter.mountEndpoint_run_eq

/-- info: 'Lanes.Http.Router.decide_eq_of_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Router.decide_eq_of_unique

/-- info: 'Lanes.Http.Router.decide_link' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Router.decide_link

/-- info: 'Lanes.Http.Router.decide_read_link' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Router.decide_read_link

/-- info: 'Lanes.Http.Endpoint.read_commandsHold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Endpoint.read_commandsHold

/-- info: 'Lanes.Http.Endpoint.write_commandsHold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Endpoint.write_commandsHold

/-- info: 'Lanes.Http.Endpoint.writeGet_commandsHold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Endpoint.writeGet_commandsHold

/-- info: 'Lanes.Http.HandlerM.commandsHold_andThen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.HandlerM.commandsHold_andThen

/-- info: 'Lanes.Http.Loopback.NoWatch.handlerAndThen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Loopback.NoWatch.handlerAndThen

/-- info: 'Lanes.Http.Loopback.ReadQueriesAgree.handlerAndThen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Loopback.ReadQueriesAgree.handlerAndThen

/-- info: 'Lanes.Http.HandlerM.ofOutcome_eq_error_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.HandlerM.ofOutcome_eq_error_iff

/-- info: 'Lanes.Http.HandlerM.answer_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.HandlerM.answer_eq

/-- info: 'Lanes.Http.HandlerM.answerAfter_andThen_query' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.HandlerM.answerAfter_andThen_query

/-- info: 'Lanes.Http.HandlerM.answerAfter_andThen_cmd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.HandlerM.answerAfter_andThen_cmd

/-- info: 'Lanes.Http.HandlerM.answerAfter_andThen_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.HandlerM.answerAfter_andThen_total

/-- info: 'Lanes.Http.HandlerM.answerAfter_andThen_call' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.HandlerM.answerAfter_andThen_call

/-- info: 'Lanes.Http.HandlerM.answerAfter_txn_ok_fault' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.HandlerM.answerAfter_txn_ok_fault

/-- info: 'Lanes.Http.HandlerM.answerAfter_live' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.HandlerM.answerAfter_live

/-- info: 'Lanes.Http.HandlerM.answerAfter_liveTotal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.HandlerM.answerAfter_liveTotal

/-- info: 'Lanes.Http.HandlerM.instLawfulMonadOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.HandlerM.instLawfulMonadOf

/-- info: 'Lanes.Http.HandlerM.commandsHold_bind' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.HandlerM.commandsHold_bind

/-- info: 'Lanes.Http.HandlerM.commandsHold_cmd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.HandlerM.commandsHold_cmd

/-- info: 'Lanes.Http.HandlerM.commandsHold_live' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.HandlerM.commandsHold_live

/-- info: 'Lanes.Http.HandlerM.commandsHold_liveTotal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.HandlerM.commandsHold_liveTotal

/-- info: 'Lanes.Http.HandlerM.commandsHold_answer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.HandlerM.commandsHold_answer

/-- info: 'Lanes.Http.Loopback.NoWatch.handlerBind' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Loopback.NoWatch.handlerBind

/-- info: 'Lanes.Http.Loopback.NoWatch.handlerAnswer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Loopback.NoWatch.handlerAnswer

/-- info: 'Lanes.Http.Loopback.ReadQueriesAgree.handlerBind' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Loopback.ReadQueriesAgree.handlerBind

/-- info: 'Lanes.Http.Loopback.ReadQueriesAgree.handlerQuery' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Loopback.ReadQueriesAgree.handlerQuery

/-- info: 'Lanes.Http.Loopback.ReadQueriesAgree.handlerTotal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Loopback.ReadQueriesAgree.handlerTotal

/-- info: 'Lanes.Http.Loopback.ReadQueriesAgree.handlerAnswer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Loopback.ReadQueriesAgree.handlerAnswer

/-- info: 'Lanes.Http.HandlerM.commandsHold_monadLift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.HandlerM.commandsHold_monadLift

/-- info: 'Lanes.Http.Loopback.NoWatch.handlerLift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Loopback.NoWatch.handlerLift

/-- info: 'Lanes.Http.Loopback.ReadQueriesAgree.handlerLift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Loopback.ReadQueriesAgree.handlerLift

/-- info: 'Lanes.Http.Loopback.ReadQueriesAgree.handlerRandomBytes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Loopback.ReadQueriesAgree.handlerRandomBytes

/-- info: 'Lanes.Http.Loopback.ReadQueriesAgree.handlerCompute' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Loopback.ReadQueriesAgree.handlerCompute

/-- info: 'Lanes.Http.Loopback.ReadQueriesAgree.handlerCall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Loopback.ReadQueriesAgree.handlerCall

/-- info: 'Lanes.Http.Router.of_endpoints' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Router.of_endpoints

/-- info: 'Lanes.Http.Router.mem_of_cons' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Router.mem_of_cons

/-- info: 'Lanes.Http.Router.mem_of_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Router.mem_of_nil

/-- info: 'Lanes.Http.Router.of_subRouters' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Router.of_subRouters

/-- info: 'Lanes.Http.Router.pairwise_of_subRoutersDistinct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Router.pairwise_of_subRoutersDistinct

/-- info: 'Lanes.Http.Router.subRouter_ne_of_subRoutersDistinct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Router.subRouter_ne_of_subRoutersDistinct

/-- info: 'Lanes.Http.Router.subRoutersDistinct_of_routesDisjoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Router.subRoutersDistinct_of_routesDisjoint

/-- info: 'Lanes.Http.Router.repeatedSubRouters_ne_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Router.repeatedSubRouters_ne_nil

/-- info: 'Lanes.Http.SubRouter.mount_subRouter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.SubRouter.mount_subRouter

/-- info: 'Lanes.Http.Router.auth_required_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Router.auth_required_iff

/-- info: 'Lanes.Http.SubRouter.csrf_of_mem_mount' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.SubRouter.csrf_of_mem_mount

/-- info: 'Lanes.Http.SubRouter.mountEndpoint_commandsHold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.SubRouter.mountEndpoint_commandsHold

/-- info: 'Lanes.Http.SubRouter.mountEndpoint_commandsHold_ctx' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.SubRouter.mountEndpoint_commandsHold_ctx

/-- info: 'Lanes.Http.Router.subPreflight?_none_of_ne_options' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Router.subPreflight?_none_of_ne_options

/-- info: 'Lanes.Http.PathPat.accepts_prefixWild' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.PathPat.accepts_prefixWild

/-- info: 'Lanes.Http.MountedEndpoint.method_of_matchesReq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.MountedEndpoint.method_of_matchesReq

/-- info: 'Lanes.Http.MountedEndpoint.matchesReq_eq_false_of_disjoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.MountedEndpoint.matchesReq_eq_false_of_disjoint

/-- info: 'Lanes.Http.SubRouter.mountEndpoint_mem_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.SubRouter.mountEndpoint_mem_of

/-- info: 'Lanes.Http.SubRouter.stripPrefix_of_matchesReq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.SubRouter.stripPrefix_of_matchesReq

/-- info: 'Lanes.Http.AuthScheme.verifyOk_of_verify_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.AuthScheme.verifyOk_of_verify_none

/-- info: 'Lanes.Http.AuthScheme.verifyOk_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.AuthScheme.verifyOk_congr

/-- info: 'Lanes.Http.AuthScheme.authenticate_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.AuthScheme.authenticate_congr

/-- info: 'Lanes.Http.AuthScheme.authenticate_eq_extract' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.AuthScheme.authenticate_eq_extract

-- Lanes.Web.Http.Router.LoopbackSound
/-- info: 'Lanes.Http.Loopback.runProgram_read_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Loopback.runProgram_read_congr

/-- info: 'Lanes.Http.Loopback.runProgram_liveRead_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Loopback.runProgram_liveRead_congr

/-- info: 'Lanes.Http.Loopback.live_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Loopback.live_congr

/-- info: 'Lanes.Http.Loopback.read_confidential' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Loopback.read_confidential

/-- info: 'Lanes.Http.Loopback.liveRead_confidential' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Loopback.liveRead_confidential

/-- info: 'Lanes.Http.Loopback.runQuerySql_eq_runQuery' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Loopback.runQuerySql_eq_runQuery

/-- info: 'Lanes.Http.Loopback.ReadQueriesAgree.of_sql' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Loopback.ReadQueriesAgree.of_sql

/-- info: 'Lanes.Http.Loopback.runProgram_read_sql_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Loopback.runProgram_read_sql_congr

/-- info: 'Lanes.Http.Loopback.read_confidential_sql' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Loopback.read_confidential_sql

/-- info: 'Lanes.Http.Loopback.ReadQueriesAgree.handlerLive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Loopback.ReadQueriesAgree.handlerLive

/-- info: 'Lanes.Http.Loopback.ReadQueriesAgree.handlerLiveTotal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Loopback.ReadQueriesAgree.handlerLiveTotal

/-- info: 'Lanes.Http.Loopback.FaultsBy.runQuery_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Loopback.FaultsBy.runQuery_eq

/-- info: 'Lanes.Http.Router.route_endpoint_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Router.route_endpoint_mem

/-- info: 'Lanes.Http.Loopback.send_eq_execProgram' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Loopback.send_eq_execProgram

/-- info: 'Lanes.Http.Loopback.send_of_not_subRoutersDistinct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Loopback.send_of_not_subRoutersDistinct

-- Lanes.Web.Http.LiveWireSound
/-- info: 'Lanes.Http.Live.subCookie_scoped' does not depend on any axioms -/
#guard_msgs in #print axioms Lanes.Http.Live.subCookie_scoped

-- Lanes.Web.Auth.RowsSound
/-- info: 'Lanes.Auth.Rows.Sessions.close_refuses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Auth.Rows.Sessions.close_refuses

/-- info: 'Lanes.Auth.Rows.Failures.failed_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Auth.Rows.Failures.failed_bounded

/-- info: 'Lanes.Auth.Rows.OAuthStates.claim_refuses_of_contains' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Auth.Rows.OAuthStates.claim_refuses_of_contains

/-- info: 'Lanes.Auth.Rows.OAuthStates.claim_once' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Auth.Rows.OAuthStates.claim_once

/-- info: 'Lanes.Auth.Rows.OAuthStates.pruneBefore_preserves_unexpired' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Auth.Rows.OAuthStates.pruneBefore_preserves_unexpired

-- Lanes.Web.ServerConfigSound
/-- info: 'Lanes.Http.ServerConfig.perCorePending_max_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.ServerConfig.perCorePending_max_zero

/-- info: 'Lanes.Http.ServerConfig.perCorePending_max_le' depends on axioms: [propext] -/
#guard_msgs in #print axioms Lanes.Http.ServerConfig.perCorePending_max_le

/-- info: 'Lanes.Http.ServerConfig.perCorePending_max_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.ServerConfig.perCorePending_max_pos

/-- info: 'Lanes.Http.clampUInt32_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.clampUInt32_le

-- Lanes.Web.Http.ClientSound
/-- info: 'Lanes.Http.Client.joinChunks_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Client.joinChunks_eq

/-- info: 'Lanes.Http.Client.canDefer_false_of_ended' depends on axioms: [propext] -/
#guard_msgs in #print axioms Lanes.Http.Client.canDefer_false_of_ended

/-- info: 'Lanes.Http.Client.canDefer_false_of_over_limit' depends on axioms: [propext] -/
#guard_msgs in #print axioms Lanes.Http.Client.canDefer_false_of_over_limit

/-- info: 'Lanes.Http.Client.canDefer_true_iff' depends on axioms: [propext] -/
#guard_msgs in #print axioms Lanes.Http.Client.canDefer_true_iff

/-- info: 'Lanes.Http.Client.canDefer_resume_more' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Client.canDefer_resume_more

/-- info: 'Lanes.Http.Client.isSafeToRetry_mutating_false' depends on axioms: [propext] -/
#guard_msgs in #print axioms Lanes.Http.Client.isSafeToRetry_mutating_false

-- Lanes.Web.Http.ClientPoolSound
/-- info: 'Lanes.Http.ClientPool.Origins.size_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.ClientPool.Origins.size_bounded

/-- info: 'Lanes.Http.ClientPool.Origins.closed_rejects' depends on axioms: [propext] -/
#guard_msgs in #print axioms Lanes.Http.ClientPool.Origins.closed_rejects

/-- info: 'Lanes.Http.ClientPool.Origins.closed_touch_rejects' depends on axioms: [propext] -/
#guard_msgs in #print axioms Lanes.Http.ClientPool.Origins.closed_touch_rejects

/-- info: 'Lanes.Http.ClientPool.Origins.closed_stays' depends on axioms: [propext] -/
#guard_msgs in #print axioms Lanes.Http.ClientPool.Origins.closed_stays

/-- info: 'Lanes.Http.ClientPool.Origins.lru_evicts_oldest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.ClientPool.Origins.lru_evicts_oldest

/-- info: 'Lanes.Http.ClientPool.Origins.acquire_fresh_admits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.ClientPool.Origins.acquire_fresh_admits

/-- info: 'Lanes.Http.ClientPool.Origins.touch_promotes_mru' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.ClientPool.Origins.touch_promotes_mru

/-- info: 'Lanes.Http.ClientPool.Origins.nodup_preserved' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.ClientPool.Origins.nodup_preserved

/-- info: 'Lanes.Http.ClientPool.Attempt.unsafe_never_retries' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.ClientPool.Attempt.unsafe_never_retries

/-- info: 'Lanes.Http.ClientPool.Attempt.unsafe_stale_fails' depends on axioms: [propext] -/
#guard_msgs in #print axioms Lanes.Http.ClientPool.Attempt.unsafe_stale_fails

/-- info: 'Lanes.Http.ClientPool.Attempt.stale_retry_at_most_once' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.ClientPool.Attempt.stale_retry_at_most_once

/-- info: 'Lanes.Http.ClientPool.Attempt.second_stale_fails' depends on axioms: [propext] -/
#guard_msgs in #print axioms Lanes.Http.ClientPool.Attempt.second_stale_fails

/-- info: 'Lanes.Http.ClientPool.Attempt.idle_skip_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.ClientPool.Attempt.idle_skip_bounded

/--
info: 'Lanes.Http.ClientPool.Attempt.idle_skip_exhausted_terminates' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms Lanes.Http.ClientPool.Attempt.idle_skip_exhausted_terminates

/-- info: 'Lanes.Http.ClientPool.Attempt.deadline_begin_fails' depends on axioms: [propext] -/
#guard_msgs in #print axioms Lanes.Http.ClientPool.Attempt.deadline_begin_fails

/-- info: 'Lanes.Http.ClientPool.Attempt.deadline_checkedOut_terminates' depends on axioms: [propext] -/
#guard_msgs in #print axioms Lanes.Http.ClientPool.Attempt.deadline_checkedOut_terminates

/-- info: 'Lanes.Http.ClientPool.Attempt.deadline_stale_fails' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.ClientPool.Attempt.deadline_stale_fails

/-- info: 'Lanes.Http.ClientPool.Attempt.deadline_ok_fails' depends on axioms: [propext] -/
#guard_msgs in #print axioms Lanes.Http.ClientPool.Attempt.deadline_ok_fails

/-- info: 'Lanes.Http.ClientPool.Attempt.ok_before_deadline_succeeds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.ClientPool.Attempt.ok_before_deadline_succeeds

/--
info: 'Lanes.Http.ClientPool.Attempt.safe_retries_stale_once_and_succeeds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms Lanes.Http.ClientPool.Attempt.safe_retries_stale_once_and_succeeds

-- Lanes.Web.LiveStateSound
/-- info: 'Lanes.Http.Live.StreamTable.startKey_postgres_watched_refused' does not depend on any axioms -/
#guard_msgs in #print axioms Lanes.Http.Live.StreamTable.startKey_postgres_watched_refused

/-- info: 'Lanes.Http.Live.StreamTable.evict_erases_active' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Live.StreamTable.evict_erases_active

/-- info: 'Lanes.Http.Live.StreamTable.evict_marks_gone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Live.StreamTable.evict_marks_gone

/-- info: 'Lanes.Http.Live.StreamTable.takeOut_revoked_noop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Live.StreamTable.takeOut_revoked_noop

/-- info: 'Lanes.Http.Live.StreamTable.createSub_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Live.StreamTable.createSub_bounded

/-- info: 'Lanes.Http.Live.StreamTable.hydrateStateless_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Live.StreamTable.hydrateStateless_bounded

/-- info: 'Lanes.Http.Live.StreamTable.closeSub_mismatch_noop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Live.StreamTable.closeSub_mismatch_noop

/-- info: 'Lanes.Http.Live.StreamTable.pull_revoked_expired' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Live.StreamTable.pull_revoked_expired

/-- info: 'Lanes.Http.Live.StreamTable.pull_foreign_finished' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Live.StreamTable.pull_foreign_finished

/-- info: 'Lanes.Http.Live.StreamTable.pull_mismatch_denied' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Live.StreamTable.pull_mismatch_denied

/-- info: 'Lanes.Http.Response.readHead_empty_body' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Response.readHead_empty_body
-- Lanes.Web.Http.Router.EndpointSound
/-- info: 'Lanes.Http.Endpoint.Kind.answersFaults' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Endpoint.Kind.answersFaults

-- Lanes.Web.Http.Router.WebSocketSound
/-- info: 'Lanes.Http.checkWsOrigin_none_origin_cookie_false' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.checkWsOrigin_none_origin_cookie_false

/-- info: 'Lanes.Http.checkWsOrigin_none_origin_header_false' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.checkWsOrigin_none_origin_header_false

/-- info: 'Lanes.Http.checkWsOrigin_cross_origin_false' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.checkWsOrigin_cross_origin_false

/-- info: 'Lanes.Http.checkWsOrigin_same_origin_true' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.checkWsOrigin_same_origin_true

/-- info: 'Lanes.Http.Endpoint.ws_resultCommandsHold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Endpoint.ws_resultCommandsHold

/-- info: 'Lanes.Http.Endpoint.ws_topic_poll_independent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Endpoint.ws_topic_poll_independent

-- Lanes.Web.Http.WsTopicSound
/-- info: 'Lanes.Http.WsTopic.Topic.ring_bounded' depends on axioms: [propext] -/
#guard_msgs in #print axioms Lanes.Http.WsTopic.Topic.ring_bounded

/-- info: 'Lanes.Http.WsTopic.Topic.headCursor_mono' depends on axioms: [propext] -/
#guard_msgs in #print axioms Lanes.Http.WsTopic.Topic.headCursor_mono

/-- info: 'Lanes.Http.WsTopic.Topic.ring_sorted' depends on axioms: [propext] -/
#guard_msgs in #print axioms Lanes.Http.WsTopic.Topic.ring_sorted

/-- info: 'Lanes.Http.WsTopic.Topic.no_duplicate_delivery' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.WsTopic.Topic.no_duplicate_delivery

/-- info: 'Lanes.Http.WsTopic.Topic.init_subsNodup' depends on axioms: [propext] -/
#guard_msgs in #print axioms Lanes.Http.WsTopic.Topic.init_subsNodup

/-- info: 'Lanes.Http.WsTopic.Topic.join_subsNodup' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.WsTopic.Topic.join_subsNodup

/-- info: 'Lanes.Http.WsTopic.Topic.leave_subsNodup' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.WsTopic.Topic.leave_subsNodup

/-- info: 'Lanes.Http.WsTopic.Topic.advanceSub_subsNodup' depends on axioms: [propext] -/
#guard_msgs in #print axioms Lanes.Http.WsTopic.Topic.advanceSub_subsNodup

/-- info: 'Lanes.Http.WsTopic.Topic.applyPoll_subsNodup' depends on axioms: [propext] -/
#guard_msgs in #print axioms Lanes.Http.WsTopic.Topic.applyPoll_subsNodup

/-- info: 'Lanes.Http.WsTopic.Topic.no_duplicate_push_pairs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.WsTopic.Topic.no_duplicate_push_pairs

/-- info: 'Lanes.Http.WsTopic.Topic.no_silent_drop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.WsTopic.Topic.no_silent_drop

/-- info: 'Lanes.Http.WsTopic.Hub.topics_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.WsTopic.Hub.topics_bounded

/-- info: 'Lanes.Http.WsTopic.Hub.leave_topics_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.WsTopic.Hub.leave_topics_bounded

/-- info: 'Lanes.Http.WsTopic.Hub.applyPoll_topics_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.WsTopic.Hub.applyPoll_topics_bounded

/-- info: 'Lanes.Http.WsTopic.Hub.leave_last_erases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.WsTopic.Hub.leave_last_erases

/-- info: 'Lanes.Http.Router.commands_allowed_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.Router.commands_allowed_all

-- Lanes.Web.Auth.RowsSound

/-- info: 'Lanes.Auth.Rows.Failures.wpTotal_readRow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Auth.Rows.Failures.wpTotal_readRow

/-- info: 'Lanes.Auth.Rows.Failures.wpTotal_locked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Auth.Rows.Failures.wpTotal_locked

/-- info: 'Lanes.Auth.Rows.Failures.wpTotal_failed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Auth.Rows.Failures.wpTotal_failed

/-- info: 'Lanes.Auth.Rows.Failures.wpTotal_succeeded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Auth.Rows.Failures.wpTotal_succeeded

/-- info: 'Lanes.Auth.Rows.Failures.wpTotal_unlock' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Auth.Rows.Failures.wpTotal_unlock

/-- info: 'Lanes.Auth.Rows.Sessions.wpTotal_create' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Auth.Rows.Sessions.wpTotal_create

/-- info: 'Lanes.Auth.Rows.Sessions.wpTotal_close' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Auth.Rows.Sessions.wpTotal_close

/-- info: 'Lanes.Auth.Rows.Sessions.wpTotal_accepts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Auth.Rows.Sessions.wpTotal_accepts

-- Lanes.Web.MailSound

/-- info: 'Lanes.Mail.Address.no_crlf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Mail.Address.no_crlf

/-- info: 'Lanes.Mail.Subject.no_crlf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Mail.Subject.no_crlf

/-- info: 'Lanes.Mail.Address.utf8ByteSize_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Mail.Address.utf8ByteSize_le

/-- info: 'Lanes.Mail.Subject.length_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Mail.Subject.length_le

/-- info: 'Lanes.Mail.Message.fromJson?_toJson' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Mail.Message.fromJson?_toJson

/-- info: 'Lanes.Mail.Message.toJson_plain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Mail.Message.toJson_plain

/-- info: 'Lanes.Mail.Message.payload_lawful' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Mail.Message.payload_lawful

/-- info: 'Lanes.Mail.Transport.httpVerdict_2xx' depends on axioms: [propext] -/
#guard_msgs in #print axioms Lanes.Mail.Transport.httpVerdict_2xx

/-- info: 'Lanes.Mail.Transport.httpVerdict_429' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Mail.Transport.httpVerdict_429

/-- info: 'Lanes.Mail.Transport.httpVerdict_5xx' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Mail.Transport.httpVerdict_5xx

/-- info: 'Lanes.Mail.Transport.httpVerdict_4xx_permanent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Mail.Transport.httpVerdict_4xx_permanent

/-- info: 'Lanes.Mail.Transport.httpJson?_carries_key' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Mail.Transport.httpJson?_carries_key
