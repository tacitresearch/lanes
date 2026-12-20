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
lanes_gate [
  Lanes.OAuth.Callback.validate_denied,
  Lanes.OAuth.Callback.known_ok_iff,
  Lanes.OAuth.Callback.validate_ok_iff,
  Lanes.OAuth.Callback.accepted_of_validate
]

-- Lanes.Web.Auth.IdToken
lanes_gate [
  Lanes.OAuth.IdToken.Accepted.issuer,
  Lanes.OAuth.IdToken.Accepted.audience,
  Lanes.OAuth.IdToken.Accepted.authorizedParty,
  Lanes.OAuth.IdToken.Accepted.nonce,
  Lanes.OAuth.IdToken.Accepted.started,
  Lanes.OAuth.IdToken.Accepted.unexpired,
  Lanes.OAuth.IdToken.Accepted.issued,
  Lanes.OAuth.IdToken.Accepted.authTimeNotFuture,
  Lanes.OAuth.IdToken.Accepted.authTimeFresh,
  Lanes.OAuth.IdToken.Accepted.acr,
  Lanes.OAuth.IdToken.Accepted.atHash,
  Lanes.OAuth.DisplayName.length_le,
  Lanes.OAuth.IdToken.check_ok_iff,
  Lanes.OAuth.IdToken.verify_accepted,
  Lanes.OAuth.IdToken.accept_ok_iff
]

-- Lanes.Web.Auth.Jose
lanes_gate [
  Lanes.Jose.Alg.parse?_eq_some,
  Lanes.Jose.readHeader_alg,
  Lanes.Jose.Compact.read_alg,
  Lanes.Jose.verify_ok,
  Lanes.Jose.Compact.verify_ok
]

-- Lanes.Web.Auth.Login
lanes_gate [
  Lanes.Auth.Attempts.bounded_fail,
  Lanes.Auth.Attempts.bounded_succeed,
  Lanes.Auth.Attempts.fail_repeat,
  Lanes.Auth.Attempts.locked_unlock_repeat,
  Lanes.Auth.Attempts.locked_stays
]

-- Lanes.Web.Auth.OAuth
lanes_gate [
  Lanes.OAuth.same_iff,
  Lanes.OAuth.check_ok,
  Lanes.OAuth.checkIssuer_ok_iff,
  Lanes.OAuth.Discovery.provider_ok_iff,
  Lanes.OAuth.Discovery.verify_ok_iff,
  Lanes.OAuth.Discovery.answer_ok,
  Lanes.OAuth.UserInfo.verify_ok_iff,
  Lanes.OAuth.UserInfo.answer_ok_iff,
  Lanes.OAuth.UserInfo.apply_ok_iff,
  Lanes.OAuth.UserInfo.merge_preserves_key,
  Lanes.OAuth.UserInfo.merge_emailVerified_safe,
  Lanes.OAuth.Ticket.ofCookie_toCookie,
  Lanes.OAuth.Identity.under_cons,
  Lanes.OAuth.Keys.lookup_fetch,
  Lanes.OAuth.Keys.lookup_use_fresh,
  Lanes.OAuth.Keys.put_failed_old,
  Lanes.OAuth.Keys.no_fetch_within,
  Lanes.OAuth.Keys.failed_fetch_again,
  Lanes.OAuth.Keys.claim_once
]

-- Lanes.Web.Auth.Password
lanes_gate [
  Lanes.Auth.Phc.parse?_encode,
  Lanes.Auth.Stored.read?_text,
  Lanes.Auth.Password.verify_hash,
  Lanes.Auth.Password.verify_phc
]

-- Lanes.Web.Auth.RefreshSound
lanes_gate [
  Lanes.OAuth.TokenCipher.decrypt?_encryptWithNonce,
  Lanes.OAuth.TokenCipher.decrypt?_encrypt,
  Lanes.OAuth.TokenCipher.decrypt?_encrypt_rotate,
  Lanes.OAuth.TokenCipher.ad_inj,
  Lanes.OAuth.TokenCipher.decrypt?_eq_some,
  Lanes.OAuth.Refresh.needsRefresh_iff,
  Lanes.OAuth.Refresh.answer_error_transient,
  Lanes.OAuth.Refresh.parse_5xx_transient,
  Lanes.OAuth.Refresh.parse_429_transient,
  Lanes.OAuth.Refresh.answer_revoked_iff,
  Lanes.OAuth.Refresh.answer_refreshed_iff
]

-- Lanes.Web.Auth.RowsSound
lanes_gate [
  Lanes.Auth.Rows.Failures.failRow_bounded,
  Lanes.Auth.Rows.Failures.succeedRow_bounded,
  Lanes.Auth.Rows.Failures.auto_unlock_after_window,
  Lanes.Auth.Rows.Sessions.holder_runQuery_congr,
  Lanes.Auth.Rows.SingleUseTokens.claim_once,
  Lanes.Auth.Rows.SingleUseTokens.claim_expired,
  Lanes.Auth.Rows.SingleUseTokens.pruneBefore_preserves_unexpired,
  Lanes.Auth.Rows.SingleUseTokens.issue_writesOnly,
  Lanes.Auth.Rows.SingleUseTokens.claim_writesOnly,
  Lanes.Auth.Rows.SingleUseTokens.pruneBefore_writesOnly,
  Lanes.Auth.Rows.OAuthTokens.wp_store,
  Lanes.Auth.Rows.OAuthTokens.wpTotal_store,
  Lanes.Auth.Rows.OAuthTokens.wp_get,
  Lanes.Auth.Rows.OAuthTokens.wp_getActive,
  Lanes.Auth.Rows.OAuthTokens.wp_claimRefresh,
  Lanes.Auth.Rows.OAuthTokens.wp_releaseRefreshLease,
  Lanes.Auth.Rows.OAuthTokens.wp_rotate,
  Lanes.Auth.Rows.OAuthTokens.wp_revoke,
  Lanes.Auth.Rows.OAuthTokens.wp_delete,
  Lanes.Auth.Rows.OAuthTokens.claimRefresh_inFlight_preserves,
  Lanes.Auth.Rows.OAuthTokens.claimRefresh_preserves_revoked,
  Lanes.Auth.Rows.OAuthTokens.releaseRefreshLease_stale_preserves,
  Lanes.Auth.Rows.OAuthTokens.rotate_preserves_revoked,
  Lanes.Auth.Rows.OAuthTokens.rotate_stale_preserves,
  Lanes.Auth.Rows.OAuthTokens.revoke_stale_preserves,
  Lanes.Auth.Rows.OAuthTokens.revoke_clears_tokens,
  Lanes.Auth.Rows.OAuthTokens.store_writesOnly,
  Lanes.Auth.Rows.OAuthTokens.claimRefresh_writesOnly,
  Lanes.Auth.Rows.OAuthTokens.releaseRefreshLease_writesOnly,
  Lanes.Auth.Rows.OAuthTokens.rotate_writesOnly,
  Lanes.Auth.Rows.OAuthTokens.revoke_writesOnly,
  Lanes.Auth.Rows.OAuthTokens.delete_writesOnly
]

-- Lanes.Web.Auth.Scheme
lanes_gate [
  Lanes.Auth.cookieScheme_viaCookie,
  Lanes.Auth.bearerScheme_viaHeader
]

-- Lanes.Web.Auth.TotpSound
lanes_gate [
  Lanes.Auth.Totp.verify_in_window,
  Lanes.Auth.Totp.verify_step_strictly_advances,
  Lanes.Auth.Totp.verify_codeAt,
  Lanes.Auth.Totp.decodeSecret_encodeSecret
]

-- Lanes.Web.Auth.Token
lanes_gate [
  Lanes.Auth.verify_sign,
  Lanes.Auth.checkForm_formToken,
  Lanes.Auth.verify_expired,
  Lanes.Auth.verify_rotate
]

-- Lanes.Web.Auth.TokenSound
lanes_gate [
  Lanes.Auth.verify_eq_some,
  Lanes.Auth.message_inj,
  Lanes.Auth.verify_sign_other,
  Lanes.Auth.checkForm_iff,
  Lanes.Auth.checkForm_other,
  Lanes.Auth.formMessage_inj,
  Lanes.Auth.formMessage_ne_message,
  Lanes.Auth.frame_append_inj,
  Lanes.Auth.boxAd_inj,
  Lanes.Auth.boxNonceInput_inj,
  Lanes.Auth.boxNonceInput_boxAd_inj,
  Lanes.Auth.boxNonceInput_ne_message
]

-- Lanes.Web.Html.Basic
lanes_gate [Lanes.Html.escape_safe]

-- Lanes.Web.Html.SanitizeSound
lanes_gate [
  Lanes.Html.sanitize_safe,
  Lanes.Html.lex_sanitize
]

-- Lanes.Web.Html.BasicSound
lanes_gate [
  Lanes.Html.lex_render,
  Lanes.Html.nameChar_safe,
  Lanes.Html.mem_safeName,
  Lanes.Html.render_void,
  Lanes.Html.safeUrl_eq,
  Lanes.Html.safeUrl_scheme,
  Lanes.Html.escapeRaw_no_comment_open
]

-- Lanes.Web.Html.HtmxSound
lanes_gate [
  Lanes.Hx.methodAttr_inj,
  Lanes.Hx.request_match?,
  Lanes.Hx.mem_eventName,
  Lanes.Hx.eventName_plain,
  Lanes.Hx.render_plain
]

-- Lanes.Runtime.OffloadSound
lanes_gate [
  Lanes.Runtime.Offload.take_isSome,
  Lanes.Runtime.Offload.finish_start,
  Lanes.Runtime.Offload.finish_lookup,
  Lanes.Runtime.Offload.runs_iff,
  Lanes.Runtime.Offload.World.begin_waits,
  Lanes.Runtime.Offload.World.sound_run,
  Lanes.Runtime.Offload.World.step_stopsEntry
]

-- Lanes.Web.Http.AcceptSound

lanes_gate [
  Lanes.Http.Acceptor.place_fewest,
  Lanes.Http.Acceptor.step_sound,
  Lanes.Http.Acceptor.run_sound,
  Lanes.Http.Acceptor.place_room,
  Lanes.Http.Acceptor.settle_taken,
  Lanes.Http.Acceptor.place_some,
  Lanes.Http.Acceptor.decide_refuse,
  Lanes.Http.Acceptor.place_balanced
]

-- Lanes.Web.Http.Gate

lanes_gate [
  Lanes.Http.Gate.admit_bounded,
  Lanes.Http.Gate.receive_bounded,
  Lanes.Http.Gate.expire_bounded,
  Lanes.Http.Gate.admit_arrive,
  Lanes.Http.Gate.admit_refused,
  Lanes.Http.Gate.receive_absent
]

-- Lanes.Web.Http.GateSound

lanes_gate [
  Lanes.Http.Gate.Pending.holds_empty,
  Lanes.Http.Gate.Pending.admit_holds,
  Lanes.Http.Gate.Pending.receive_holds,
  Lanes.Http.Gate.Pending.expire_holds,
  Lanes.Http.Gate.Pending.stop_holds,
  Lanes.Http.Gate.Pending.Holds.size_le
]

-- Lanes.Web.Http.Basic
lanes_gate [
  Lanes.Http.parseForm_encodeForm,
  Lanes.Http.Request.param?_eq_lookup,
  Lanes.Http.Request.header?_eq_lookup,
  Lanes.Http.Request.field?_eq_lookup,
  Lanes.Http.Request.form_encodeForm
]

-- Lanes.Web.Http.ConnSound
lanes_gate [
  Lanes.Http.Conn.wantsInput_room,
  Lanes.Http.Conn.wantsInput_watching,
  Lanes.Http.Conn.run_writes,
  Lanes.Http.Conn.run_submits,
  Lanes.Http.Conn.run_buffer,
  Lanes.Http.Conn.run_slots,
  Lanes.Http.Conn.step_closed,
  Lanes.Http.Conn.step_notReading,
  Lanes.Http.Conn.step_reading,
  Lanes.Http.Conn.step_tick,
  Lanes.Http.Conn.answer_ignored,
  Lanes.Http.Conn.answer_waiting,
  Lanes.Http.Conn.answer_opens,
  Lanes.Http.Conn.step_submit_read,
  Lanes.Http.Conn.sendable_writable,
  Lanes.Http.Conn.read_encode,
  Lanes.Http.Conn.sendable_date,
  Lanes.Http.Conn.step_refused,
  Lanes.Http.Conn.take_refused,
  Lanes.Http.Conn.answer_opens_plain,
  Lanes.Http.Conn.Outflow.frame_last,
  Lanes.Http.Conn.take_unsent,
  Lanes.Http.Conn.expire_refused,
  Lanes.Http.Conn.look_more_iff,
  Lanes.Http.Conn.look_more,
  Lanes.Http.Conn.look_rest,
  Lanes.Http.Conn.step_remembers,
  Lanes.Http.Conn.run_remembers,
  Lanes.Http.Conn.Count.admit_le,
  Lanes.Http.Conn.Count.admit_iff,
  Lanes.Http.Conn.read_streamed,
  Lanes.Http.Conn.pulled_part,
  Lanes.Http.Conn.pulled_empty,
  Lanes.Http.Conn.pulled_ignored,
  Lanes.Http.Conn.pulled_large,
  Lanes.Http.Conn.flushStream_ended,
  Lanes.Http.Conn.step_ended_events,
  Lanes.Http.Conn.step_ending,
  Lanes.Http.Conn.step_stop_ending,
  Lanes.Http.Conn.step_answered_ending_events,
  Lanes.Http.Conn.step_answered_ending_bytes,
  Lanes.Http.Conn.flushStream_going,
  Lanes.Http.Conn.run_handed,
  Lanes.Http.Conn.wakeStream_bounded,
  Lanes.Http.Conn.wakeStream_remembers
]

-- Lanes.Web.Http.CookieSound
lanes_gate [
  Lanes.Http.readSetCookie_header,
  Lanes.Http.setCookie_read,
  Lanes.Http.parseCookies_cookieHeader,
  Lanes.Http.Request.sameOrigin_iff,
  Lanes.Http.Request.bodyWithin_iff
]

-- Lanes.Web.Http.Grammar
lanes_gate [
  Lanes.Http.visible_of_tokenChar,
  Lanes.Http.plain_of_visible
]

-- Lanes.Web.Http.Ops
lanes_gate [
  Lanes.Http.Ops.route?_default,
  Lanes.Http.Ops.route?_some,
  Lanes.Http.Ops.allows_eq_true,
  Lanes.Http.Ops.route?_metrics,
  Lanes.Http.Ops.route?_metrics_loopback,
  Lanes.Http.Ops.route?_hidden,
  Lanes.Http.Ops.route?_peer,
  Lanes.Http.Ops.answer_ready,
  Lanes.Http.Ops.lookup_bumpKey,
  Lanes.Http.Ops.RequestId.accept?_eq_some,
  Lanes.Http.Ops.RequestId.accept?_ofBytes,
  Lanes.Http.Ops.RequestId.header_tag,
  Lanes.Http.Ops.route?_allowed
]

-- Lanes.Web.Http.OpsSound
lanes_gate [
  Lanes.Http.Ops.Access.parse_line,
  Lanes.Http.Ops.Access.oneLine,
  Lanes.Http.Ops.Refused.parse_line,
  Lanes.Http.Ops.Refused.oneLine
]

-- Lanes.Web.Http.ReadRequestSound
lanes_gate [
  Lanes.Http.findL_lines,
  Lanes.Http.Request.read_extract,
  Lanes.Http.Request.read_append,
  Lanes.Http.Request.scanHead_more,
  Lanes.Http.Request.scanHead_holds,
  Lanes.Http.Request.Chunked.Holds.more,
  Lanes.Http.Request.Chunked.Holds.next,
  Lanes.Http.Request.read_more,
  Lanes.Http.Request.read_done,
  Lanes.Http.Request.read_wire,
  Lanes.Http.Request.read_wire_extract,
  Lanes.Http.Request.readHead_headWire,
  Lanes.Http.Request.read_lengthAndCoding,
  Lanes.Http.Request.read_twoLengths,
  Lanes.Http.Request.read_blankInName,
  Lanes.Http.Request.read_fold,
  Lanes.Http.Request.read_bareCR,
  Lanes.Http.Request.read_bareLF,
  Lanes.Http.Request.read_badChunkSize,
  Lanes.Http.Request.readHead_tokens,
  Lanes.Http.Request.read_tokens
]

-- Lanes.Web.Http.RouteSound
lanes_gate [
  Lanes.Http.Slug.ofString?_text,
  Lanes.Http.Slug.ofString?_eq_some,
  Lanes.Http.Route.link_target,
  Lanes.Http.Route.link_injective,
  Lanes.Http.Path.map_parse_eq_some,
  Lanes.Http.Path.refine_parse_eq_some,
  Lanes.Http.Path.refine_parse_eq_none,
  Lanes.Http.RoutePath.print_injective,
  Lanes.Http.Route.decode_link_segments
]

-- Lanes.Web.Http.Router.ServingSound
lanes_gate [
  Lanes.Http.Serving.step_pull_one,
  Lanes.Http.Serving.step_stepped_one,
  Lanes.Http.Serving.step_ended_drops,
  Lanes.Http.Serving.step_ended,
  Lanes.Http.Serving.step_lost,
  Lanes.Http.Serving.step_worked,
  Lanes.Http.Serving.step_closed_drops,
  Lanes.Http.Serving.step_closed_releases,
  Lanes.Http.Serving.step_cancel_drops,
  Lanes.Http.Serving.step_cancel_releases,
  Lanes.Http.Serving.step_resumed_late,
  Lanes.Http.Serving.step_lost_late,
  Lanes.Http.Serving.step_lost_answers,
  Lanes.Http.Serving.step_subscribed,
  Lanes.Http.Serving.enter_topRateLimit_refuses,
  Lanes.Http.Serving.enter_subRateLimit_cors,
  Lanes.Http.Serving.enter_mounts,
  Lanes.Http.Serving.enter_mounts_of_ne,
  Lanes.Http.Serving.step_stop,
  Lanes.Http.Serving.finish_response,
  Lanes.Http.Serving.finish_streamPull
]

-- Lanes.Web.Http.SseSound
lanes_gate [
  Lanes.Http.Sse.parse_written,
  Lanes.Http.Sse.Event.sanitize_valid
]

-- Lanes.Web.Http.SigV4Sound
lanes_gate [
  Lanes.SigV4.encode_chunks,
  Lanes.SigV4.decodePath_canonicalPath,
  Lanes.SigV4.sortQuery_perm,
  Lanes.SigV4.sortQuery_sorted,
  Lanes.SigV4.canonicalQuery_sortQuery,
  Lanes.SigV4.canonicalHeaders_sorted,
  Lanes.SigV4.mem_canonicalHeaders,
  Lanes.SigV4.canonicalHeaders_lower,
  Lanes.SigV4.target_sign
]

-- Lanes.Web.Http.Waiting
lanes_gate [
  Lanes.Http.Waiting.exec_handed,
  Lanes.Http.Waiting.exec_handed_nodup,
  Lanes.Http.Waiting.exec_waiting,
  Lanes.Http.Waiting.exec_answered,
  Lanes.Http.Waiting.exec_drain
]

-- Lanes.Web.Http.Wire
lanes_gate [
  Lanes.Http.Request.fields_framing,
  Lanes.Http.Request.head_plain,
  Lanes.Http.Request.fields_token,
  Lanes.Http.Request.target_visible,
  Lanes.Http.Response.read_ended,
  Lanes.Http.Request.headOnly_plain,
  Lanes.Http.Response.readHead_ended
]

-- Lanes.Web.Http.WebSocketSound
lanes_gate [
  Lanes.WebSocket.decode_encode,
  Lanes.WebSocket.applyMask_applyMask
]

-- Lanes.Web.Http.WireSound
lanes_gate [
  Lanes.Http.Response.read_more,
  Lanes.Http.Response.read_some,
  Lanes.Http.Response.read_append,
  Lanes.Http.Response.Seen.holds_start,
  Lanes.Http.Response.resume_holds,
  Lanes.Http.Response.resume_read,
  Lanes.Http.Response.look_more_iff,
  Lanes.Http.Response.Reader.receive_read,
  Lanes.Http.Response.read_wire,
  Lanes.Http.Response.read_wire_extract,
  Lanes.Http.Response.read_wireChunked,
  Lanes.Http.Response.read_wireChunked_extract,
  Lanes.Http.Response.read_wireAfter,
  Lanes.Http.Response.read_wireAfter_extract,
  Lanes.Http.Response.read_wireToEnd,
  Lanes.Http.Response.read_wireToEnd_open
]

-- Lanes.Web.Http.WebSocketSessionSound
lanes_gate [
  Lanes.WebSocket.size_closePayload,
  Lanes.WebSocket.Conn.receive_sends,
  Lanes.WebSocket.Session.step_delivers,
  Lanes.WebSocket.Session.step_withSystem,
  Lanes.WebSocket.Session.fragments_carries,
  Lanes.WebSocket.Session.start_inv,
  Lanes.WebSocket.Session.step_push,
  Lanes.WebSocket.Session.step_push_full,
  Lanes.WebSocket.Session.start_outboxBounded,
  Lanes.WebSocket.Session.step_outboxBounded,
  Lanes.WebSocket.Session.step_write_bounded,
  Lanes.WebSocket.Session.step_writes
]

-- Lanes.Web.Http.MultipartSound
lanes_gate [
  Lanes.Multipart.parse_write,
  Lanes.Multipart.parse_tooLarge,
  Lanes.Multipart.length_le_of_parse,
  Lanes.Multipart.headers_le_of_parse,
  Lanes.Multipart.name?_field,
  Lanes.Multipart.filename?_file
]

-- Lanes.Web.Http.MediaTypeSound
lanes_gate [
  Lanes.MediaType.parse_format,
  Lanes.MediaType.parse_format_eq,
  Lanes.MediaType.parse_print,
  Lanes.MediaType.isQdtext_of,
  Lanes.MediaType.quoted_esc
]
-- Lanes.Web.Http.Shutdown
lanes_gate [
  Lanes.Http.Shutdown.step_signal,
  Lanes.Http.Shutdown.step_stopping,
  Lanes.Http.Shutdown.step_stop,
  Lanes.Http.Shutdown.step_deadline
]

-- Lanes.Web.Http.LiveWireSound
lanes_gate [
  Lanes.Http.Live.within_meets,
  Lanes.Http.Live.covered_touches,
  Lanes.Http.Live.next_changed,
  Lanes.Http.Live.next_refused,
  Lanes.Http.Live.next_share,
  Lanes.Http.Live.next_some
]

-- Lanes.Web.Http.Router.Endpoint
lanes_gate [
  Lanes.Http.SubRouter.mount_sessionOf_cookie,
  Lanes.Http.Router.sessionOf_cookie
]

-- Lanes.Web.LiveState
lanes_gate [
  Lanes.Http.Router.liveOptions_sessionOf_given,
  Lanes.Http.Router.liveOptions_sessionOf_router
]

-- Lanes.Web.LiveStateSound
lanes_gate [
  Lanes.Http.Live.StreamTable.undoUpsert_other,
  Lanes.Http.Live.StreamTable.upsertSub_undo_other,
  Lanes.Http.Live.StreamTable.undoUpsert_index,
  Lanes.Http.Live.StreamTable.disconnect_releases,
  Lanes.Http.Live.StreamTable.evict_absent,
  Lanes.Http.Live.StreamTable.told_releases,
  Lanes.Http.Live.StreamTable.claim_once,
  Lanes.Http.Live.StreamTable.room_of_under,
  Lanes.Http.Live.StreamTable.room_share
]

-- Lanes.Web.Http.StreamingSound
lanes_gate [
  Lanes.Http.Streaming.Heads.lookup_enter,
  Lanes.Http.Streaming.Heads.mem_enter,
  Lanes.Http.Streaming.ask_pull,
  Lanes.Http.Streaming.ask_submit,
  Lanes.Http.Streaming.event_pull,
  Lanes.Http.Streaming.event_whole,
  Lanes.Http.Streaming.sentDue_taken,
  Lanes.Http.Streaming.sentDue_of,
  Lanes.Http.Streaming.frontStream_replaces,
  Lanes.Http.Streaming.frontStream_keeps,
  Lanes.Http.Streaming.Heads.mem_enter_of
]

-- Lanes.Web.Http.SealedCookieSound
lanes_gate [
  Lanes.Http.SealedCookie.make_eq_some,
  Lanes.Http.SealedCookie.make_eq_none,
  Lanes.Http.SealedCookie.make_attributes,
  Lanes.Http.SealedCookie.clear_attributes,
  Lanes.Http.SealedCookie.read_make,
  Lanes.Http.SealedCookie.read_make_expired
]

-- Lanes.Web.Http.Static
lanes_gate [
  Lanes.Http.Static.serve_non_get,
  Lanes.Http.Static.respond_not_modified,
  Lanes.Http.Static.respond_ok
]

-- Lanes.Web.Html.Form
lanes_gate [
  Lanes.Form.runData_ok_valid,
  Lanes.Form.overrideMethod_nonForm
]

-- Lanes.Web.Http.RouteSound
lanes_gate [
  Lanes.Http.Route.disjoint_of_method,
  Lanes.Http.Route.disjoint_of_pre
]

-- Lanes.Web.Http.RouterSound
lanes_gate [
  Lanes.Http.defaultCheckCsrf_none_origin,
  Lanes.Http.defaultCheckCsrf_bearer,
  Lanes.Http.defaultCheckCsrf_cookie_none_keys,
  Lanes.Http.defaultCheckCsrf_missing_origin_headers,
  Lanes.Http.defaultCheckCsrf_anon_none_keys,
  Lanes.Http.defaultCheckCsrf_anon_missing_cookie,
  Lanes.Http.AuthScheme.checkCsrf_eq_default,
  Lanes.WebSocket.Session.push_close,
  Lanes.Http.checkCsrf_none_origin,
  Lanes.Http.defaultCheckCsrf_cross_origin,
  Lanes.Http.defaultCheckCsrf_cookie_token,
  Lanes.Http.AuthScheme.checkCsrf_cross_origin,
  Lanes.Http.AuthScheme.checkCsrf_cookie_token,
  Lanes.Http.AuthScheme.extract_of_verify,
  Lanes.Http.AuthScheme.extract_viaCookie,
  Lanes.Http.checkCsrf_bearer,
  Lanes.Http.checkCsrf_cookie_none_keys,
  Lanes.Http.checkCsrf_missing_origin_headers,
  Lanes.Http.checkCsrf_anon_none_keys,
  Lanes.Http.checkCsrf_anon_missing_cookie,
  Lanes.Http.anonCsrf_verify_valid,
  Lanes.Http.anonCsrf_verify_expired,
  Lanes.Http.stripPrefix_eq_some,
  Lanes.Http.rateLimit_check_bounded
]

-- Lanes.Web.Http.CorsSound
lanes_gate [
  Lanes.Http.Cors.never_wildcard_with_credentials,
  Lanes.Http.Cors.allowList_exact,
  Lanes.Http.Cors.duplicate_origin_disallowed,
  Lanes.Http.Cors.disallowed_origin_unchanged,
  Lanes.Http.Cors.preflight_disallowed_forbidden
]

-- Lanes.Web.Http.Ops
lanes_gate [Lanes.Http.Ops.TraceParent.accept?_safe]

-- Lanes.Web.Auth.Token
lanes_gate [
  Lanes.Auth.unbox?_box,
  Lanes.Auth.unbox?_box_rotate,
  Lanes.Auth.unbox?_box_expired,
  Lanes.Auth.Box.box_eq_none,
  Lanes.Auth.Box.box_eq_some_of_size,
  Lanes.Auth.Box.unbox?_box,
  Lanes.Auth.Box.unbox?_box_rotate,
  Lanes.Auth.Box.unbox?_box_expired,
  Lanes.Auth.Box.unbox?_eq_some,
  Lanes.Auth.Box.unbox?_oversize
]

-- Lanes.Web.Http.Wire
lanes_gate [
  Lanes.Http.Request.fieldsKeepAlive_framing,
  Lanes.Http.Response.keepAlive_not_ended,
  Lanes.Http.Response.keepAlive_exact_end,
  Lanes.Http.Response.keepAlive_no_close,
  Lanes.Http.Response.keepAlive_not_toEnd
]

-- Lanes.Web.Http.Proxy
lanes_gate [
  Lanes.Http.Client.Proxy.connectAuthority_visible,
  Lanes.Http.Client.Proxy.connectLines_plain,
  Lanes.Http.Client.Proxy.readConnectResponse_ended,
  Lanes.Http.Client.Proxy.readConnectResponse_established_2xx,
  Lanes.Http.Client.Proxy.readConnectResponse_limit
]

-- Lanes.Web.Http.LiveWireSound
lanes_gate [
  Lanes.Http.Live.span?_wholeTable,
  Lanes.Http.Live.subHandle?_valid,
  Lanes.Http.Live.SubRequest.ofJson?_toJson,
  Lanes.Http.Live.SubResponse.ofJson?_toJson
]

-- Lanes.Web.Http.Basic
lanes_gate [
  Lanes.Http.Request.form_parseMultipart,
  Lanes.Http.Request.file?_parseMultipart
]

-- Lanes.Web.Http.TrustedProxy
lanes_gate [
  Lanes.Http.TrustedProxyConfig.resolveClient_untrusted_ignores_xff,
  Lanes.Http.TrustedProxyConfig.resolveClient_none_peer_ignores_xff,
  Lanes.Http.TrustedProxyConfig.resolveClient_empty_trusted_ignores_xff
]

-- Lanes.Web.Http.Negotiate
lanes_gate [
  Lanes.Http.prefersJson_no_accept,
  Lanes.Http.formatError_json_accept,
  Lanes.Http.formatError_text_default
]

-- Lanes.Web.Http.Route
lanes_gate [
  Lanes.Http.Path.parseInt64?_printInt64,
  Lanes.Http.Path.printInt64_of_parseInt64?,
  Lanes.Http.RoutePath.match?_link,
  Lanes.Http.Route.under_link,
  Lanes.Http.Route.match?_link
]

-- Lanes.Web.Http.RouteSound
lanes_gate [
  Lanes.Http.RoutePath.link_target,
  Lanes.Http.Route.match?_target
]

-- Lanes.Web.Http.Static
lanes_gate [
  Lanes.Http.Static.respond_not_modified_since,
  Lanes.Http.Static.respond_partial_content,
  Lanes.Http.Static.respond_stale_range,
  Lanes.Http.Static.respond_range_not_satisfiable,
  Lanes.Http.Static.fingerprintPath_ne_nil,
  Lanes.Http.Static.Asset.fingerprinted_path_nonempty,
  Lanes.Http.Static.Asset.fingerprinted_serves_url,
  Lanes.Http.Static.Asset.fingerprinted_not_modified
]

-- Lanes.Web.Http.Router
lanes_gate [
  Lanes.Http.guard_maxBody,
  Lanes.Http.guard_auth,
  Lanes.Http.guard_csrf,
  Lanes.Http.guard_authz
]

-- Lanes.Web.Http.RouterSound
lanes_gate [
  Lanes.Http.Router.decide_requires_auth,
  Lanes.Http.Router.decide_enforces_csrf,
  Lanes.Http.Router.decide_enforces_maxBody,
  Lanes.Http.Router.decide_enforces_authz,
  Lanes.Http.Router.methodNotAllowed_405,
  Lanes.Http.Router.findEndpoint_eq_none,
  Lanes.Http.Router.subPreflight?_eq_none,
  Lanes.Http.Router.subPreflight?_eq_fast,
  Lanes.Http.Router.trailingSlash_redirect_308,
  Lanes.Http.TrailingSlashPolicy.redirectTarget?_not_protocolRelative,
  Lanes.Http.Router.forall_routes,
  Lanes.Http.Router.forall_routes_auth_pure,
  Lanes.Http.Router.findEndpoint_head_allowHead
]

-- Lanes.Web.Http.Router.Policy
lanes_gate [
  Lanes.Http.guard_authz_checkDb,
  Lanes.Http.guard_db_admits,
  Lanes.Http.AuthScheme.admittedBy_db
]

-- Lanes.Web.Http.RouterSound
lanes_gate [
  Lanes.Http.Router.prepareRequest_get,
  Lanes.Http.Router.lowercaseHeaders_lowercaseHeaders,
  Lanes.Http.Router.prepareRequest_lowercaseHeaders,
  Lanes.Http.Router.normalizeReq_strict,
  Lanes.Http.SubRouter.mem_mount,
  Lanes.Http.Router.mem_of,
  Lanes.Http.Router.forall_mem_of,
  Lanes.Http.Router.decide_of_findEndpoint,
  Lanes.Http.Router.decide_enforces_authz_checkDb,
  Lanes.Http.Router.commands_allowed,
  Lanes.Http.guard_commandsHold,
  Lanes.Http.AuthScheme.Resolves.names,
  Lanes.Http.AuthScheme.resolves_of_admittedBy,
  Lanes.Http.Loopback.ReadFault.answer_answers,
  Lanes.Http.Loopback.ofSchema_runQuery_answers,
  Lanes.Http.Loopback.restart_outside,
  Lanes.Http.PathPat.disjoint_sound,
  Lanes.Http.Route.disjoint_of_pattern,
  Lanes.Http.MountedEndpoint.disjoint_sound,
  Lanes.Http.PathPat.accepts_exact_lit,
  Lanes.Http.Router.findEndpoint_of_mem,
  Lanes.Http.Router.findEndpoint_of_unique,
  Lanes.Http.SubRouter.mountEndpoint_run_eq,
  Lanes.Http.Router.decide_eq_of_unique,
  Lanes.Http.Router.decide_link,
  Lanes.Http.Router.decide_read_link,
  Lanes.Http.Endpoint.read_commandsHold,
  Lanes.Http.Endpoint.write_commandsHold,
  Lanes.Http.Endpoint.writeGet_commandsHold,
  Lanes.Http.HandlerM.commandsHold_andThen,
  Lanes.Http.Loopback.NoWatch.handlerAndThen,
  Lanes.Http.Loopback.ReadQueriesAgree.handlerAndThen,
  Lanes.Http.HandlerM.ofOutcome_eq_error_iff,
  Lanes.Http.HandlerM.answer_eq,
  Lanes.Http.HandlerM.answerAfter_andThen_query,
  Lanes.Http.HandlerM.answerAfter_andThen_cmd,
  Lanes.Http.HandlerM.answerAfter_andThen_total,
  Lanes.Http.HandlerM.answerAfter_andThen_call,
  Lanes.Http.HandlerM.answerAfter_txn_ok_fault,
  Lanes.Http.HandlerM.answerAfter_live,
  Lanes.Http.HandlerM.answerAfter_liveTotal,
  Lanes.Http.HandlerM.instLawfulMonadOf,
  Lanes.Http.HandlerM.commandsHold_bind,
  Lanes.Http.HandlerM.commandsHold_cmd,
  Lanes.Http.HandlerM.commandsHold_live,
  Lanes.Http.HandlerM.commandsHold_liveTotal,
  Lanes.Http.HandlerM.commandsHold_answer,
  Lanes.Http.Loopback.NoWatch.handlerBind,
  Lanes.Http.Loopback.NoWatch.handlerAnswer,
  Lanes.Http.Loopback.ReadQueriesAgree.handlerBind,
  Lanes.Http.Loopback.ReadQueriesAgree.handlerQuery,
  Lanes.Http.Loopback.ReadQueriesAgree.handlerTotal,
  Lanes.Http.Loopback.ReadQueriesAgree.handlerAnswer,
  Lanes.Http.HandlerM.commandsHold_monadLift,
  Lanes.Http.Loopback.NoWatch.handlerLift,
  Lanes.Http.Loopback.ReadQueriesAgree.handlerLift,
  Lanes.Http.Loopback.ReadQueriesAgree.handlerRandomBytes,
  Lanes.Http.Loopback.ReadQueriesAgree.handlerCompute,
  Lanes.Http.Loopback.ReadQueriesAgree.handlerCall,
  Lanes.Http.Router.of_endpoints,
  Lanes.Http.Router.mem_of_cons,
  Lanes.Http.Router.mem_of_nil,
  Lanes.Http.Router.of_subRouters,
  Lanes.Http.Router.pairwise_of_subRoutersDistinct,
  Lanes.Http.Router.subRouter_ne_of_subRoutersDistinct,
  Lanes.Http.Router.subRoutersDistinct_of_routesDisjoint,
  Lanes.Http.Router.repeatedSubRouters_ne_nil,
  Lanes.Http.SubRouter.mount_subRouter,
  Lanes.Http.Router.auth_required_iff,
  Lanes.Http.SubRouter.csrf_of_mem_mount,
  Lanes.Http.SubRouter.not_matchesReq_of_hasNoMutating,
  Lanes.Http.Router.enforces_csrf_of_subrouters,
  Lanes.Http.SubRouter.mountEndpoint_commandsHold,
  Lanes.Http.SubRouter.mountEndpoint_commandsHold_ctx,
  Lanes.Http.Router.subPreflight?_none_of_ne_options,
  Lanes.Http.PathPat.accepts_prefixWild,
  Lanes.Http.MountedEndpoint.method_of_matchesReq,
  Lanes.Http.MountedEndpoint.matchesReq_eq_false_of_disjoint,
  Lanes.Http.SubRouter.mountEndpoint_mem_of,
  Lanes.Http.SubRouter.stripPrefix_of_matchesReq,
  Lanes.Http.AuthScheme.verifyOk_of_verify_none,
  Lanes.Http.AuthScheme.verifyOk_congr,
  Lanes.Http.AuthScheme.authenticate_congr,
  Lanes.Http.AuthScheme.authenticate_eq_extract
]

-- Lanes.Web.Http.Cache
lanes_gate [
  Lanes.Http.Cache.revalidate_match,
  Lanes.Http.Cache.revalidate_full,
  Lanes.Http.Cache.stamp_cacheControl,
  Lanes.Http.Cache.stamp_etag,
  Lanes.Http.Cache.stamp_setsCookie,
  Lanes.Http.Cache.stamp_vary
]

-- Lanes.Web.Http.Router.Cache
lanes_gate [
  Lanes.Http.Cache.mapResponse_safe,
  Lanes.Http.Cache.answer_safe,
  Lanes.Http.Cache.effective_isPublic,
  Lanes.Http.Cache.effective_noStore,
  Lanes.Http.Cache.effective_declared,
  Lanes.Http.Cache.answer_notModified,
  Lanes.Http.Cache.answer_full,
  Lanes.Http.Cache.answer_private,
  Lanes.Http.Cache.answer_noStore,
  Lanes.Http.Cache.answer_head
]

-- Lanes.Web.Http.Router.LoopbackSound
lanes_gate [
  Lanes.Http.Loopback.runProgram_read_congr,
  Lanes.Http.Loopback.runProgram_liveRead_congr,
  Lanes.Http.Loopback.live_congr,
  Lanes.Http.Loopback.read_confidential,
  Lanes.Http.Loopback.liveRead_confidential,
  Lanes.Http.Loopback.runQuerySql_eq_runQuery,
  Lanes.Http.Loopback.ReadQueriesAgree.of_sql,
  Lanes.Http.Loopback.runProgram_read_sql_congr,
  Lanes.Http.Loopback.read_confidential_sql,
  Lanes.Http.Loopback.ReadQueriesAgree.handlerLive,
  Lanes.Http.Loopback.ReadQueriesAgree.handlerLiveTotal,
  Lanes.Http.Loopback.FaultsBy.runQuery_eq,
  Lanes.Http.Router.route_endpoint_mem,
  Lanes.Http.Loopback.send_eq_execProgram,
  Lanes.Http.Loopback.send_of_not_subRoutersDistinct,
  Lanes.Http.Loopback.runProgram_liftMem,
  Lanes.Http.Loopback.runProgram_liftMem_memory,
  Lanes.Http.Loopback.runProgram_mapMem
]

-- Lanes.Web.Http.LiveWireSound
lanes_gate [Lanes.Http.Live.subCookie_scoped]

-- Lanes.Web.Auth.RowsSound
lanes_gate [
  Lanes.Auth.Rows.Sessions.close_refuses,
  Lanes.Auth.Rows.Failures.failed_bounded,
  Lanes.Auth.Rows.OAuthStates.claim_refuses_of_contains,
  Lanes.Auth.Rows.OAuthStates.claim_once,
  Lanes.Auth.Rows.OAuthStates.pruneBefore_preserves_unexpired,
  Lanes.Auth.Rows.Sessions.pruneTask_retention,
  Lanes.Auth.Rows.Sessions.pruneTask_takes_ended,
  Lanes.Auth.Rows.Sessions.wpTotal_pruneBefore,
  Lanes.Auth.Rows.Sessions.pruneBefore_takes_ended,
  Lanes.Auth.Rows.Sessions.pruneBefore_preserves_started,
  Lanes.Auth.Rows.Sessions.pruneBefore_writesOnly
]

-- Lanes.Web.ServerConfigSound
lanes_gate [
  Lanes.Http.ServerConfig.perCorePending_max_zero,
  Lanes.Http.ServerConfig.perCorePending_max_le,
  Lanes.Http.ServerConfig.perCorePending_max_pos,
  Lanes.Http.clampUInt32_le
]

-- Lanes.Web.Http.ClientSound
lanes_gate [
  Lanes.Http.Client.joinChunks_eq,
  Lanes.Http.Client.canDefer_false_of_ended,
  Lanes.Http.Client.canDefer_false_of_over_limit,
  Lanes.Http.Client.canDefer_true_iff,
  Lanes.Http.Client.canDefer_resume_more,
  Lanes.Http.Client.isSafeToRetry_mutating_false
]

-- Lanes.Web.Http.ClientPoolSound
lanes_gate [
  Lanes.Http.ClientPool.Origins.size_bounded,
  Lanes.Http.ClientPool.Origins.closed_rejects,
  Lanes.Http.ClientPool.Origins.closed_touch_rejects,
  Lanes.Http.ClientPool.Origins.closed_stays,
  Lanes.Http.ClientPool.Origins.lru_evicts_oldest,
  Lanes.Http.ClientPool.Origins.acquire_fresh_admits,
  Lanes.Http.ClientPool.Origins.touch_promotes_mru,
  Lanes.Http.ClientPool.Origins.nodup_preserved,
  Lanes.Http.ClientPool.Attempt.unsafe_never_retries,
  Lanes.Http.ClientPool.Attempt.unsafe_stale_fails,
  Lanes.Http.ClientPool.Attempt.stale_retry_at_most_once,
  Lanes.Http.ClientPool.Attempt.second_stale_fails,
  Lanes.Http.ClientPool.Attempt.idle_skip_bounded,
  Lanes.Http.ClientPool.Attempt.idle_skip_exhausted_terminates,
  Lanes.Http.ClientPool.Attempt.deadline_begin_fails,
  Lanes.Http.ClientPool.Attempt.deadline_checkedOut_terminates,
  Lanes.Http.ClientPool.Attempt.deadline_stale_fails,
  Lanes.Http.ClientPool.Attempt.deadline_ok_fails,
  Lanes.Http.ClientPool.Attempt.ok_before_deadline_succeeds,
  Lanes.Http.ClientPool.Attempt.safe_retries_stale_once_and_succeeds
]

-- Lanes.Web.LiveStateSound
lanes_gate [
  Lanes.Http.Live.StreamTable.startKey_postgres_watched_refused,
  Lanes.Http.Live.StreamTable.evict_erases_active,
  Lanes.Http.Live.StreamTable.evict_marks_gone,
  Lanes.Http.Live.StreamTable.takeOut_revoked_noop,
  Lanes.Http.Live.StreamTable.createSub_bounded,
  Lanes.Http.Live.StreamTable.hydrateStateless_bounded,
  Lanes.Http.Live.StreamTable.closeSub_mismatch_noop,
  Lanes.Http.Live.StreamTable.pull_revoked_expired,
  Lanes.Http.Live.StreamTable.pull_foreign_finished,
  Lanes.Http.Live.StreamTable.pull_mismatch_denied,
  Lanes.Http.Response.readHead_empty_body
]
-- Lanes.Web.Http.Router.EndpointSound
lanes_gate [Lanes.Http.Endpoint.Kind.answersFaults, Lanes.Http.SubRouter.mountEndpoint_cacheSafe]

-- Lanes.Web.Http.Router.WebSocketSound
lanes_gate [
  Lanes.Http.checkWsOrigin_none_origin_cookie_false,
  Lanes.Http.checkWsOrigin_none_origin_header_false,
  Lanes.Http.checkWsOrigin_cross_origin_false,
  Lanes.Http.checkWsOrigin_same_origin_true,
  Lanes.Http.Endpoint.ws_resultCommandsHold,
  Lanes.Http.Endpoint.ws_topic_poll_independent,
  Lanes.Http.Endpoint.ws_changes_independent
]

-- Lanes.Web.Http.WsTopicSound
lanes_gate [
  Lanes.Http.WsTopic.Topic.ring_bounded,
  Lanes.Http.WsTopic.Topic.headCursor_mono,
  Lanes.Http.WsTopic.Topic.ring_sorted,
  Lanes.Http.WsTopic.Topic.subCursor?_init,
  Lanes.Http.WsTopic.Topic.subCursor?_leave,
  Lanes.Http.WsTopic.Topic.subCursor?_advanceSub_self,
  Lanes.Http.WsTopic.Topic.subCursor?_advanceSub_ne,
  Lanes.Http.WsTopic.Topic.advanceSub_of_none,
  Lanes.Http.WsTopic.Topic.subCursor?_join_lagged,
  Lanes.Http.WsTopic.Topic.subCursor?_join_ok,
  Lanes.Http.WsTopic.Topic.subCursor?_join_ne,
  Lanes.Http.WsTopic.Topic.no_duplicate_delivery,
  Lanes.Http.WsTopic.Topic.no_duplicate_push_pairs,
  Lanes.Http.WsTopic.Topic.no_silent_drop,
  Lanes.Http.WsTopic.Hub.topics_bounded,
  Lanes.Http.WsTopic.Hub.leave_topics_bounded,
  Lanes.Http.WsTopic.Hub.applyPoll_topics_bounded,
  Lanes.Http.WsTopic.Hub.leave_last_erases,
  Lanes.Http.WsTopic.ChangeQueue.push_bounded,
  Lanes.Http.WsTopic.ChangeQueue.push_lost_sticky,
  Lanes.Http.WsTopic.ChangeQueue.push_heard_lost,
  Lanes.Http.WsTopic.ChangeQueue.push_over_lost,
  Lanes.Http.WsTopic.ChangeQueue.push_commit_mem,
  Lanes.Http.WsTopic.ChangeHub.join_topics_bounded,
  Lanes.Http.WsTopic.ChangeHub.leave_topics_bounded,
  Lanes.Http.WsTopic.ChangeHub.pushAll_topics_bounded,
  Lanes.Http.WsTopic.ChangeHub.leave_last_erases,
  Lanes.Http.Router.commands_allowed_all
]

-- Lanes.Web.Auth.RowsSound

lanes_gate [
  Lanes.Auth.Rows.Failures.wpTotal_readRow,
  Lanes.Auth.Rows.Failures.wpTotal_locked,
  Lanes.Auth.Rows.Failures.wpTotal_failed,
  Lanes.Auth.Rows.Failures.wpTotal_succeeded,
  Lanes.Auth.Rows.Failures.wpTotal_unlock,
  Lanes.Auth.Rows.Sessions.wpTotal_create,
  Lanes.Auth.Rows.Sessions.wpTotal_close,
  Lanes.Auth.Rows.Sessions.wpTotal_accepts
]

-- Lanes.Web.MailSound

lanes_gate [
  Lanes.Mail.Address.no_crlf,
  Lanes.Mail.Subject.no_crlf,
  Lanes.Mail.Address.utf8ByteSize_le,
  Lanes.Mail.Subject.length_le,
  Lanes.Mail.Message.fromJson?_toJson,
  Lanes.Mail.Message.toJson_plain,
  Lanes.Mail.Message.payload_lawful,
  Lanes.Mail.Transport.httpVerdict_2xx,
  Lanes.Mail.Transport.httpVerdict_429,
  Lanes.Mail.Transport.httpVerdict_5xx,
  Lanes.Mail.Transport.httpVerdict_4xx_permanent,
  Lanes.Mail.Transport.httpJson?_carries_key
]

-- Lanes.Web.LiveStateSound
lanes_gate [
  Lanes.Http.Live.StreamTable.startKey_given,
  Lanes.Http.Live.StreamTable.takeOut_absent_noop,
  Lanes.Http.Live.StreamTable.room_ok,
  Lanes.Http.Live.StreamTable.pull_absent_finished,
  Lanes.Http.Live.Shell.HeapOrdered.empty,
  Lanes.Http.Live.Shell.HeapOrdered.min_le,
  Lanes.Http.Live.Shell.heapPush_ordered,
  Lanes.Http.Live.Shell.heapPop_empty,
  Lanes.Http.Live.Shell.heapPop_ordered,
  Lanes.Http.Live.Shell.minExpiry_empty,
  Lanes.Http.Live.Shell.minExpiry_eq_fallback_of_isEmpty,
  Lanes.Http.Live.Shell.minExpiry_le,
  Lanes.Http.Live.StreamTable.revokeSession_preserves_meta,
  Lanes.Http.Live.StreamTable.revokeSession_marks_matching,
  Lanes.Http.Live.StreamTable.revokeSession_all_matching_revoked,
  Lanes.Http.Live.StreamTable.revokeSession_preserves_other,
  Lanes.Http.Live.StreamTable.revokeSession_preserves_absent,
  Lanes.Http.Live.StreamTable.attachSub_missing,
  Lanes.Http.Live.StreamTable.attachSub_stale_handle,
  Lanes.Http.Live.StreamTable.attachSub_revoked,
  Lanes.Http.Live.StreamTable.attachSub_mismatch,
  Lanes.Http.Live.StreamTable.attachSub_expired,
  Lanes.Http.Live.StreamTable.attachSub_ok,
  Lanes.Http.Live.StreamTable.removeSub_missing,
  Lanes.Http.Live.StreamTable.removeSub_revoked,
  Lanes.Http.Live.StreamTable.removeSub_mismatch,
  Lanes.Http.Live.StreamTable.removeSub_ok,
  Lanes.Http.Live.StreamTable.expireCandidates_overdue,
  Lanes.Http.Live.StreamTable.expireCandidates_fresh,
  Lanes.Http.Live.StreamTable.expireCandidates_outside,
  Lanes.Http.Live.StreamTable.expireCandidates_stale_sound,
  Lanes.Http.Live.StreamTable.expireCandidates_preserves_owners,
  Lanes.Http.Live.StreamTable.WellFormed.empty,
  Lanes.Http.Live.StreamTable.own_clientConns,
  Lanes.Http.Live.StreamTable.disown_own_clientConns,
  Lanes.Http.Live.StreamTable.WellFormed.evict,
  Lanes.Http.Live.StreamTable.WellFormed.told,
  Lanes.Http.Live.StreamTable.WellFormed.createSub,
  Lanes.Http.Live.StreamTable.WellFormed.rollbackSub,
  Lanes.Http.Live.StreamTable.WellFormed.revokeSession,
  Lanes.Http.Live.StreamTable.WellFormed.expireCandidates,
  Lanes.Http.Live.StreamTable.WellFormed.attachSub,
  Lanes.Http.Live.StreamTable.WellFormed.removeSub,
  Lanes.Http.Live.StreamTable.WellFormed.disconnect
]

