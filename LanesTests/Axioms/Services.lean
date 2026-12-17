/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lanes.Proofs
import Lanes.Services
import Lanes.Services.Sqlite.Attempt

/-! Axiom gates for `Lanes/Services/` (see `LanesTests/Axioms.lean`). -/

-- Lanes.Services.Postgres.Bytes
lanes_gate [
  Lanes.Postgres.inverse_byte,
  Lanes.Postgres.inverse_u16,
  Lanes.Postgres.inverse_u32,
  Lanes.Postgres.inverse_str,
  Lanes.Postgres.inverse_value,
  Lanes.Postgres.take_append,
  Lanes.Postgres.untilNul_append,
  Lanes.Postgres.many_append,
  Lanes.Postgres.inverse_list16,
  Lanes.Postgres.getTerminated_append,
  Lanes.Postgres.whole_append
]

-- Lanes.Services.Postgres.ConnSound
lanes_gate [
  Lanes.Postgres.Conn.messages_ends,
  Lanes.Postgres.Conn.messages_beginThen,
  Lanes.Postgres.Conn.use_prepared,
  Lanes.Postgres.Conn.use_prepare,
  Lanes.Postgres.Conn.run_prepared,
  Lanes.Postgres.Conn.step_grows,
  Lanes.Postgres.Conn.run_named,
  Lanes.Postgres.Conn.run_fifo,
  Lanes.Postgres.Conn.step_fifo,
  Lanes.Postgres.Conn.outcome_committed,
  Lanes.Postgres.Conn.outcome_batchCommitted,
  Lanes.Postgres.Conn.outcome_batchCommit_ne_rolledBack_of_commit,
  Lanes.Postgres.Conn.submit_batchCommit_idle_refused,
  Lanes.Postgres.Conn.submit_batchCommit_nonempty_refused,
  Lanes.Postgres.Conn.step_committed,
  Lanes.Postgres.Conn.step_query,
  Lanes.Postgres.Conn.valid_decode,
  Lanes.Postgres.Conn.encode_wire,
  Lanes.Postgres.Conn.step_closed,
  Lanes.Postgres.Conn.step_lost,
  Lanes.Postgres.Conn.run_queue,
  Lanes.Postgres.Conn.start_queue,
  Lanes.Postgres.Conn.step_buffer,
  Lanes.Postgres.Conn.run_kept,
  Lanes.Postgres.Conn.onMessage_saslFinal,
  Lanes.Postgres.Conn.onMessage_requireScram,
  Lanes.Postgres.Conn.onMessage_sasl_authOk,
  Lanes.Postgres.Conn.onMessage_opened,
  Lanes.Postgres.Conn.tls_first,
  Lanes.Postgres.Conn.run_beforeTls,
  Lanes.Postgres.Conn.step_beforeTls,
  Lanes.Postgres.Conn.step_refusedTls,
  Lanes.Postgres.Conn.step_startTls,
  Lanes.Postgres.Conn.step_secured,
  Lanes.Postgres.Conn.choose_endPoint,
  Lanes.Postgres.Conn.choose_require,
  Lanes.Postgres.Conn.run_bound,
  Lanes.Postgres.Conn.onMessage_binds
]

-- Lanes.Services.Postgres.Settings
lanes_gate [Lanes.Postgres.Client.Config.sslmode_default]

-- Lanes.Services.Postgres.Live
lanes_gate [Lanes.Postgres.Live.changes_size]

-- Lanes.Services.Postgres.LiveSound
lanes_gate [
  Lanes.Postgres.Live.cell?_cell,
  Lanes.Postgres.Live.change?_change,
  Lanes.Postgres.Live.changes?_unread,
  Lanes.Postgres.Live.changes?_changes_exact,
  Lanes.Postgres.Live.changes?_changes_coarsened,
  Lanes.Postgres.Live.changes?_changes_sound,
  Lanes.Postgres.Live.Reader.told_touches,
  Lanes.Postgres.Live.Reader.heard_unread_lost
]

-- Lanes.Services.Postgres.MessageSound
lanes_gate [
  Lanes.Postgres.Backend.read_encode,
  Lanes.Postgres.Backend.decodeBody_body,
  Lanes.Postgres.Frontend.decode_encode,
  Lanes.Postgres.Frontend.encode_eq_wire,
  Lanes.Postgres.Backend.decode_eq_decodeBody,
  Lanes.Postgres.Frame.read_more,
  Lanes.Postgres.Frame.read_done
]

-- Lanes.Services.Postgres.Scram
lanes_gate [
  Lanes.Postgres.Scram.respond_nonce,
  Lanes.Postgres.Scram.respond_iterations,
  Lanes.Postgres.Scram.respond_binds,
  Lanes.Postgres.Scram.Binding.data_endPoint,
  Lanes.Postgres.Scram.saslPrep_ascii
]

-- Lanes.Services.Postgres.Script
lanes_gate [
  Lanes.Postgres.Script.bind_assoc,
  Lanes.Postgres.Script.run_bind,
  Lanes.Postgres.Script.run_exec
]

-- Lanes.Services.Postgres.Attempt
lanes_gate [
  Lanes.Postgres.LiveStage.next_open,
  Lanes.Postgres.LiveStage.next_committed,
  Lanes.Postgres.LiveStage.next_commit,
  Lanes.Postgres.LiveStage.next_batchCommit,
  Lanes.Postgres.LiveStage.next_announce_commit,
  Lanes.Postgres.LiveStage.advance_open,
  Lanes.Postgres.LiveStage.advance_committed,
  Lanes.Postgres.LiveStage.advance_begins,
  Lanes.Postgres.DbFrontier.collect_both_fits,
  Lanes.Postgres.DbFrontier.collect_bothK_final_fits,
  Lanes.Postgres.DbFrontier.collect_both_over
]

-- Lanes.Services.Postgres.ConnSound
lanes_gate [
  Lanes.Postgres.Conn.touchPrepared_length,
  Lanes.Postgres.Conn.touchPrepared_mem
]

-- Lanes.Services.Postgres.Settings
lanes_gate [
  Lanes.Postgres.SslMode.defaultFor_loopback,
  Lanes.Postgres.SslMode.defaultFor_remote,
  Lanes.Postgres.SslMode.defaultFor_disable,
  Lanes.Postgres.Address.name_remote,
  Lanes.Postgres.SslMode.defaultForAll_disable,
  Lanes.Postgres.SslMode.defaultForAll_single,
  Lanes.Postgres.TargetSessionAttrs.accepts_readWrite,
  Lanes.Postgres.TargetSessionAttrs.accepts_primary,
  Lanes.Postgres.TargetSessionAttrs.passes_last,
  Lanes.Postgres.PassFile.ownerOnly_bits
]

-- Lanes.Services.Postgres.CoreState
lanes_gate [
  Lanes.Postgres.slices_sum,
  Lanes.Postgres.coreSlice_pos,
  Lanes.Postgres.sliceProblem_fitMax
]

-- Lanes.Services.Postgres.Sql
lanes_gate [
  Lanes.Postgres.Sql.decode_param,
  Lanes.Postgres.Sql.decodeRow_param,
  Lanes.Postgres.Sql.claimSkipLockedStmt_prepare,
  Lanes.Postgres.Sql.decodeClaimSkipLockedRows_empty,
  Lanes.Postgres.Sql.claimSkipLockedAttempt_retried
]

-- Lanes.Services.Redis.ConnSound

lanes_gate [
  Lanes.Redis.Conn.fail_answers,
  Lanes.Redis.Conn.onValue_reply,
  Lanes.Redis.Conn.submit_sent,
  Lanes.Redis.Conn.submit_refused
]

-- Lanes.Services.Redis.RespSound

lanes_gate [
  Lanes.Redis.Value.read_encode,
  Lanes.Redis.Value.read_encode_resp2
]

-- Lanes.Services.S3.Basic
lanes_gate [
  Lanes.S3.expiryWithin_le,
  Lanes.S3.expiryWithin_none
]

-- Lanes.Services.S3.Imds

lanes_gate [
  Lanes.S3.Imds.containerSource?_container,
  Lanes.S3.Imds.chain_keys,
  Lanes.S3.Imds.chain_container,
  Lanes.S3.Imds.chain_instance,
  Lanes.S3.Imds.Flow.ends,
  Lanes.S3.Imds.Flow.turn_call
]

-- Lanes.Services.S3.Multipart
lanes_gate [
  Lanes.S3.Multipart.Plan.count_le,
  Lanes.S3.Multipart.Plan.range_full,
  Lanes.S3.Multipart.Plan.range_next,
  Lanes.S3.Multipart.Plan.range_last,
  Lanes.S3.Multipart.Plan.parts_length,
  Lanes.S3.Multipart.Plan.parts_ascending,
  Lanes.S3.Multipart.Plan.batches_flatten,
  Lanes.S3.Multipart.Plan.batches_bound,
  Lanes.S3.Multipart.Plan.batches_numbers,
  Lanes.S3.Multipart.Plan.batches_count_le,
  Lanes.S3.Multipart.Flow.done_completed,
  Lanes.S3.Multipart.Flow.check_confirmed,
  Lanes.S3.Multipart.Flow.checking_sent,
  Lanes.S3.Multipart.Flow.aborting_sent,
  Lanes.S3.Multipart.Flow.failed_unsent,
  Lanes.S3.Multipart.Flow.answer_unsent,
  Lanes.S3.Multipart.Flow.sent_ends,
  Lanes.S3.Multipart.Flow.reaches_bound,
  Lanes.S3.Multipart.Flow.wait_ms_le,
  Lanes.S3.Multipart.Flow.again_transient,
  Lanes.S3.Multipart.Flow.final_moves
]

-- Lanes.Services.S3.MultipartModel
lanes_gate [
  Lanes.Multipart.read_listed,
  Lanes.Multipart.completed_sent,
  Lanes.Multipart.read_rejected,
  Lanes.Multipart.sound_receive,
  Lanes.Multipart.sound_answer
]

-- Lanes.Services.S3.MultipartSound
lanes_gate [Lanes.S3.Multipart.Flow.failed_makes_nothing]

-- Lanes.Services.S3.PostSound
lanes_gate [
  Lanes.S3.Post.form_policy,
  Lanes.S3.Post.decode?_encode,
  Lanes.S3.Post.expiration_parse,
  Lanes.S3.Post.check_holds,
  Lanes.S3.Post.admitted_bounded
]

-- Lanes.Services.S3.Refresh

lanes_gate [
  Lanes.S3.Refresh.current_fresh,
  Lanes.S3.Refresh.current_answered,
  Lanes.S3.Refresh.backoff_le,
  Lanes.S3.Refresh.retry_within,
  Lanes.S3.Refresh.accept_due,
  Lanes.S3.Refresh.refresh_in_time,
  Lanes.S3.Refresh.currentHeld_creds,
  Lanes.S3.Refresh.State.wait_ms_bounds,
  Lanes.S3.Refresh.State.wait_ms_wake
]

-- Lanes.Services.Sqlite.Attempt

lanes_gate [
  Lanes.Sqlite.Offloaded.classify_committed,
  Lanes.Sqlite.Offloaded.classify_failed,
  Lanes.Sqlite.Stage.next_open,
  Lanes.Sqlite.Stage.begin_open,
  Lanes.Sqlite.Stage.next_committed
]

-- Lanes.Services.Sqlite.Sql

lanes_gate [
  Lanes.Sqlite.Sql.committed_retried,
  Lanes.Sqlite.Sql.decode_param,
  Lanes.Sqlite.Sql.decodeRow_param
]

-- Lanes.Services.Redis.Tls

lanes_gate [
  Lanes.Redis.TlsMode.trustFor_default_loopback,
  Lanes.Redis.TlsMode.trustFor_default_remote,
  Lanes.Redis.TlsMode.trustFor_default_none,
  Lanes.Redis.TlsMode.trustFor_require,
  Lanes.Redis.TlsMode.trustFor_disable
]

-- Lanes.Services.Postgres.LiveSound
lanes_gate [
  Lanes.Postgres.Live.pruneExcessModel_idempotent_within_keep,
  Lanes.Postgres.Live.pruneExcessModel_no_silent_drop,
  Lanes.Postgres.Live.pruneExcessModel_preserves_in_progress,
  Lanes.Postgres.Live.pruneExcessModel_reader_sound,
  Lanes.Postgres.Live.pruneExcessModel_keeps_held,
  Lanes.Postgres.Live.Pruner.wrote_begins_only_idle,
  Lanes.Postgres.Live.Pruner.wrote_begins_at_interval,
  Lanes.Postgres.Live.Pruner.wrote_writes_le,
  Lanes.Postgres.Live.Reader.prune_safe_for_fresh
]

-- Lanes.Services.Postgres.EngineStateSound
lanes_gate [
  Lanes.Postgres.clampWaitMs_toNat,
  Lanes.Postgres.clampWaitMs_le,
  Lanes.Postgres.literalAddress?_ipv4,
  Lanes.Postgres.literalAddress?_ipv6,
  Lanes.Postgres.literalAddress?_name,
  Lanes.Postgres.ResolverMap.lookupAndInc_positive,
  Lanes.Postgres.ResolverMap.lookupAndInc_hit,
  Lanes.Postgres.ResolverMap.lookupAndInc_miss,
  Lanes.Postgres.ResolverMap.insertOrInc_positive,
  Lanes.Postgres.ResolverMap.insertOrInc_fresh,
  Lanes.Postgres.ResolverMap.insertOrInc_hit,
  Lanes.Postgres.ResolverMap.decAndCheckLast_positive,
  Lanes.Postgres.ResolverMap.decAndCheckLast_true_erases,
  Lanes.Postgres.ResolverMap.decAndCheckLast_last,
  Lanes.Postgres.ResolverMap.decAndCheckLast_dec,
  Lanes.Postgres.ResolverMap.decAndCheckLast_mismatch,
  Lanes.Postgres.ResolverMap.decAndCheckLast_absent,
  Lanes.Postgres.Wire.markClosed_spec,
  Lanes.Postgres.Wire.startLine_init,
  Lanes.Postgres.Wire.submitStep_next,
  Lanes.Postgres.Wire.stepOpened_any,
  Lanes.Postgres.Wire.stepOpened_probing,
  Lanes.Postgres.Wire.stepReply_none_deliver,
  Lanes.Postgres.Wire.stepReply_probe_accepts,
  Lanes.Postgres.Wire.stepReply_probe_rejects,
  Lanes.Postgres.Wire.stepReply_probe_ne,
  Lanes.Postgres.Wire.stepClose_opened,
  Lanes.Postgres.Wire.stepClose_redial,
  Lanes.Postgres.Wire.stepClose_failed,
  Lanes.Postgres.Wire.stepClose_stopped,
  Lanes.Postgres.Wire.classifyShake_failed,
  Lanes.Postgres.Wire.classifyShake_non_failed,
  Lanes.Postgres.Wire.allowedTimeoutMs_opened,
  Lanes.Postgres.Wire.allowedTimeoutMs_unopened
]

-- Lanes.Services.Postgres.CoreMachine
lanes_gate [
  Lanes.Postgres.Core.afterCancel_no_retry,
  Lanes.Postgres.Core.afterCancel_done,
  Lanes.Postgres.Core.afterCancel_not,
  Lanes.Postgres.Core.LineOf.poolable_cancelled
]

-- Lanes.Services.Postgres.CoreMachineSound
lanes_gate [
  Lanes.Postgres.Core.wakeAt_moreReadable_immediate,
  Lanes.Postgres.Core.wakeAt_pending_immediate,
  Lanes.Postgres.Core.tryDrawLocalId_no_source_fails_closed,
  Lanes.Postgres.Core.applyDecision_done_retries,
  Lanes.Postgres.Core.ended_cancelled_no_retry,
  Lanes.Postgres.Core.endedWithJitter_cancelled_no_retry,
  Lanes.Postgres.Core.retryJitter_after_stop_noop,
  Lanes.Postgres.Core.retryJitter_cancelled_no_retry,
  Lanes.Postgres.Core.turn_cancelStarted_retires_line,
  Lanes.Postgres.Core.turn_stop_clears_state,
  Lanes.Postgres.Core.tryDrawLocalId_cached,
  Lanes.Postgres.Core.tryDrawLocalId_draws_one,
  Lanes.Postgres.Core.tryDrawLocalId_empty_requests_fetch,
  Lanes.Postgres.Core.recordFetchedId_records_and_refills,
  Lanes.Postgres.Core.turn_pool_size_le,
  Lanes.Postgres.Core.turn_pool_waiting_le,
  Lanes.Postgres.Core.turn_closed_stays_closed,
  Lanes.Postgres.Core.turn_stop_closes_pool,
  Lanes.Postgres.Core.turn_closed_no_dial,
  Lanes.Postgres.Core.turn_start_closed_no_retry_no_dial,
  Lanes.Postgres.Core.submitOnLine_unknown_noop,
  Lanes.Postgres.Core.handleSignal_reply_idle_noop,
  Lanes.Postgres.Core.handleSignal_reply_mismatch_noop,
  Lanes.Postgres.Core.handleSignal_closed_checkins_nonreusable,
  Lanes.Postgres.Core.handleSignal_failed_erases_opening,
  Lanes.Postgres.Core.turn_dialed_some_opens,
  Lanes.Postgres.Core.turn_wireDone_closed_unopened_erases_socket,
  Lanes.Postgres.Core.retire_marks_non_poolable,
  Lanes.Postgres.Core.turn_cancel_drops_queued,
  Lanes.Postgres.Core.collectStaleCancels_mem,
  Lanes.Postgres.Core.collectLateClients_mem,
  Lanes.Postgres.Core.collectSlowLines_mem,
  Lanes.Postgres.Core.nextRetryAt_le,
  Lanes.Postgres.Core.nextCancelDeadline_le,
  Lanes.Postgres.Core.wakeAt_le_retry,
  Lanes.Postgres.Core.wakeAt_le_cancel
]
