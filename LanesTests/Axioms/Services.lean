/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lanes.Proofs
import Lanes.Services
import Lanes.Services.Sqlite.Attempt

/-! Axiom gates for `Lanes/Services/` (see `LanesTests/Axioms.lean`). -/

-- Lanes.Services.Postgres.Bytes
/-- info: 'Lanes.Postgres.inverse_byte' does not depend on any axioms -/
#guard_msgs in #print axioms Lanes.Postgres.inverse_byte

/-- info: 'Lanes.Postgres.inverse_u16' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Postgres.inverse_u16

/-- info: 'Lanes.Postgres.inverse_u32' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Postgres.inverse_u32

/-- info: 'Lanes.Postgres.inverse_str' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Postgres.inverse_str

/-- info: 'Lanes.Postgres.inverse_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Postgres.inverse_value

/-- info: 'Lanes.Postgres.take_append' depends on axioms: [propext] -/
#guard_msgs in #print axioms Lanes.Postgres.take_append

/-- info: 'Lanes.Postgres.untilNul_append' depends on axioms: [propext] -/
#guard_msgs in #print axioms Lanes.Postgres.untilNul_append

/-- info: 'Lanes.Postgres.many_append' depends on axioms: [propext] -/
#guard_msgs in #print axioms Lanes.Postgres.many_append

/-- info: 'Lanes.Postgres.inverse_list16' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Postgres.inverse_list16

/-- info: 'Lanes.Postgres.getTerminated_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Postgres.getTerminated_append

/-- info: 'Lanes.Postgres.whole_append' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms Lanes.Postgres.whole_append

-- Lanes.Services.Postgres.ConnSound
/-- info: 'Lanes.Postgres.Conn.messages_ends' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Postgres.Conn.messages_ends

/-- info: 'Lanes.Postgres.Conn.messages_beginThen' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms Lanes.Postgres.Conn.messages_beginThen

/-- info: 'Lanes.Postgres.Conn.use_prepared' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Postgres.Conn.use_prepared

/-- info: 'Lanes.Postgres.Conn.use_prepare' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Postgres.Conn.use_prepare

/-- info: 'Lanes.Postgres.Conn.run_prepared' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Postgres.Conn.run_prepared

/-- info: 'Lanes.Postgres.Conn.step_grows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Postgres.Conn.step_grows

/-- info: 'Lanes.Postgres.Conn.run_named' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Postgres.Conn.run_named

/-- info: 'Lanes.Postgres.Conn.run_fifo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Postgres.Conn.run_fifo

/-- info: 'Lanes.Postgres.Conn.step_fifo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Postgres.Conn.step_fifo

/-- info: 'Lanes.Postgres.Conn.outcome_committed' depends on axioms: [propext] -/
#guard_msgs in #print axioms Lanes.Postgres.Conn.outcome_committed

/-- info: 'Lanes.Postgres.Conn.step_committed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Postgres.Conn.step_committed

/-- info: 'Lanes.Postgres.Conn.step_query' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Postgres.Conn.step_query

/-- info: 'Lanes.Postgres.Conn.valid_decode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Postgres.Conn.valid_decode

/-- info: 'Lanes.Postgres.Conn.encode_wire' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Postgres.Conn.encode_wire

/-- info: 'Lanes.Postgres.Conn.step_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Postgres.Conn.step_closed

/-- info: 'Lanes.Postgres.Conn.step_lost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Postgres.Conn.step_lost

/-- info: 'Lanes.Postgres.Conn.run_queue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Postgres.Conn.run_queue

/-- info: 'Lanes.Postgres.Conn.start_queue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Postgres.Conn.start_queue

/-- info: 'Lanes.Postgres.Conn.step_buffer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Postgres.Conn.step_buffer

/-- info: 'Lanes.Postgres.Conn.run_kept' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Postgres.Conn.run_kept

/-- info: 'Lanes.Postgres.Conn.onMessage_saslFinal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Postgres.Conn.onMessage_saslFinal

/-- info: 'Lanes.Postgres.Conn.onMessage_requireScram' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Postgres.Conn.onMessage_requireScram

/-- info: 'Lanes.Postgres.Conn.onMessage_sasl_authOk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Postgres.Conn.onMessage_sasl_authOk

/-- info: 'Lanes.Postgres.Conn.onMessage_opened' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Postgres.Conn.onMessage_opened

/-- info: 'Lanes.Postgres.Conn.tls_first' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Postgres.Conn.tls_first

/-- info: 'Lanes.Postgres.Conn.run_beforeTls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Postgres.Conn.run_beforeTls

/-- info: 'Lanes.Postgres.Conn.step_beforeTls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Postgres.Conn.step_beforeTls

/-- info: 'Lanes.Postgres.Conn.step_refusedTls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Postgres.Conn.step_refusedTls

/-- info: 'Lanes.Postgres.Conn.step_startTls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Postgres.Conn.step_startTls

/-- info: 'Lanes.Postgres.Conn.step_secured' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Postgres.Conn.step_secured

/-- info: 'Lanes.Postgres.Conn.choose_endPoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Postgres.Conn.choose_endPoint

/-- info: 'Lanes.Postgres.Conn.choose_require' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Postgres.Conn.choose_require

/-- info: 'Lanes.Postgres.Conn.run_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Postgres.Conn.run_bound

/-- info: 'Lanes.Postgres.Conn.onMessage_binds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Postgres.Conn.onMessage_binds

-- Lanes.Services.Postgres.Settings
/-- info: 'Lanes.Postgres.Client.Config.sslmode_default' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Postgres.Client.Config.sslmode_default

-- Lanes.Services.Postgres.Live
/-- info: 'Lanes.Postgres.Live.changes_size' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Postgres.Live.changes_size

-- Lanes.Services.Postgres.LiveSound
/-- info: 'Lanes.Postgres.Live.cell?_cell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Postgres.Live.cell?_cell

/-- info: 'Lanes.Postgres.Live.change?_change' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Postgres.Live.change?_change

/-- info: 'Lanes.Postgres.Live.changes?_unread' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Postgres.Live.changes?_unread

/-- info: 'Lanes.Postgres.Live.changes?_changes_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Postgres.Live.changes?_changes_exact

/-- info: 'Lanes.Postgres.Live.changes?_changes_coarsened' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Postgres.Live.changes?_changes_coarsened

/-- info: 'Lanes.Postgres.Live.changes?_changes_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Postgres.Live.changes?_changes_sound

/-- info: 'Lanes.Postgres.Live.Reader.told_touches' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Postgres.Live.Reader.told_touches

/-- info: 'Lanes.Postgres.Live.Reader.heard_unread_lost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Postgres.Live.Reader.heard_unread_lost

-- Lanes.Services.Postgres.MessageSound
/-- info: 'Lanes.Postgres.Backend.read_encode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Postgres.Backend.read_encode

/-- info: 'Lanes.Postgres.Backend.decodeBody_body' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Postgres.Backend.decodeBody_body

/-- info: 'Lanes.Postgres.Frontend.decode_encode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Postgres.Frontend.decode_encode

/-- info: 'Lanes.Postgres.Frontend.encode_eq_wire' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Postgres.Frontend.encode_eq_wire

/-- info: 'Lanes.Postgres.Backend.decode_eq_decodeBody' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Postgres.Backend.decode_eq_decodeBody

/-- info: 'Lanes.Postgres.Frame.read_more' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Postgres.Frame.read_more

/-- info: 'Lanes.Postgres.Frame.read_done' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Postgres.Frame.read_done

-- Lanes.Services.Postgres.Scram
/-- info: 'Lanes.Postgres.Scram.respond_nonce' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Postgres.Scram.respond_nonce

/-- info: 'Lanes.Postgres.Scram.respond_iterations' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Postgres.Scram.respond_iterations

/-- info: 'Lanes.Postgres.Scram.respond_binds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Postgres.Scram.respond_binds

/-- info: 'Lanes.Postgres.Scram.Binding.data_endPoint' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms Lanes.Postgres.Scram.Binding.data_endPoint

/-- info: 'Lanes.Postgres.Scram.saslPrep_ascii' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Postgres.Scram.saslPrep_ascii

-- Lanes.Services.Postgres.Script
/-- info: 'Lanes.Postgres.Script.bind_assoc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Postgres.Script.bind_assoc

/-- info: 'Lanes.Postgres.Script.run_bind' depends on axioms: [propext] -/
#guard_msgs in #print axioms Lanes.Postgres.Script.run_bind

/-- info: 'Lanes.Postgres.Script.run_exec' does not depend on any axioms -/
#guard_msgs in #print axioms Lanes.Postgres.Script.run_exec

-- Lanes.Services.Postgres.Attempt
/-- info: 'Lanes.Postgres.LiveStage.next_open' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Postgres.LiveStage.next_open

/-- info: 'Lanes.Postgres.LiveStage.next_committed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Postgres.LiveStage.next_committed

/-- info: 'Lanes.Postgres.LiveStage.next_commit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Postgres.LiveStage.next_commit

/-- info: 'Lanes.Postgres.LiveStage.advance_open' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Postgres.LiveStage.advance_open

/-- info: 'Lanes.Postgres.LiveStage.advance_committed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Postgres.LiveStage.advance_committed

/-- info: 'Lanes.Postgres.LiveStage.advance_begins' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Postgres.LiveStage.advance_begins

/-- info: 'Lanes.Postgres.DbFrontier.collect_both_fits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Postgres.DbFrontier.collect_both_fits

/-- info: 'Lanes.Postgres.DbFrontier.collect_both_over' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Postgres.DbFrontier.collect_both_over

-- Lanes.Services.Postgres.ConnSound
/-- info: 'Lanes.Postgres.Conn.touchPrepared_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Postgres.Conn.touchPrepared_length

/-- info: 'Lanes.Postgres.Conn.touchPrepared_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Postgres.Conn.touchPrepared_mem

-- Lanes.Services.Postgres.Settings
/-- info: 'Lanes.Postgres.SslMode.defaultFor_loopback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Postgres.SslMode.defaultFor_loopback

/-- info: 'Lanes.Postgres.SslMode.defaultFor_remote' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Postgres.SslMode.defaultFor_remote

/-- info: 'Lanes.Postgres.SslMode.defaultFor_disable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Postgres.SslMode.defaultFor_disable

/-- info: 'Lanes.Postgres.Address.name_remote' does not depend on any axioms -/
#guard_msgs in #print axioms Lanes.Postgres.Address.name_remote

/-- info: 'Lanes.Postgres.SslMode.defaultForAll_disable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Postgres.SslMode.defaultForAll_disable

/-- info: 'Lanes.Postgres.SslMode.defaultForAll_single' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Postgres.SslMode.defaultForAll_single

/-- info: 'Lanes.Postgres.TargetSessionAttrs.accepts_readWrite' depends on axioms: [propext] -/
#guard_msgs in #print axioms Lanes.Postgres.TargetSessionAttrs.accepts_readWrite

/-- info: 'Lanes.Postgres.TargetSessionAttrs.accepts_primary' depends on axioms: [propext] -/
#guard_msgs in #print axioms Lanes.Postgres.TargetSessionAttrs.accepts_primary

/-- info: 'Lanes.Postgres.TargetSessionAttrs.passes_last' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms Lanes.Postgres.TargetSessionAttrs.passes_last

/-- info: 'Lanes.Postgres.PassFile.ownerOnly_bits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Postgres.PassFile.ownerOnly_bits

-- Lanes.Services.Postgres.CoreState
/-- info: 'Lanes.Postgres.slices_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Postgres.slices_sum

/-- info: 'Lanes.Postgres.coreSlice_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Postgres.coreSlice_pos

/-- info: 'Lanes.Postgres.sliceProblem_fitMax' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Postgres.sliceProblem_fitMax

-- Lanes.Services.Postgres.Sql
/-- info: 'Lanes.Postgres.Sql.decode_param' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Postgres.Sql.decode_param

/-- info: 'Lanes.Postgres.Sql.decodeRow_param' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Postgres.Sql.decodeRow_param

-- Lanes.Services.Redis.ConnSound

/-- info: 'Lanes.Redis.Conn.fail_answers' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Redis.Conn.fail_answers

/-- info: 'Lanes.Redis.Conn.onValue_reply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Redis.Conn.onValue_reply

/-- info: 'Lanes.Redis.Conn.submit_sent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Redis.Conn.submit_sent

/-- info: 'Lanes.Redis.Conn.submit_refused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Redis.Conn.submit_refused

-- Lanes.Services.Redis.RespSound

/-- info: 'Lanes.Redis.Value.read_encode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Redis.Value.read_encode

/-- info: 'Lanes.Redis.Value.read_encode_resp2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Redis.Value.read_encode_resp2

-- Lanes.Services.S3.Basic
/-- info: 'Lanes.S3.expiryWithin_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.S3.expiryWithin_le

/-- info: 'Lanes.S3.expiryWithin_none' depends on axioms: [propext] -/
#guard_msgs in #print axioms Lanes.S3.expiryWithin_none

-- Lanes.Services.S3.Imds

/-- info: 'Lanes.S3.Imds.containerSource?_container' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.S3.Imds.containerSource?_container

/-- info: 'Lanes.S3.Imds.chain_keys' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.S3.Imds.chain_keys

/-- info: 'Lanes.S3.Imds.chain_container' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.S3.Imds.chain_container

/-- info: 'Lanes.S3.Imds.chain_instance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.S3.Imds.chain_instance

/-- info: 'Lanes.S3.Imds.Flow.ends' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.S3.Imds.Flow.ends

/-- info: 'Lanes.S3.Imds.Flow.turn_call' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.S3.Imds.Flow.turn_call

-- Lanes.Services.S3.Multipart
/-- info: 'Lanes.S3.Multipart.Plan.count_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.S3.Multipart.Plan.count_le

/-- info: 'Lanes.S3.Multipart.Plan.range_full' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.S3.Multipart.Plan.range_full

/-- info: 'Lanes.S3.Multipart.Plan.range_next' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.S3.Multipart.Plan.range_next

/-- info: 'Lanes.S3.Multipart.Plan.range_last' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.S3.Multipart.Plan.range_last

/-- info: 'Lanes.S3.Multipart.Flow.done_completed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.S3.Multipart.Flow.done_completed

/-- info: 'Lanes.S3.Multipart.Flow.check_confirmed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.S3.Multipart.Flow.check_confirmed

/-- info: 'Lanes.S3.Multipart.Flow.checking_sent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.S3.Multipart.Flow.checking_sent

/-- info: 'Lanes.S3.Multipart.Flow.aborting_sent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.S3.Multipart.Flow.aborting_sent

/-- info: 'Lanes.S3.Multipart.Flow.failed_unsent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.S3.Multipart.Flow.failed_unsent

/-- info: 'Lanes.S3.Multipart.Flow.answer_unsent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.S3.Multipart.Flow.answer_unsent

/-- info: 'Lanes.S3.Multipart.Flow.sent_ends' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.S3.Multipart.Flow.sent_ends

/-- info: 'Lanes.S3.Multipart.Flow.reaches_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.S3.Multipart.Flow.reaches_bound

/-- info: 'Lanes.S3.Multipart.Flow.wait_ms_le' depends on axioms: [propext] -/
#guard_msgs in #print axioms Lanes.S3.Multipart.Flow.wait_ms_le

/-- info: 'Lanes.S3.Multipart.Flow.again_transient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.S3.Multipart.Flow.again_transient

/-- info: 'Lanes.S3.Multipart.Flow.final_moves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.S3.Multipart.Flow.final_moves

-- Lanes.Services.S3.MultipartModel
/-- info: 'Lanes.Multipart.read_listed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Multipart.read_listed

/-- info: 'Lanes.Multipart.completed_sent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Multipart.completed_sent

/-- info: 'Lanes.Multipart.read_rejected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Multipart.read_rejected

/-- info: 'Lanes.Multipart.sound_receive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Multipart.sound_receive

/-- info: 'Lanes.Multipart.sound_answer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Multipart.sound_answer

-- Lanes.Services.S3.MultipartSound
/-- info: 'Lanes.S3.Multipart.Flow.failed_makes_nothing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.S3.Multipart.Flow.failed_makes_nothing

-- Lanes.Services.S3.PostSound
/-- info: 'Lanes.S3.Post.form_policy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.S3.Post.form_policy

/-- info: 'Lanes.S3.Post.decode?_encode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.S3.Post.decode?_encode

/-- info: 'Lanes.S3.Post.expiration_parse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.S3.Post.expiration_parse

/-- info: 'Lanes.S3.Post.check_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.S3.Post.check_holds

/-- info: 'Lanes.S3.Post.admitted_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.S3.Post.admitted_bounded

-- Lanes.Services.S3.Refresh

/-- info: 'Lanes.S3.Refresh.current_fresh' depends on axioms: [propext] -/
#guard_msgs in #print axioms Lanes.S3.Refresh.current_fresh

/-- info: 'Lanes.S3.Refresh.current_answered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.S3.Refresh.current_answered

/-- info: 'Lanes.S3.Refresh.backoff_le' depends on axioms: [propext] -/
#guard_msgs in #print axioms Lanes.S3.Refresh.backoff_le

/-- info: 'Lanes.S3.Refresh.retry_within' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.S3.Refresh.retry_within

/-- info: 'Lanes.S3.Refresh.accept_due' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.S3.Refresh.accept_due

/-- info: 'Lanes.S3.Refresh.refresh_in_time' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.S3.Refresh.refresh_in_time

/-- info: 'Lanes.S3.Refresh.currentHeld_creds' depends on axioms: [propext] -/
#guard_msgs in #print axioms Lanes.S3.Refresh.currentHeld_creds

/-- info: 'Lanes.S3.Refresh.State.wait_ms_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.S3.Refresh.State.wait_ms_bounds

/-- info: 'Lanes.S3.Refresh.State.wait_ms_wake' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.S3.Refresh.State.wait_ms_wake

-- Lanes.Services.Sqlite.Attempt

/-- info: 'Lanes.Sqlite.Offloaded.classify_committed' depends on axioms: [propext] -/
#guard_msgs in #print axioms Lanes.Sqlite.Offloaded.classify_committed

/-- info: 'Lanes.Sqlite.Offloaded.classify_failed' depends on axioms: [propext] -/
#guard_msgs in #print axioms Lanes.Sqlite.Offloaded.classify_failed

/-- info: 'Lanes.Sqlite.Stage.next_open' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Sqlite.Stage.next_open

/-- info: 'Lanes.Sqlite.Stage.begin_open' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Sqlite.Stage.begin_open

/-- info: 'Lanes.Sqlite.Stage.next_committed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Sqlite.Stage.next_committed

-- Lanes.Services.Sqlite.Sql

/-- info: 'Lanes.Sqlite.Sql.committed_retried' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Sqlite.Sql.committed_retried

/-- info: 'Lanes.Sqlite.Sql.decode_param' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Sqlite.Sql.decode_param

/-- info: 'Lanes.Sqlite.Sql.decodeRow_param' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Sqlite.Sql.decodeRow_param

-- Lanes.Services.Redis.Tls

/-- info: 'Lanes.Redis.TlsMode.trustFor_default_loopback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Redis.TlsMode.trustFor_default_loopback

/-- info: 'Lanes.Redis.TlsMode.trustFor_default_remote' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Redis.TlsMode.trustFor_default_remote

/-- info: 'Lanes.Redis.TlsMode.trustFor_default_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Redis.TlsMode.trustFor_default_none

/-- info: 'Lanes.Redis.TlsMode.trustFor_require' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Redis.TlsMode.trustFor_require

/-- info: 'Lanes.Redis.TlsMode.trustFor_disable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Redis.TlsMode.trustFor_disable

-- Lanes.Services.Postgres.LiveSound
/-- info: 'Lanes.Postgres.Live.pruneExcessModel_idempotent_within_keep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Postgres.Live.pruneExcessModel_idempotent_within_keep

/-- info: 'Lanes.Postgres.Live.pruneExcessModel_no_silent_drop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Postgres.Live.pruneExcessModel_no_silent_drop

/-- info: 'Lanes.Postgres.Live.pruneExcessModel_preserves_in_progress' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Postgres.Live.pruneExcessModel_preserves_in_progress

/-- info: 'Lanes.Postgres.Live.pruneExcessModel_reader_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Postgres.Live.pruneExcessModel_reader_sound

/-- info: 'Lanes.Postgres.Live.pruneExcessModel_keeps_held' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Postgres.Live.pruneExcessModel_keeps_held

/-- info: 'Lanes.Postgres.Live.Pruner.wrote_begins_only_idle' depends on axioms: [propext] -/
#guard_msgs in #print axioms Lanes.Postgres.Live.Pruner.wrote_begins_only_idle

/-- info: 'Lanes.Postgres.Live.Pruner.wrote_begins_at_interval' depends on axioms: [propext] -/
#guard_msgs in #print axioms Lanes.Postgres.Live.Pruner.wrote_begins_at_interval

/-- info: 'Lanes.Postgres.Live.Pruner.wrote_writes_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Postgres.Live.Pruner.wrote_writes_le

/-- info: 'Lanes.Postgres.Live.Reader.prune_safe_for_fresh' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Postgres.Live.Reader.prune_safe_for_fresh

-- Lanes.Services.Postgres.EngineStateSound
/-- info: 'Lanes.Postgres.clampWaitMs_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Postgres.clampWaitMs_le

/-- info: 'Lanes.Postgres.ResolverMap.lookupAndInc_positive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Postgres.ResolverMap.lookupAndInc_positive

/-- info: 'Lanes.Postgres.ResolverMap.insertOrInc_positive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Postgres.ResolverMap.insertOrInc_positive

/-- info: 'Lanes.Postgres.ResolverMap.decAndCheckLast_positive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Postgres.ResolverMap.decAndCheckLast_positive

/-- info: 'Lanes.Postgres.ResolverMap.decAndCheckLast_true_erases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Postgres.ResolverMap.decAndCheckLast_true_erases

/-- info: 'Lanes.Postgres.Wire.stepOpened_any' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Postgres.Wire.stepOpened_any

/-- info: 'Lanes.Postgres.Wire.stepOpened_probing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Postgres.Wire.stepOpened_probing

/-- info: 'Lanes.Postgres.Wire.stepReply_probe_accepts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Postgres.Wire.stepReply_probe_accepts

/-- info: 'Lanes.Postgres.Wire.stepReply_probe_rejects' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Postgres.Wire.stepReply_probe_rejects

/-- info: 'Lanes.Postgres.Wire.stepClose_opened' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms Lanes.Postgres.Wire.stepClose_opened

/-- info: 'Lanes.Postgres.Wire.stepClose_redial' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms Lanes.Postgres.Wire.stepClose_redial

/-- info: 'Lanes.Postgres.Wire.stepClose_failed' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms Lanes.Postgres.Wire.stepClose_failed

/-- info: 'Lanes.Postgres.Wire.stepClose_stopped' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms Lanes.Postgres.Wire.stepClose_stopped

/-- info: 'Lanes.Postgres.Wire.classifyShake_failed' does not depend on any axioms -/
#guard_msgs in #print axioms Lanes.Postgres.Wire.classifyShake_failed

-- Lanes.Services.Postgres.IO.CoreState
/-- info: 'Lanes.Postgres.Core.afterCancel_no_retry' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Postgres.Core.afterCancel_no_retry

/-- info: 'Lanes.Postgres.Core.afterCancel_done' does not depend on any axioms -/
#guard_msgs in #print axioms Lanes.Postgres.Core.afterCancel_done

/-- info: 'Lanes.Postgres.Core.afterCancel_not' does not depend on any axioms -/
#guard_msgs in #print axioms Lanes.Postgres.Core.afterCancel_not

/-- info: 'Lanes.Postgres.Core.LineOf.poolable_cancelled' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Postgres.Core.LineOf.poolable_cancelled
