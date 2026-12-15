/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lanes.Proofs
import Lanes.Db.CallFlow
import Lanes.Lib.Encoding.Json.PlainSound

/-! The axiom gate (see `LanesTests/Axioms.lean`) for the theorems of `Lanes/Db/`. -/

-- Lanes.Db.Basic
/-- info: 'Lanes.Db.Sql.Value.compare_text' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Sql.Value.compare_text

/-- info: 'Lanes.Db.Sql.Value.compare_bytes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Sql.Value.compare_bytes

/-- info: 'Lanes.Db.Sql.Value.compare_bytes_prefix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Sql.Value.compare_bytes_prefix

-- Lanes.Db.Columns
/-- info: 'Lanes.Db.TableCodec.encodeKey_inj' does not depend on any axioms -/
#guard_msgs in #print axioms Lanes.Db.TableCodec.encodeKey_inj

/-- info: 'Lanes.Db.TableMap.every_iff_get' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.TableMap.every_iff_get

/-- info: 'Lanes.Db.RowCodec.tableCodec' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms Lanes.Db.RowCodec.tableCodec

-- Lanes.Db.Counts
/-- info: 'Lanes.Db.Tallies.get_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Tallies.get_count

/-- info: 'Lanes.Db.Tallies.bounded' does not depend on any axioms -/
#guard_msgs in #print axioms Lanes.Db.Tallies.bounded

-- Lanes.Db.Ddl
/-- info: 'Lanes.Db.Ddl.postgresTableStmts_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Ddl.postgresTableStmts_length

/-- info: 'Lanes.Db.Ddl.sqliteTableStmts_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Ddl.sqliteTableStmts_length

/-- info: 'Lanes.Db.Ddl.postgresCreateTable_mem_schemaStmts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Ddl.postgresCreateTable_mem_schemaStmts

/-- info: 'Lanes.Db.Ddl.postgresCreateIndex_mem_schemaStmts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Ddl.postgresCreateIndex_mem_schemaStmts

/-- info: 'Lanes.Db.Ddl.sqliteCreateTable_mem_schemaStmts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Ddl.sqliteCreateTable_mem_schemaStmts

/-- info: 'Lanes.Db.Ddl.sqliteCreateIndex_mem_schemaStmts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Ddl.sqliteCreateIndex_mem_schemaStmts

/-- info: 'Lanes.Db.Ddl.postgresSchemaDdl_nonempty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Ddl.postgresSchemaDdl_nonempty

/-- info: 'Lanes.Db.Ddl.sqliteSchemaDdl_nonempty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Ddl.sqliteSchemaDdl_nonempty

-- Lanes.Db.Migration
/-- info: 'Lanes.Db.Migration.holds_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Migration.holds_apply

/-- info: 'Lanes.Db.MigrationOp.holds_applyAll' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.MigrationOp.holds_applyAll

-- Lanes.Db.MigrationSound
/-- info: 'Lanes.Db.Sql.State.holds_create' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Sql.State.holds_create

/-- info: 'Lanes.Db.MigrationOp.tabled_applyLayoutAll' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.MigrationOp.tabled_applyLayoutAll

/-- info: 'Lanes.Db.Migration.rows_addColumn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Migration.rows_addColumn

/-- info: 'Lanes.Db.Migration.runSchema_ofSchema' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Migration.runSchema_ofSchema

/-- info: 'Lanes.Db.Memory.Held.migrate_tabled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Memory.Held.migrate_tabled

-- Lanes.Db.Retry
/-- info: 'Lanes.Db.Retry.backoff_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Retry.backoff_le

/-- info: 'Lanes.Db.Retry.half_le_backoff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Retry.half_le_backoff

-- Lanes.Db.Workflow
/-- info: 'Lanes.Db.Workflow.Of.fold_step' does not depend on any axioms -/
#guard_msgs in #print axioms Lanes.Db.Workflow.Of.fold_step

/-- info: 'Lanes.Db.Workflow.Of.fold_bind' depends on axioms: [Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Workflow.Of.fold_bind

/-- info: 'Lanes.Db.Workflow.Of.bind_done' depends on axioms: [Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Workflow.Of.bind_done

/-- info: 'Lanes.Db.Workflow.Of.bind_assoc' depends on axioms: [Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Workflow.Of.bind_assoc

-- Lanes.Db.LiveSound
/-- info: 'Lanes.Db.Live.step_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Live.step_bound

/-- info: 'Lanes.Db.Live.init_bound' depends on axioms: [propext] -/
#guard_msgs in #print axioms Lanes.Db.Live.init_bound

/-- info: 'Lanes.Db.Live.opened_of_room' depends on axioms: [propext] -/
#guard_msgs in #print axioms Lanes.Db.Live.opened_of_room

/-- info: 'Lanes.Db.Live.watch_of_room' depends on axioms: [propext] -/
#guard_msgs in #print axioms Lanes.Db.Live.watch_of_room

/-- info: 'Lanes.Db.Live.tell_notifies' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Live.tell_notifies

/-- info: 'Lanes.Db.Live.recheckTick_advances' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Live.recheckTick_advances

/-- info: 'Lanes.Db.Live.recheck_notifies_within_interval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Live.recheck_notifies_within_interval

/-- info: 'Lanes.Db.Live.Indexed.init_refines' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Live.Indexed.init_refines

/-- info: 'Lanes.Db.Live.Indexed.step_refines' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Live.Indexed.step_refines

/-- info: 'Lanes.Db.Live.Indexed.step_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Live.Indexed.step_bound

-- Lanes.Db.VersionSound
/-- info: 'Lanes.Db.Version.atLeast_sees' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Version.atLeast_sees

/-- info: 'Lanes.Db.Version.atLeast_ofCount' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Version.atLeast_ofCount

/-- info: 'Lanes.Db.Version.sees_ofCount' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Version.sees_ofCount

-- Lanes.Db.FootprintSound
/-- info: 'Lanes.Db.Sql.Value.compare_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Sql.Value.compare_eq_iff

/-- info: 'Lanes.Db.Sql.State.Changed.rows_eq_of_disjoint_wholeTable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Sql.State.Changed.rows_eq_of_disjoint_wholeTable

/-- info: 'Lanes.Db.Sql.State.Changed.tables_eq_of_disjoint_wholeTables' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Sql.State.Changed.tables_eq_of_disjoint_wholeTables

/-- info: 'Lanes.Db.Change.meets_shares_bucket' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Change.meets_shares_bucket

/-- info: 'Lanes.Db.Change.touches_shares_bucket' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Change.touches_shares_bucket

/-- info: 'Lanes.Db.Sql.Op.exec_scanFilter_eq_of_disjoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Sql.Op.exec_scanFilter_eq_of_disjoint

/-- info: 'Lanes.Db.Sql.Op.exec_countFilter_eq_of_disjoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Sql.Op.exec_countFilter_eq_of_disjoint

/-- info: 'Lanes.Db.Sql.Op.exec_existsFilter_eq_of_disjoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Sql.Op.exec_existsFilter_eq_of_disjoint

/-- info: 'Lanes.Db.Sql.Op.exec_countBy_eq_of_disjoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Sql.Op.exec_countBy_eq_of_disjoint

-- Lanes.Db.Jobs
/-- info: 'Lanes.Db.Jobs.Run.key_inj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Jobs.Run.key_inj

/-- info: 'Lanes.Db.Jobs.Run.sentKey_inj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Jobs.Run.sentKey_inj

/-- info: 'Lanes.Db.Jobs.Run.key_next_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Jobs.Run.key_next_ne

/-- info: 'Lanes.Db.Jobs.Payload.json_lawful' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Jobs.Payload.json_lawful

-- Lanes.Db.JobsSound
/-- info: 'Lanes.Db.Jobs.Queue.addMsSat_ge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Jobs.Queue.addMsSat_ge

/-- info: 'Lanes.Db.Jobs.Queue.finishWith_keeps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Jobs.Queue.finishWith_keeps

/-- info: 'Lanes.Db.Jobs.Queue.spent_zero_attempts_false' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Jobs.Queue.spent_zero_attempts_false

/-- info: 'Lanes.Db.Jobs.Queue.claimed_no_wrap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Jobs.Queue.claimed_no_wrap

/-- info: 'Lanes.Db.Jobs.Queue.finished_no_wrap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Jobs.Queue.finished_no_wrap

/-- info: 'Lanes.Db.Jobs.Queue.claim_deadLetters_poison' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Jobs.Queue.claim_deadLetters_poison

/-- info: 'Lanes.Db.Jobs.Queue.claim_stale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Jobs.Queue.claim_stale

/-- info: 'Lanes.Db.Jobs.Queue.claim_leases_no_wrap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Jobs.Queue.claim_leases_no_wrap

/-- info: 'Lanes.Db.Jobs.Queue.wpResult_enqueueWithId' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Jobs.Queue.wpResult_enqueueWithId

/-- info: 'Lanes.Db.Jobs.Queue.wpResult_enqueue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Jobs.Queue.wpResult_enqueue

/-- info: 'Lanes.Db.Jobs.Queue.finishWith_abort' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Jobs.Queue.finishWith_abort

/-- info: 'Lanes.Db.Jobs.Queue.finishWith_once' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Jobs.Queue.finishWith_once

/-- info: 'Lanes.Db.Jobs.Queue.claim_ends' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Jobs.Queue.claim_ends

/-- info: 'Lanes.Db.Jobs.Queue.finishWith_ends' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Jobs.Queue.finishWith_ends

/-- info: 'Lanes.Db.Jobs.Queue.cancel_ends' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Jobs.Queue.cancel_ends

/-- info: 'Lanes.Db.Jobs.Queue.claim_exhausts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Jobs.Queue.claim_exhausts

/-- info: 'Lanes.Db.Jobs.Queue.finishWith_tells' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Jobs.Queue.finishWith_tells

/-- info: 'Lanes.Db.Jobs.Queue.cancel_tells' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Jobs.Queue.cancel_tells

/-- info: 'Lanes.Db.Jobs.Queue.pruneTerminalBefore_preserves_pending' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Jobs.Queue.pruneTerminalBefore_preserves_pending

/-- info: 'Lanes.Db.Jobs.Queue.claim_keeps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Jobs.Queue.claim_keeps

/-- info: 'Lanes.Db.Jobs.Queue.claim_has' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Jobs.Queue.claim_has

/-- info: 'Lanes.Db.Jobs.Queue.claim_lease_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Jobs.Queue.claim_lease_step

/-- info: 'Lanes.Db.Jobs.Queue.finishWith_lease_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Jobs.Queue.finishWith_lease_step

/-- info: 'Lanes.Db.Jobs.Queue.claim_keepsDone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Jobs.Queue.claim_keepsDone

/-- info: 'Lanes.Db.Jobs.Queue.finishWith_done' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Jobs.Queue.finishWith_done

/-- info: 'Lanes.Db.Jobs.Queue.KeyIndexed.clash_same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Jobs.Queue.KeyIndexed.clash_same

/-- info: 'Lanes.Db.Jobs.Queue.KeyIndexed.keyNoClash' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Jobs.Queue.KeyIndexed.keyNoClash

/-- info: 'Lanes.Db.Jobs.JobRow.rowBytes_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Jobs.JobRow.rowBytes_eq

/-- info: 'Lanes.Db.Jobs.Queue.fitsHeadroom_of_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Jobs.Queue.fitsHeadroom_of_bounds

-- Lanes.Db.IdempotencySound
/-- info: 'Lanes.Db.IdempotencyKeys.once_replay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.IdempotencyKeys.once_replay

/-- info: 'Lanes.Db.IdempotencyKeys.once_mismatch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.IdempotencyKeys.once_mismatch

/-- info: 'Lanes.Db.IdempotencyKeys.wpTotal_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.IdempotencyKeys.wpTotal_check

/-- info: 'Lanes.Db.IdempotencyKeys.wpTotal_record' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.IdempotencyKeys.wpTotal_record

/-- info: 'Lanes.Db.IdempotencyKeys.wpTotalFresh_once' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.IdempotencyKeys.wpTotalFresh_once

/-- info: 'Lanes.Db.IdempotencyKeys.wpTotal_once' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.IdempotencyKeys.wpTotal_once

/-- info: 'Lanes.Db.IdempotencyKeys.wpTotal_once_replay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.IdempotencyKeys.wpTotal_once_replay

/-- info: 'Lanes.Db.IdempotencyKeys.wp_once_recorded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.IdempotencyKeys.wp_once_recorded

/-- info: 'Lanes.Db.IdempotencyKeys.wpTotal_once_recorded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.IdempotencyKeys.wpTotal_once_recorded

/-- info: 'Lanes.Db.IdempotencyKeys.wpResult_once_mismatch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.IdempotencyKeys.wpResult_once_mismatch

/-- info: 'Lanes.Db.IdempotencyKeys.pruneBefore_preserves_recent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.IdempotencyKeys.pruneBefore_preserves_recent

-- Lanes.Lib.Encoding.Json.PlainSound
/-- info: 'Lanes.Json.depth_le_compress_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Json.depth_le_compress_length

/-- info: 'Lanes.Json.digits_le_compress_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Json.digits_le_compress_length

/-- info: 'Lanes.Json.parse_compress_plain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Json.parse_compress_plain

/-- info: 'Lanes.Json.ofText?_text' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Json.ofText?_text

-- Lanes.Db.TableMap
/-- info: 'Lanes.Db.TableMap.get_upsert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.TableMap.get_upsert

/-- info: 'Lanes.Db.TableMap.insert_of_get_none' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.TableMap.insert_of_get_none

/-- info: 'Lanes.Db.TableMap.length_scanInOrder' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.TableMap.length_scanInOrder

/-- info: 'Lanes.Db.TableMap.countWhere_le_size' depends on axioms: [propext] -/
#guard_msgs in #print axioms Lanes.Db.TableMap.countWhere_le_size

/-- info: 'Lanes.Db.TableMap.insert_of_get_some' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.TableMap.insert_of_get_some

/-- info: 'Lanes.Db.TableMap.mem_filter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.TableMap.mem_filter

/-- info: 'Lanes.Db.TableMap.filter_and' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.TableMap.filter_and

/-- info: 'Lanes.Db.TableMap.mem_scanInOrder' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.TableMap.mem_scanInOrder

/-- info: 'Lanes.Db.TableMap.scanInOrder_ne_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.TableMap.scanInOrder_ne_nil

/-- info: 'Lanes.Db.TableMap.get_delete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.TableMap.get_delete

/-- info: 'Lanes.Db.TableMap.get_updateWhere_snd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.TableMap.get_updateWhere_snd

/-- info: 'Lanes.Db.TableMap.existsWhere_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.TableMap.existsWhere_iff

/-- info: 'Lanes.Db.TableMap.size_le_of_key_window' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.TableMap.size_le_of_key_window

/-- info: 'Lanes.Db.TableMap.size_le_of_int64_window' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.TableMap.size_le_of_int64_window

/-- info: 'Lanes.Db.Int64Scalar.toInt64_inj' does not depend on any axioms -/
#guard_msgs in #print axioms Lanes.Db.Int64Scalar.toInt64_inj

-- Lanes.Db.CallFlow
/-- info: 'Lanes.Db.CallFlow.clampUInt32_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.CallFlow.clampUInt32_le

/-- info: 'Lanes.Db.CallFlow.decide_committed' does not depend on any axioms -/
#guard_msgs in #print axioms Lanes.Db.CallFlow.decide_committed

/-- info: 'Lanes.Db.CallFlow.decide_unknown' does not depend on any axioms -/
#guard_msgs in #print axioms Lanes.Db.CallFlow.decide_unknown

/-- info: 'Lanes.Db.CallFlow.decide_wait_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.CallFlow.decide_wait_le

/-- info: 'Lanes.Db.CallFlow.decide_respects_deadline' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.CallFlow.decide_respects_deadline

/-- info: 'Lanes.Db.CallFlow.takeId_recordId' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.CallFlow.takeId_recordId

/-- info: 'Lanes.Db.CallFlow.takeId_recordId_preserved' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms Lanes.Db.CallFlow.takeId_recordId_preserved

-- Lanes.Db.DbMSound
/-- info: 'Lanes.Db.DbM.wp_liftTotal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.DbM.wp_liftTotal

/-- info: 'Lanes.Db.DbM.wpTotal_liftTotal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.DbM.wpTotal_liftTotal

/-- info: 'Lanes.Db.DbM.wpResult_liftTotal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.DbM.wpResult_liftTotal

/-- info: 'Lanes.Db.TableRef.wp_modify' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.TableRef.wp_modify

/-- info: 'Lanes.Db.TableRef.wpTotal_modify' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.TableRef.wpTotal_modify

/-- info: 'Lanes.Db.TableRef.wpResult_modify' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.TableRef.wpResult_modify

/-- info: 'Lanes.Db.TableRef.wp_modifyReturning' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.TableRef.wp_modifyReturning

/-- info: 'Lanes.Db.TableRef.wpTotal_modifyReturning' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.TableRef.wpTotal_modifyReturning

/-- info: 'Lanes.Db.TableRef.wpResult_modifyReturning' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.TableRef.wpResult_modifyReturning

/-- info: 'Lanes.Db.DbM.runQuery_mapError' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.DbM.runQuery_mapError

/-- info: 'Lanes.Db.DbM.wp_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.DbM.wp_sound

/-- info: 'Lanes.Db.DbM.wpTotal_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.DbM.wpTotal_sound

/-- info: 'Lanes.Db.DbM.commits_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.DbM.commits_sound

/-- info: 'Lanes.Db.DbM.wpTotalFresh_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.DbM.wpTotalFresh_sound

/-- info: 'Lanes.Db.DbM.wpTotalFresh_true' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.DbM.wpTotalFresh_true

/-- info: 'Lanes.Db.DbM.wpTotalFresh_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.DbM.wpTotalFresh_mono

/-- info: 'Lanes.Db.DbM.wpTotalFresh_of_wpTotal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.DbM.wpTotalFresh_of_wpTotal

/-- info: 'Lanes.Db.DbM.drawsFresh_true' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.DbM.drawsFresh_true

/-- info: 'Lanes.Db.DbM.wp_of_wpResult' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.DbM.wp_of_wpResult

/-- info: 'Lanes.Db.DbM.wpResult_of_wpTotal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.DbM.wpResult_of_wpTotal

/-- info: 'Lanes.Db.DbM.wpTotalFresh_noDraw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.DbM.wpTotalFresh_noDraw

/-- info: 'Lanes.Db.DbM.wpTotal_both3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.DbM.wpTotal_both3

/-- info: 'Lanes.Db.DbM.wpTotal_both4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.DbM.wpTotal_both4

/-- info: 'Lanes.Db.DbM.wpTotalFresh_bind' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.DbM.wpTotalFresh_bind

/-- info: 'Lanes.Db.DbM.wpTotalFresh_mapError' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.DbM.wpTotalFresh_mapError

/-- info: 'Lanes.Db.DbM.wpTotalFresh_liftQuery' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.DbM.wpTotalFresh_liftQuery

/-- info: 'Lanes.Db.DbM.QueryM.preserves_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.DbM.QueryM.preserves_all

/-- info: 'Lanes.Db.DbM.wpResult_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.DbM.wpResult_sound

/-- info: 'Lanes.Db.DbM.runViaSql_eq_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.DbM.runViaSql_eq_run

/-- info: 'Lanes.Db.DbM.runQueryViaSql_eq_runQuery' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.DbM.runQueryViaSql_eq_runQuery

/-- info: 'Lanes.Db.DbM.run_of_runViaSql_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.DbM.run_of_runViaSql_ok

/-- info: 'Lanes.Db.DbM.run_of_runViaSql_aborted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.DbM.run_of_runViaSql_aborted

-- Lanes.Db.TableRefSql
/-- info: 'Lanes.Db.OrderBy.scanInOrder_head' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.OrderBy.scanInOrder_head

/-- info: 'Lanes.Db.OrderBy.before_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.OrderBy.before_total

/-- info: 'Lanes.Db.OrderBy.before_trans' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.OrderBy.before_trans

/-- info: 'Lanes.Db.Column.asc_before' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Column.asc_before

/-- info: 'Lanes.Db.Column.desc_before' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Column.desc_before

/-- info: 'Lanes.Db.Sql.Value.compare_int_ne_gt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Sql.Value.compare_int_ne_gt

/-- info: 'Lanes.Db.Sql.Value.compare_int_ne_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Sql.Value.compare_int_ne_lt


/-- info: 'Lanes.Db.TableRef.get_sql_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.TableRef.get_sql_sound

/-- info: 'Lanes.Db.TableRef.contains_sql_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.TableRef.contains_sql_sound

/-- info: 'Lanes.Db.TableRef.countWhere_sql_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.TableRef.countWhere_sql_sound

/-- info: 'Lanes.Db.TableRef.existsWhere_sql_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.TableRef.existsWhere_sql_sound

/-- info: 'Lanes.Db.TableRef.scanWhere_sql_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.TableRef.scanWhere_sql_sound

/-- info: 'Lanes.Db.TableRef.insert_sql_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.TableRef.insert_sql_sound

/-- info: 'Lanes.Db.TableRef.upsert_sql_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.TableRef.upsert_sql_sound

/-- info: 'Lanes.Db.TableRef.replace_sql_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.TableRef.replace_sql_sound

/-- info: 'Lanes.Db.TableRef.patch_sql_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.TableRef.patch_sql_sound

/-- info: 'Lanes.Db.TableRef.delete_sql_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.TableRef.delete_sql_sound

/-- info: 'Lanes.Db.TableRef.updateWhere_sql_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.TableRef.updateWhere_sql_sound

/-- info: 'Lanes.Db.TableRef.deleteWhere_sql_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.TableRef.deleteWhere_sql_sound

/-- info: 'Lanes.Db.TableRef.getMany_sql_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.TableRef.getMany_sql_sound

/-- info: 'Lanes.Db.TableRef.scanKeyset_sql_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.TableRef.scanKeyset_sql_sound

/-- info: 'Lanes.Db.TableRef.countFilter_sql_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.TableRef.countFilter_sql_sound

/-- info: 'Lanes.Db.TableRef.existsFilter_sql_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.TableRef.existsFilter_sql_sound

/-- info: 'Lanes.Db.TableRef.scanFilter_sql_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.TableRef.scanFilter_sql_sound

/-- info: 'Lanes.Db.TableRef.scanKeysetFilter_sql_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.TableRef.scanKeysetFilter_sql_sound

/-- info: 'Lanes.Db.KeysetOrder.toOrderBy_specs_eq_after_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.KeysetOrder.toOrderBy_specs_eq_after_bound

/-- info: 'Lanes.Db.KeysetOrder.after_bound_columns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.KeysetOrder.after_bound_columns

/-- info: 'Lanes.Db.KeysetOrder.after_bound_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.KeysetOrder.after_bound_order

/-- info: 'Lanes.Db.KeysetOrder.afterRow_eval_strict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.KeysetOrder.afterRow_eval_strict

/-- info: 'Lanes.Db.KeysetOrder.afterRow_eval_lt_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.KeysetOrder.afterRow_eval_lt_iff

/-- info: 'Lanes.Db.KeysetOrder.afterRow_strict_before' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.KeysetOrder.afterRow_strict_before

/-- info: 'Lanes.Db.TableRef.sumWhere_sql_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.TableRef.sumWhere_sql_sound

/-- info: 'Lanes.Db.TableRef.minWhere_sql_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.TableRef.minWhere_sql_sound

/-- info: 'Lanes.Db.TableRef.maxWhere_sql_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.TableRef.maxWhere_sql_sound

/-- info: 'Lanes.Db.TableRef.avgWhere_sql_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.TableRef.avgWhere_sql_sound

/-- info: 'Lanes.Db.TableMap.groupCountsOf_perm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.TableMap.groupCountsOf_perm

/-- info: 'Lanes.Db.TableRef.countBy_sql_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.TableRef.countBy_sql_sound

/-- info: 'Lanes.Db.TableRef.replaceReturning_sql_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.TableRef.replaceReturning_sql_sound

/-- info: 'Lanes.Db.TableRef.patchReturning_sql_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.TableRef.patchReturning_sql_sound

/-- info: 'Lanes.Db.TableRef.updateWhereCount_sql_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.TableRef.updateWhereCount_sql_sound

/-- info: 'Lanes.Db.TableRef.deleteReturning_sql_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.TableRef.deleteReturning_sql_sound

/-- info: 'Lanes.Db.TableRef.deleteWhereCount_sql_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.TableRef.deleteWhereCount_sql_sound

-- Lanes.Db.DbMStoreSound
/-- info: 'Lanes.Db.DbM.Semantics.invariant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.DbM.Semantics.invariant

/-- info: 'Lanes.Db.DbM.Semantics.sqlSpec_refines' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.DbM.Semantics.sqlSpec_refines

/-- info: 'Lanes.Db.DbM.Semantics.invariant_sql' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.DbM.Semantics.invariant_sql

-- Lanes.Db.AppWritesSound
/-- info: 'Lanes.App.Writes.preserves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.App.Writes.preserves

/-- info: 'Lanes.App.Writes.invariant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.App.Writes.invariant

/-- info: 'Lanes.App.Writes.invariant_sql' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.App.Writes.invariant_sql

/-- info: 'Lanes.App.Writes.always' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.App.Writes.always

/-- info: 'Lanes.App.Writes.always_of_stores' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.App.Writes.always_of_stores

/-- info: 'Lanes.Db.TableRef.keyed_of_stores' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.TableRef.keyed_of_stores

-- Lanes.Db.MemorySound
/-- info: 'Lanes.Db.Memory.runDbMTracked_runViaSql' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Memory.runDbMTracked_runViaSql

/-- info: 'Lanes.Db.Memory.Held.txn_kept' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Memory.Held.txn_kept

/-- info: 'Lanes.Db.Memory.Held.txn_committed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Memory.Held.txn_committed

/-- info: 'Lanes.Db.Memory.Held.txn_aborted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Memory.Held.txn_aborted

-- Lanes.Db.LeaseTxnSound
/-- info: 'Lanes.Db.Lease.program_preserves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Lease.program_preserves

/-- info: 'Lanes.Db.Lease.claimDue_keeps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Lease.claimDue_keeps

/-- info: 'Lanes.Db.Lease.claimDue_has' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Lease.claimDue_has

/-- info: 'Lanes.Db.Lease.finish_keeps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Lease.finish_keeps

/-- info: 'Lanes.Db.Lease.finish_uncounted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Lease.finish_uncounted

/-- info: 'Lanes.Db.Lease.wp_claimEach' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Lease.wp_claimEach

/-- info: 'Lanes.Db.Lease.wp_claimDue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Lease.wp_claimDue

/-- info: 'Lanes.Db.Lease.wp_finish' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Lease.wp_finish

/-- info: 'Lanes.Db.Lease.wp_cmdHandler' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Lease.wp_cmdHandler

/-- info: 'Lanes.Db.Jobs.Queue.wp_claim_reworked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Jobs.Queue.wp_claim_reworked

/-- info: 'Lanes.Db.Jobs.Queue.wp_finishWith_reworked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Jobs.Queue.wp_finishWith_reworked

/-- info: 'Lanes.Db.Lease.wp_cmdHandler_reworked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Lease.wp_cmdHandler_reworked

/-- info: 'Lanes.Db.Jobs.Queue.wpTotal_enqueueWithId' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Jobs.Queue.wpTotal_enqueueWithId

/-- info: 'Lanes.Db.Jobs.Queue.wp_enqueueWithId_grew' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Jobs.Queue.wp_enqueueWithId_grew

/-- info: 'Lanes.Db.Jobs.Queue.LeaseKeeps.of_grew' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Jobs.Queue.LeaseKeeps.of_grew

/-- info: 'Lanes.Db.Jobs.Queue.BoundKeeps.of_grew' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Jobs.Queue.BoundKeeps.of_grew

/-- info: 'Lanes.Db.Jobs.Queue.Keeps.of_grew' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Jobs.Queue.Keeps.of_grew

/-- info: 'Lanes.Db.Jobs.Queue.KeepsDone.of_grew' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Jobs.Queue.KeepsDone.of_grew

/-- info: 'Lanes.Db.Jobs.Queue.fitsHeadroom_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Jobs.Queue.fitsHeadroom_iff

/-- info: 'Lanes.Db.Jobs.Queue.decodeJobRow_id' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Jobs.Queue.decodeJobRow_id

/-- info: 'Lanes.Db.Jobs.Queue.Grew.refl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Jobs.Queue.Grew.refl

/-- info: 'Lanes.Db.Jobs.Queue.Grew.trans' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Jobs.Queue.Grew.trans

/-- info: 'Lanes.Db.Jobs.Queue.Grew.row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Jobs.Queue.Grew.row

/-- info: 'Lanes.Db.Jobs.Queue.Grew.of_getMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Jobs.Queue.Grew.of_getMap

/-- info: 'Lanes.Db.Jobs.Queue.Grew.idWell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Jobs.Queue.Grew.idWell

/-- info: 'Lanes.Db.Jobs.Queue.Grew.keyNoClash' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Jobs.Queue.Grew.keyNoClash

/-- info: 'Lanes.Db.Jobs.Queue.Grew.leaseNonNeg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Jobs.Queue.Grew.leaseNonNeg

/-- info: 'Lanes.Db.Jobs.Queue.Grew.leaseMono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Jobs.Queue.Grew.leaseMono

/-- info: 'Lanes.Db.Lease.claimEach_leases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Lease.claimEach_leases

/-- info: 'Lanes.Db.Lease.claimDue_leases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Lease.claimDue_leases

/-- info: 'Lanes.Db.Lease.finish_leaseSafe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Lease.finish_leaseSafe

/-- info: 'Lanes.Db.Lease.claimDue_keepsDone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Lease.claimDue_keepsDone

/-- info: 'Lanes.Db.Lease.finish_done' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Lease.finish_done

-- Lanes.Db.LeaseRecordsSound
/-- info: 'Lanes.Db.Lease.records' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Lease.records

/-- info: 'Lanes.Db.Lease.Records.read' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms Lanes.Db.Lease.Records.read

-- Lanes.Db.LeaseTasksSound
/-- info: 'Lanes.Db.Lease.Proof.tasks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Lease.Proof.tasks

-- Lanes.Db.LeaseSound
/-- info: 'Lanes.Db.Lease.calls_claimed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Lease.calls_claimed

/-- info: 'Lanes.Db.Lease.claimedOnly_oncePerRun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Lease.claimedOnly_oncePerRun

/-- info: 'Lanes.Db.Lease.oneLease' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Lease.oneLease

/-- info: 'Lanes.Db.Lease.doneAnswered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Lease.doneAnswered

/-- info: 'Lanes.Db.Lease.next_room' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Lease.next_room

-- Lanes.Db.DbMSound
/-- info: 'Lanes.Db.DbM.bind_runQuery_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.DbM.bind_runQuery_congr

/-- info: 'Lanes.Db.TableRef.get_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.TableRef.get_congr

/-- info: 'Lanes.Db.TableRef.getMany_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.TableRef.getMany_congr

/-- info: 'Lanes.Db.TableRef.countWhere_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.TableRef.countWhere_congr

/-- info: 'Lanes.Db.TableRef.scanWhere_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.TableRef.scanWhere_congr

/-- info: 'Lanes.Db.DbM.wp_frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.DbM.wp_frame

/-- info: 'Lanes.Db.DbM.wp_frame_and' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.DbM.wp_frame_and

/-- info: 'Lanes.Db.DbM.wp_preserves_disjoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.DbM.wp_preserves_disjoint

/-- info: 'Lanes.Db.DbM.preserves_of_writesOnly' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.DbM.preserves_of_writesOnly

-- Lanes.Db.DbMStoreSound
/-- info: 'Lanes.Db.DbM.Semantics.stepInvariant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.DbM.Semantics.stepInvariant

/-- info: 'Lanes.Db.DbM.Semantics.stepInvariant_sql' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.DbM.Semantics.stepInvariant_sql

/-- info: 'Lanes.Db.DbM.Semantics.mtr_sql_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.DbM.Semantics.mtr_sql_rel

-- Lanes.Db.AppWritesSound
/-- info: 'Lanes.App.Writes.stepInvariant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.App.Writes.stepInvariant

/-- info: 'Lanes.App.Writes.stepInvariant_sql' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.App.Writes.stepInvariant_sql

/-- info: 'Lanes.App.Writes.mtr_sql' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.App.Writes.mtr_sql

/-- info: 'Lanes.App.Writes.invariant_sql_after_migration' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.App.Writes.invariant_sql_after_migration

-- Lanes.Db.DbMCore
/-- info: 'Lanes.Db.TableRef.keyed_of_stored' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.TableRef.keyed_of_stored

/-- info: 'Lanes.Db.TableRef.keyOf_of_stored' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.TableRef.keyOf_of_stored

-- Lanes.Db.DbMStoreSound
/-- info: 'Lanes.Db.DbM.Semantics.invariant_sql_stored' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.DbM.Semantics.invariant_sql_stored

/-- info: 'Lanes.Db.DbM.Semantics.stepInvariant_sql_stored' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.DbM.Semantics.stepInvariant_sql_stored

/-- info: 'Lanes.Db.DbM.Semantics.mtr_sql_rel_stored' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.DbM.Semantics.mtr_sql_rel_stored

-- Lanes.Db.AppWritesSound
/-- info: 'Lanes.App.Writes.preservesStored' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.App.Writes.preservesStored

/-- info: 'Lanes.App.Writes.invariant_sql_stored' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.App.Writes.invariant_sql_stored

/-- info: 'Lanes.App.Writes.always_stored' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.App.Writes.always_stored

/-- info: 'Lanes.App.Writes.stepPreservesStored' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.App.Writes.stepPreservesStored

/-- info: 'Lanes.App.Writes.stepInvariant_sql_stored' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.App.Writes.stepInvariant_sql_stored

/-- info: 'Lanes.App.Writes.mtr_sql_stored' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.App.Writes.mtr_sql_stored

/-- info: 'Lanes.App.Writes.invariant_sql_after_migration_stored' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.App.Writes.invariant_sql_after_migration_stored

-- Lanes.Db.DbMCore
/-- info: 'Lanes.Db.TableRef.KeysIn.get_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.TableRef.KeysIn.get_none

/-- info: 'Lanes.Db.TableRef.KeysBelow.get_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.TableRef.KeysBelow.get_none

/-- info: 'Lanes.Db.TableRef.keysIn_of_stores' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.TableRef.keysIn_of_stores

-- Lanes.Db.DbMSound
/-- info: 'Lanes.Db.TableRef.wp_insertFresh' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.TableRef.wp_insertFresh

/-- info: 'Lanes.Db.TableRef.wpTotal_insertFresh' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.TableRef.wpTotal_insertFresh

/-- info: 'Lanes.Db.TableRef.wpResult_insertFresh' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.TableRef.wpResult_insertFresh

/-- info: 'Lanes.Db.TableRef.wpTotalFresh_insertFresh' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.TableRef.wpTotalFresh_insertFresh

/-- info: 'Lanes.Db.TableRef.wpTotalFresh_insertFresh_of_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.TableRef.wpTotalFresh_insertFresh_of_free

/-- info: 'Lanes.Db.TableRef.insertFresh_never_collides' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.TableRef.insertFresh_never_collides

/-- info: 'Lanes.Db.TableRef.insertFresh_never_collides_sql' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.TableRef.insertFresh_never_collides_sql

/-- info: 'Lanes.Db.TableRef.writesOnly_insertFresh' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.TableRef.writesOnly_insertFresh

-- Lanes.Db.Memory
/-- info: 'Lanes.Db.Memory.idAt_inj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Memory.idAt_inj

