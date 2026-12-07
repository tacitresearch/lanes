/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lanes.Semantics
import Lanes.Db.CallFlow
import Lanes.Lib.Encoding.Json.SafeSound

/-! The axiom gate (see `LanesTests/Axioms.lean`) for the theorems of `Lanes/Db/`. -/

-- Lanes.Db.Basic
/-- info: 'Lanes.Db.Value.compare_text' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Value.compare_text

/-- info: 'Lanes.Db.Value.compare_bytes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Value.compare_bytes

/-- info: 'Lanes.Db.Value.compare_bytes_prefix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Value.compare_bytes_prefix

-- Lanes.Db.Columns
/-- info: 'Lanes.Db.Columns.toRow_of_ofRow' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms Lanes.Db.Columns.toRow_of_ofRow

/-- info: 'Lanes.Db.Columns.table' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms Lanes.Db.Columns.table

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
/-- info: 'Lanes.Db.Db.holds_create' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Db.holds_create

/-- info: 'Lanes.Db.MigrationOp.tabled_applyLayoutAll' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.MigrationOp.tabled_applyLayoutAll

/-- info: 'Lanes.Db.Migration.rows_addColumn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Migration.rows_addColumn

/-- info: 'Lanes.Db.Memory.Held.migrate_tabled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Memory.Held.migrate_tabled

-- Lanes.Db.Retry
/-- info: 'Lanes.Db.Retry.backoff_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Retry.backoff_le

/-- info: 'Lanes.Db.Retry.half_le_backoff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Retry.half_le_backoff

-- Lanes.Db.LiveSound
/-- info: 'Lanes.Db.Live.step_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Live.step_bound

/-- info: 'Lanes.Db.Live.init_bound' does not depend on any axioms -/
#guard_msgs in #print axioms Lanes.Db.Live.init_bound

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
/-- info: 'Lanes.Db.Value.compare_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Value.compare_eq_iff

/-- info: 'Lanes.Db.Db.Changed.rows_eq_of_disjoint_wholeTable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Db.Changed.rows_eq_of_disjoint_wholeTable

/-- info: 'Lanes.Db.Db.Changed.tables_eq_of_disjoint_wholeTables' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Db.Changed.tables_eq_of_disjoint_wholeTables

/-- info: 'Lanes.Db.Change.meets_shares_bucket' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Change.meets_shares_bucket

/-- info: 'Lanes.Db.Change.touches_shares_bucket' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Change.touches_shares_bucket

-- Lanes.Db.Jobs
/-- info: 'Lanes.Db.Jobs.Run.key_inj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Jobs.Run.key_inj

/-- info: 'Lanes.Db.Jobs.Run.sentKey_inj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Jobs.Run.sentKey_inj

/-- info: 'Lanes.Db.Jobs.Run.key_next_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Jobs.Run.key_next_ne

/-- info: 'Lanes.Db.Jobs.Payload.JsonWire.decodeJson_encodeJson' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Jobs.Payload.JsonWire.decodeJson_encodeJson

-- Lanes.Db.JobsSound
/-- info: 'Lanes.Db.Jobs.Queue.addMsSat_ge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Jobs.Queue.addMsSat_ge

/-- info: 'Lanes.Db.Jobs.Queue.spent_zero_attempts_false' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Jobs.Queue.spent_zero_attempts_false

/-- info: 'Lanes.Db.Jobs.Queue.claimed_no_wrap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Jobs.Queue.claimed_no_wrap

/-- info: 'Lanes.Db.Jobs.Queue.finished_no_wrap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Jobs.Queue.finished_no_wrap

/-- info: 'Lanes.Db.Jobs.Queue.claimM_deadLetters_poison' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Jobs.Queue.claimM_deadLetters_poison

/-- info: 'Lanes.Db.Jobs.Queue.claimM_stale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Jobs.Queue.claimM_stale

/-- info: 'Lanes.Db.Jobs.Queue.claimM_leases_no_wrap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Jobs.Queue.claimM_leases_no_wrap

/-- info: 'Lanes.Db.Jobs.Queue.finishWithM_abort' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Jobs.Queue.finishWithM_abort

/-- info: 'Lanes.Db.Jobs.Queue.finishM_once' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Jobs.Queue.finishM_once

/-- info: 'Lanes.Db.Jobs.Queue.pruneTerminalBeforeM_preserves_pending' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Jobs.Queue.pruneTerminalBeforeM_preserves_pending

/-- info: 'Lanes.Db.Jobs.Queue.claimM_keeps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Jobs.Queue.claimM_keeps

/-- info: 'Lanes.Db.Jobs.Queue.finishM_keeps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Jobs.Queue.finishM_keeps

/-- info: 'Lanes.Db.Jobs.Queue.finishAllM_keeps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Jobs.Queue.finishAllM_keeps

/-- info: 'Lanes.Db.Jobs.Queue.handlerM_keeps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Jobs.Queue.handlerM_keeps

/-- info: 'Lanes.Db.Jobs.Queue.claimM_has' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Jobs.Queue.claimM_has

/-- info: 'Lanes.Db.Jobs.Queue.handlerM_fixed_once' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Jobs.Queue.handlerM_fixed_once

/-- info: 'Lanes.Db.Jobs.Queue.claims_nodup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Jobs.Queue.claims_nodup

-- Lanes.Db.OnceSound
/-- info: 'Lanes.Db.Keys.onceM_replay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Keys.onceM_replay

/-- info: 'Lanes.Db.Keys.onceM_mismatch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Keys.onceM_mismatch

/-- info: 'Lanes.Db.Keys.pruneBeforeM_preserves_recent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Keys.pruneBeforeM_preserves_recent

-- Lanes.Db.Worker
/-- info: 'Lanes.Db.Worker.chosen_earliest' depends on axioms: [propext] -/
#guard_msgs in #print axioms Lanes.Db.Worker.chosen_earliest

/-- info: 'Lanes.Db.Worker.attemptOf_attemptNumber' depends on axioms: [propext] -/
#guard_msgs in #print axioms Lanes.Db.Worker.attemptOf_attemptNumber

-- Lanes.Db.WorkerSound
/-- info: 'Lanes.Db.Worker.stored_runs' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms Lanes.Db.Worker.stored_runs

/-- info: 'Lanes.Db.Worker.claimed_runs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Worker.claimed_runs

/-- info: 'Lanes.Db.Worker.callNumber_inj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Worker.callNumber_inj

/-- info: 'Lanes.Db.Worker.step_calls_numbered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Worker.step_calls_numbered

/-- info: 'Lanes.Db.Worker.recover_keeps_call' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms Lanes.Db.Worker.recover_keeps_call

/-- info: 'Lanes.Db.Worker.within' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Worker.within

/-- info: 'Lanes.Db.Worker.committed_only' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Worker.committed_only

/-- info: 'Lanes.Db.Worker.once_per_job' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Worker.once_per_job

/-- info: 'Lanes.Db.Worker.once_each' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Worker.once_each

/-- info: 'Lanes.Db.Worker.slots_held' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Worker.slots_held

/-- info: 'Lanes.Db.Worker.two_workers_mutex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Worker.two_workers_mutex

/-- info: 'Lanes.Db.Worker.again_failed' does not depend on any axioms -/
#guard_msgs in #print axioms Lanes.Db.Worker.again_failed

/-- info: 'Lanes.Db.Worker.again_unknown' does not depend on any axioms -/
#guard_msgs in #print axioms Lanes.Db.Worker.again_unknown

-- Lanes.Lib.Encoding.Json.SafeSound
/-- info: 'Lanes.Json.depth_le_compress_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Json.depth_le_compress_length

/-- info: 'Lanes.Json.digits_le_compress_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Json.digits_le_compress_length

/-- info: 'Lanes.Json.normalize_mkObj_of_normalized' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Json.normalize_mkObj_of_normalized

-- Lanes.Db.TableMap
/-- info: 'Lanes.Db.TableMap.get_upsert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.TableMap.get_upsert

/-- info: 'Lanes.Db.TableMap.get_delete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.TableMap.get_delete

/-- info: 'Lanes.Db.TableMap.get_updateWhere_snd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.TableMap.get_updateWhere_snd

/-- info: 'Lanes.Db.TableMap.existsWhere_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.TableMap.existsWhere_iff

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

-- Lanes.Db.DbMSound
/-- info: 'Lanes.Db.DbM.wp_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.DbM.wp_sound

/-- info: 'Lanes.Db.DbM.wpTotal_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.DbM.wpTotal_sound

/-- info: 'Lanes.Db.DbM.commits_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.DbM.commits_sound

/-- info: 'Lanes.Db.DbM.QueryM.preserves_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.DbM.QueryM.preserves_all

/-- info: 'Lanes.Db.DbM.runMemo_eq_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.DbM.runMemo_eq_run

/-- info: 'Lanes.Db.DbM.wpResult_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.DbM.wpResult_sound

/-- info: 'Lanes.Db.TypedRunnerE.exec_abort_preserves_db' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.TypedRunnerE.exec_abort_preserves_db

/-- info: 'Lanes.Db.DbM.runViaSql_eq_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.DbM.runViaSql_eq_run

/-- info: 'Lanes.Db.DbM.runQueryViaSql_eq_runQuery' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.DbM.runQueryViaSql_eq_runQuery

/-- info: 'Lanes.Db.DbM.run_of_runViaSql_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.DbM.run_of_runViaSql_ok

/-- info: 'Lanes.Db.DbM.run_of_runViaSql_aborted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.DbM.run_of_runViaSql_aborted

-- Lanes.Db.TableRefSql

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

/-- info: 'Lanes.Db.TableRef.sumWhere_sql_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.TableRef.sumWhere_sql_sound

/-- info: 'Lanes.Db.TableRef.minWhere_sql_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.TableRef.minWhere_sql_sound

/-- info: 'Lanes.Db.TableRef.maxWhere_sql_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.TableRef.maxWhere_sql_sound

/-- info: 'Lanes.Db.TableRef.avgWhere_sql_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.TableRef.avgWhere_sql_sound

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
/-- info: 'Lanes.Db.DbM.Store.invariant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.DbM.Store.invariant

/-- info: 'Lanes.Db.DbM.Store.sqlSpec_refines' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.DbM.Store.sqlSpec_refines

/-- info: 'Lanes.Db.DbM.Store.invariant_sql' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.DbM.Store.invariant_sql

/-- info: 'Lanes.Db.DbM.Store.worlds_ne_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.DbM.Store.worlds_ne_nil

/-- info: 'Lanes.Db.DbM.Store.outside_invariant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.DbM.Store.outside_invariant

-- Lanes.Db.LeaseSound
/-- info: 'Lanes.Db.Lease.program_keeps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Lease.program_keeps
