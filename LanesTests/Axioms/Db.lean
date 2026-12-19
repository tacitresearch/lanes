/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lanes.Proofs
import Lanes.Db.CallFlow
import Lanes.Lib.Encoding.Json.PlainSound

/-! The axiom gate (see `LanesTests/Axioms.lean`) for the theorems of `Lanes/Db/`. -/

-- Lanes.Db.Basic
lanes_gate [
  Lanes.Db.Sql.Value.compare_text,
  Lanes.Db.Sql.Value.compare_bytes,
  Lanes.Db.Sql.Value.compare_bytes_prefix
]

-- Lanes.Db.Columns
lanes_gate [
  Lanes.Db.TableCodec.encodeKey_inj,
  Lanes.Db.TableMap.every_iff_get,
  Lanes.Db.RowCodec.tableCodec
]

-- Lanes.Db.Counts
lanes_gate [
  Lanes.Db.Tallies.get_count,
  Lanes.Db.Tallies.bounded
]

-- Lanes.Db.Ddl
lanes_gate [
  Lanes.Db.Ddl.postgresTableStmts_length,
  Lanes.Db.Ddl.sqliteTableStmts_length,
  Lanes.Db.Ddl.postgresCreateTable_mem_schemaStmts,
  Lanes.Db.Ddl.postgresCreateIndex_mem_schemaStmts,
  Lanes.Db.Ddl.sqliteCreateTable_mem_schemaStmts,
  Lanes.Db.Ddl.sqliteCreateIndex_mem_schemaStmts,
  Lanes.Db.Ddl.postgresSchemaDdl_nonempty,
  Lanes.Db.Ddl.sqliteSchemaDdl_nonempty
]

-- Lanes.Db.Migration
lanes_gate [
  Lanes.Db.Migration.holds_apply,
  Lanes.Db.MigrationOp.holds_applyAll
]

-- Lanes.Db.MigrationSound
lanes_gate [
  Lanes.Db.Sql.State.holds_create,
  Lanes.Db.MigrationOp.tabled_applyLayoutAll,
  Lanes.Db.Migration.rows_addColumn,
  Lanes.Db.Migration.runSchema_ofSchema,
  Lanes.Db.Memory.Held.migrate_tabled
]

-- Lanes.Db.Retry
lanes_gate [
  Lanes.Db.Retry.backoff_le,
  Lanes.Db.Retry.half_le_backoff
]

-- Lanes.Db.Workflow
lanes_gate [
  Lanes.Db.Workflow.Of.fold_step,
  Lanes.Db.Workflow.Of.fold_bind,
  Lanes.Db.Workflow.Of.bind_done,
  Lanes.Db.Workflow.Of.bind_assoc,
  Lanes.Db.Workflow.Of.mapOp_map,
  Lanes.Db.Workflow.Of.mapOp_bind,
  Lanes.Db.Workflow.Of.fold_mapOp,
  Lanes.Db.Workflow.Of.step_mapOp
]

-- Lanes.Db.LiveSound
lanes_gate [
  Lanes.Db.Live.step_bound,
  Lanes.Db.Live.init_bound,
  Lanes.Db.Live.opened_of_room,
  Lanes.Db.Live.watch_of_room,
  Lanes.Db.Live.tell_notifies,
  Lanes.Db.Live.recheckTick_advances,
  Lanes.Db.Live.recheck_notifies_within_interval,
  Lanes.Db.Live.Indexed.init_refines,
  Lanes.Db.Live.Indexed.step_refines,
  Lanes.Db.Live.Indexed.step_bound
]

-- Lanes.Db.VersionSound
lanes_gate [
  Lanes.Db.Version.atLeast_sees,
  Lanes.Db.Version.atLeast_ofCount,
  Lanes.Db.Version.sees_ofCount
]

-- Lanes.Db.FootprintSound
lanes_gate [
  Lanes.Db.Sql.Value.compare_eq_iff,
  Lanes.Db.Sql.State.Changed.rows_eq_of_disjoint_wholeTable,
  Lanes.Db.Sql.State.Changed.tables_eq_of_disjoint_wholeTables,
  Lanes.Db.Change.meets_shares_bucket,
  Lanes.Db.Change.touches_shares_bucket,
  Lanes.Db.Sql.Op.exec_scanFilter_eq_of_disjoint,
  Lanes.Db.Sql.Op.exec_countFilter_eq_of_disjoint,
  Lanes.Db.Sql.Op.exec_existsFilter_eq_of_disjoint,
  Lanes.Db.Sql.Op.exec_countBy_eq_of_disjoint
]

-- Lanes.Db.Prune
lanes_gate [Lanes.Db.PruneTask.cutoff?_eq_some]

-- Lanes.Db.Jobs
lanes_gate [
  Lanes.Db.Jobs.Run.key_inj,
  Lanes.Db.Jobs.Run.sentKey_inj,
  Lanes.Db.Jobs.Run.key_next_ne,
  Lanes.Db.Jobs.Payload.json_lawful
]

-- Lanes.Db.JobsSound
lanes_gate [
  Lanes.Db.Jobs.Queue.addMsSat_ge,
  Lanes.Db.Jobs.Queue.finishWith_keeps,
  Lanes.Db.Jobs.Queue.spent_zero_attempts_false,
  Lanes.Db.Jobs.Queue.claimed_no_wrap,
  Lanes.Db.Jobs.Queue.finished_no_wrap,
  Lanes.Db.Jobs.Queue.claim_deadLetters_poison,
  Lanes.Db.Jobs.Queue.claim_stale,
  Lanes.Db.Jobs.Queue.claim_leases_no_wrap,
  Lanes.Db.Jobs.Queue.wpResult_enqueueWithId,
  Lanes.Db.Jobs.Queue.wpResult_enqueue,
  Lanes.Db.Jobs.Queue.finishWith_abort,
  Lanes.Db.Jobs.Queue.finishWith_once,
  Lanes.Db.Jobs.Queue.claim_ends,
  Lanes.Db.Jobs.Queue.finishWith_ends,
  Lanes.Db.Jobs.Queue.cancel_ends,
  Lanes.Db.Jobs.Queue.claim_exhausts,
  Lanes.Db.Jobs.Queue.finishWith_tells,
  Lanes.Db.Jobs.Queue.cancel_tells,
  Lanes.Db.Jobs.Queue.pruneTerminalBefore_preserves_pending,
  Lanes.Db.Jobs.Queue.claim_keeps,
  Lanes.Db.Jobs.Queue.claim_has,
  Lanes.Db.Jobs.Queue.claim_lease_step,
  Lanes.Db.Jobs.Queue.finishWith_lease_step,
  Lanes.Db.Jobs.Queue.claim_keepsDone,
  Lanes.Db.Jobs.Queue.finishWith_done,
  Lanes.Db.Jobs.Queue.KeyIndexed.clash_same,
  Lanes.Db.Jobs.Queue.KeyIndexed.keyNoClash,
  Lanes.Db.Jobs.JobRow.rowBytes_eq,
  Lanes.Db.Jobs.Queue.fitsHeadroom_of_bounds,
  Lanes.Db.Jobs.Queue.spentRaw_eq_spent,
  Lanes.Db.Jobs.Queue.decodeJobRow_leaseRaw,
  Lanes.Db.Jobs.Queue.decodeJobRow_leaseRaw_none,
  Lanes.Db.Jobs.Queue.leaseRaw_rowBytes_eq,
  Lanes.Db.Jobs.Queue.leaseRaw_reworked,
  Lanes.Db.Jobs.Queue.listDueSkip_run,
  Lanes.Db.Jobs.Queue.listDueSkip_keeps,
  Lanes.Db.Jobs.Queue.dueSkipRows_length_le,
  Lanes.Db.Jobs.Queue.dueSkipRows_skips_held,
  Lanes.Db.Jobs.Queue.dueSkipRows_nonempty_of_unheld,
  Lanes.Db.Jobs.Queue.dueSkipRows_selects_after_held,
  Lanes.Db.Jobs.Queue.deadLetterUnreadable_keeps,
  Lanes.Db.Jobs.Queue.deadLetterUnreadable_skips_readable
]

-- Lanes.Db.IdempotencySound
lanes_gate [
  Lanes.Db.IdempotencyKeys.once_replay,
  Lanes.Db.IdempotencyKeys.once_mismatch,
  Lanes.Db.IdempotencyKeys.wpTotal_check,
  Lanes.Db.IdempotencyKeys.wpTotal_record,
  Lanes.Db.IdempotencyKeys.wpTotalFresh_once,
  Lanes.Db.IdempotencyKeys.wpTotal_once,
  Lanes.Db.IdempotencyKeys.wpTotal_once_replay,
  Lanes.Db.IdempotencyKeys.wp_once_recorded,
  Lanes.Db.IdempotencyKeys.wpTotal_once_recorded,
  Lanes.Db.IdempotencyKeys.wpResult_once_mismatch,
  Lanes.Db.IdempotencyKeys.pruneBefore_preserves_recent
]

-- Lanes.Lib.Encoding.Json.PlainSound
lanes_gate [
  Lanes.Json.depth_le_compress_length,
  Lanes.Json.digits_le_compress_length,
  Lanes.Json.parse_compress_plain,
  Lanes.Json.ofText?_text
]

-- Lanes.Db.TableMap
lanes_gate [
  Lanes.Db.TableMap.get_upsert,
  Lanes.Db.TableMap.insert_of_get_none,
  Lanes.Db.TableMap.length_scanInOrder,
  Lanes.Db.TableMap.countWhere_le_size,
  Lanes.Db.TableMap.insert_of_get_some,
  Lanes.Db.TableMap.mem_filter,
  Lanes.Db.TableMap.filter_and,
  Lanes.Db.TableMap.mem_scanInOrder,
  Lanes.Db.TableMap.scanInOrder_ne_nil,
  Lanes.Db.TableMap.get_delete,
  Lanes.Db.TableMap.get_updateWhere_snd,
  Lanes.Db.TableMap.existsWhere_iff,
  Lanes.Db.TableMap.size_le_of_key_window,
  Lanes.Db.TableMap.size_le_of_int64_window,
  Lanes.Db.Int64Scalar.toInt64_inj
]

-- Lanes.Db.CallFlow
lanes_gate [
  Lanes.Db.CallFlow.clampUInt32_le,
  Lanes.Db.CallFlow.decide_committed,
  Lanes.Db.CallFlow.decide_unknown,
  Lanes.Db.CallFlow.decide_wait_le,
  Lanes.Db.CallFlow.decide_respects_deadline,
  Lanes.Db.CallFlow.takeId_recordId,
  Lanes.Db.CallFlow.takeId_recordId_preserved
]

-- Lanes.Db.DbMSound
lanes_gate [
  Lanes.Db.DbM.wp_liftTotal,
  Lanes.Db.DbM.wpTotal_liftTotal,
  Lanes.Db.DbM.wpResult_liftTotal,
  Lanes.Db.DbM.runQuery_ofTotal,
  Lanes.Db.DbM.wp_ofTotal,
  Lanes.Db.DbM.wpTotal_ofTotal,
  Lanes.Db.DbM.wpTotalFresh_ofTotal,
  Lanes.Db.DbM.wpResult_ofTotal,
  Lanes.Db.DbM.writesOnly_ofTotal,
  Int64.toInt_sub_of_bounds,
  Lanes.Db.TableRef.wp_modify,
  Lanes.Db.TableRef.wpTotal_modify,
  Lanes.Db.TableRef.wpResult_modify,
  Lanes.Db.TableRef.wp_modifyReturning,
  Lanes.Db.TableRef.wpTotal_modifyReturning,
  Lanes.Db.TableRef.wpResult_modifyReturning,
  Lanes.Db.DbM.runQuery_mapError,
  Lanes.Db.DbM.wp_sound,
  Lanes.Db.DbM.wpTotal_sound,
  Lanes.Db.DbM.commits_sound,
  Lanes.Db.DbM.wpTotalFresh_sound,
  Lanes.Db.DbM.wpTotalFresh_true,
  Lanes.Db.DbM.wpTotalFresh_mono,
  Lanes.Db.DbM.wpTotalFresh_of_wpTotal,
  Lanes.Db.DbM.drawsFresh_true,
  Lanes.Db.DbM.wp_of_wpResult,
  Lanes.Db.DbM.wpResult_of_wpTotal,
  Lanes.Db.DbM.wpGen_sound,
  Lanes.Db.DbM.wpGen_mono,
  Lanes.Db.DbM.wpGen_and,
  Lanes.Db.DbM.wpGen_bind,
  Lanes.Db.DbM.wpGen_query_fresh,
  Lanes.Db.DbM.wpGen_liftQuery,
  Lanes.Db.DbM.wpTotal_both3,
  Lanes.Db.DbM.wpTotal_both4,
  Lanes.Db.DbM.wpTotalFresh_bind,
  Lanes.Db.DbM.wpTotalFresh_mapError,
  Lanes.Db.DbM.wpTotalFresh_liftQuery,
  Lanes.Db.DbM.QueryM.preserves_all,
  Lanes.Db.DbM.wpResult_sound,
  Lanes.Db.DbM.runViaSql_eq_run,
  Lanes.Db.DbM.runQueryViaSql_eq_runQuery,
  Lanes.Db.DbM.run_of_runViaSql_ok,
  Lanes.Db.DbM.run_of_runViaSql_aborted
]

-- Lanes.Db.TableRefSql
lanes_gate [
  Lanes.Db.OrderBy.scanInOrder_head,
  Lanes.Db.OrderBy.before_total,
  Lanes.Db.OrderBy.before_trans,
  Lanes.Db.Column.asc_before,
  Lanes.Db.Column.desc_before,
  Lanes.Db.Sql.Value.compare_int_ne_gt,
  Lanes.Db.Sql.Value.compare_int_ne_lt,
  Lanes.Db.TableRef.get_sql_sound,
  Lanes.Db.TableRef.contains_sql_sound,
  Lanes.Db.TableRef.countWhere_sql_sound,
  Lanes.Db.TableRef.existsWhere_sql_sound,
  Lanes.Db.TableRef.scanWhere_sql_sound,
  Lanes.Db.TableRef.insert_sql_sound,
  Lanes.Db.TableRef.upsert_sql_sound,
  Lanes.Db.TableRef.replace_sql_sound,
  Lanes.Db.TableRef.patch_sql_sound,
  Lanes.Db.TableRef.delete_sql_sound,
  Lanes.Db.TableRef.updateWhere_sql_sound,
  Lanes.Db.TableRef.deleteWhere_sql_sound,
  Lanes.Db.TableRef.getMany_sql_sound,
  Lanes.Db.TableRef.scanKeyset_sql_sound,
  Lanes.Db.TableRef.countFilter_sql_sound,
  Lanes.Db.TableRef.existsFilter_sql_sound,
  Lanes.Db.TableRef.scanFilter_sql_sound,
  Lanes.Db.TableRef.scanKeysetFilter_sql_sound,
  Lanes.Db.KeysetOrder.toOrderBy_specs_eq_after_bound,
  Lanes.Db.KeysetOrder.after_bound_columns,
  Lanes.Db.KeysetOrder.after_bound_order,
  Lanes.Db.KeysetOrder.afterRow_eval_strict,
  Lanes.Db.KeysetOrder.afterRow_eval_lt_iff,
  Lanes.Db.KeysetOrder.afterRow_strict_before,
  Lanes.Db.TableRef.sumWhere_sql_sound,
  Lanes.Db.TableRef.minWhere_sql_sound,
  Lanes.Db.TableRef.maxWhere_sql_sound,
  Lanes.Db.TableRef.avgWhere_sql_sound,
  Lanes.Db.TableMap.groupCountsOf_perm,
  Lanes.Db.TableRef.countBy_sql_sound,
  Lanes.Db.TableRef.replaceReturning_sql_sound,
  Lanes.Db.TableRef.patchReturning_sql_sound,
  Lanes.Db.TableRef.updateWhereCount_sql_sound,
  Lanes.Db.TableRef.deleteReturning_sql_sound,
  Lanes.Db.TableRef.deleteWhereCount_sql_sound
]

-- Lanes.Db.DbMStoreSound
lanes_gate [
  Lanes.Db.DbM.Semantics.invariant,
  Lanes.Db.DbM.Semantics.sqlSpec_refines,
  Lanes.Db.DbM.Semantics.invariant_sql
]

-- Lanes.Db.AppWritesSound
lanes_gate [
  Lanes.App.Writes.preserves,
  Lanes.App.Writes.invariant,
  Lanes.App.Writes.invariant_sql,
  Lanes.App.Writes.always,
  Lanes.App.Writes.always_of_stores,
  Lanes.Db.TableRef.keyed_of_stores
]

-- Lanes.Db.MemorySound
lanes_gate [
  Lanes.Db.Memory.runDbMTracked_runViaSql,
  Lanes.Db.Memory.Held.txn_kept,
  Lanes.Db.Memory.Held.txn_committed,
  Lanes.Db.Memory.Held.txn_aborted
]

-- Lanes.Db.LeaseTxnSound
lanes_gate [
  Lanes.Db.Lease.program_preserves,
  Lanes.Db.Lease.claimDue_keeps,
  Lanes.Db.Lease.claimDue_has,
  Lanes.Db.Lease.finish_keeps,
  Lanes.Db.Lease.finish_uncounted,
  Lanes.Db.Lease.wp_claimEach,
  Lanes.Db.Lease.wp_claimDue,
  Lanes.Db.Lease.wp_finish,
  Lanes.Db.Lease.wp_cmdHandler,
  Lanes.Db.Jobs.Queue.wp_claim_reworked,
  Lanes.Db.Jobs.Queue.wp_finishWith_reworked,
  Lanes.Db.Lease.wp_cmdHandler_reworked,
  Lanes.Db.Jobs.Queue.wpTotal_enqueueWithId,
  Lanes.Db.Jobs.Queue.wp_enqueueWithId_grew,
  Lanes.Db.Jobs.Queue.LeaseKeeps.of_grew,
  Lanes.Db.Jobs.Queue.BoundKeeps.of_grew,
  Lanes.Db.Jobs.Queue.Keeps.of_grew,
  Lanes.Db.Jobs.Queue.KeepsDone.of_grew,
  Lanes.Db.Jobs.Queue.fitsHeadroom_iff,
  Lanes.Db.Jobs.Queue.decodeJobRow_id,
  Lanes.Db.Jobs.Queue.Grew.refl,
  Lanes.Db.Jobs.Queue.Grew.trans,
  Lanes.Db.Jobs.Queue.Grew.row,
  Lanes.Db.Jobs.Queue.Grew.of_getMap,
  Lanes.Db.Jobs.Queue.Grew.idWell,
  Lanes.Db.Jobs.Queue.Grew.keyNoClash,
  Lanes.Db.Jobs.Queue.Grew.leaseNonNeg,
  Lanes.Db.Jobs.Queue.Grew.leaseMono,
  Lanes.Db.Lease.claimEach_leases,
  Lanes.Db.Lease.claimDue_leases,
  Lanes.Db.Lease.finish_leaseSafe,
  Lanes.Db.Lease.claimDue_keepsDone,
  Lanes.Db.Lease.finish_done,
  Lanes.Db.Lease.wp_claimDueSkip,
  Lanes.Db.Lease.wp_claimDueSkip_reworked,
  Lanes.Db.Lease.claimDueSkip_keeps,
  Lanes.Db.Lease.claimDueSkip_has,
  Lanes.Db.Lease.claimDueSkip_run,
  Lanes.Db.Lease.claimDueSkip_leases,
  Lanes.Db.Lease.claimDueSkip_keepsDone,
  Lanes.Db.Lease.claimDueSkip_skips_held
]

-- Lanes.Db.LeaseRecordsSound
lanes_gate [
  Lanes.Db.Lease.records,
  Lanes.Db.Lease.Records.read
]

-- Lanes.Db.LeaseTasksSound
lanes_gate [Lanes.Db.Lease.Proof.tasks]

-- Lanes.Db.LeaseSound
lanes_gate [
  Lanes.Db.Lease.calls_claimed,
  Lanes.Db.Lease.claimedOnly_oncePerRun,
  Lanes.Db.Lease.oneLease,
  Lanes.Db.Lease.doneAnswered,
  Lanes.Db.Lease.next_room
]

-- Lanes.Db.DbMSound
lanes_gate [
  Lanes.Db.DbM.bind_runQuery_congr,
  Lanes.Db.TableRef.get_congr,
  Lanes.Db.TableRef.getMany_congr,
  Lanes.Db.TableRef.countWhere_congr,
  Lanes.Db.TableRef.scanWhere_congr,
  Lanes.Db.DbM.wp_frame,
  Lanes.Db.DbM.wp_frame_and,
  Lanes.Db.DbM.wp_preserves_disjoint,
  Lanes.Db.DbM.preserves_of_writesOnly,
  Lanes.Db.DbM.writesOnly_map,
  Lanes.Db.DbM.writesOnly_both,
  Lanes.Db.DbM.writesOnly_both3,
  Lanes.Db.DbM.writesOnly_both4
]

-- Lanes.Db.DbMStoreSound
lanes_gate [
  Lanes.Db.DbM.Semantics.stepInvariant,
  Lanes.Db.DbM.Semantics.stepInvariant_sql,
  Lanes.Db.DbM.Semantics.mtr_sql_rel
]

-- Lanes.Db.AppWritesSound
lanes_gate [
  Lanes.App.Writes.stepInvariant,
  Lanes.App.Writes.stepInvariant_sql,
  Lanes.App.Writes.mtr_sql,
  Lanes.App.Writes.invariant_sql_after_migration
]

-- Lanes.Db.DbMCore
lanes_gate [
  Lanes.Db.TableRef.keyed_of_stored,
  Lanes.Db.TableRef.keyOf_of_stored
]

-- Lanes.Db.DbMStoreSound
lanes_gate [
  Lanes.Db.DbM.Semantics.invariant_sql_stored,
  Lanes.Db.DbM.Semantics.stepInvariant_sql_stored,
  Lanes.Db.DbM.Semantics.mtr_sql_rel_stored
]

-- Lanes.Db.AppWritesSound
lanes_gate [
  Lanes.App.Writes.preservesStored,
  Lanes.App.Writes.invariant_sql_stored,
  Lanes.App.Writes.always_stored,
  Lanes.App.Writes.stepPreservesStored,
  Lanes.App.Writes.stepInvariant_sql_stored,
  Lanes.App.Writes.mtr_sql_stored,
  Lanes.App.Writes.invariant_sql_after_migration_stored
]

-- Lanes.Db.DbMCore
lanes_gate [
  Lanes.Db.TableRef.KeysIn.get_none,
  Lanes.Db.TableRef.KeysBelow.get_none,
  Lanes.Db.TableRef.keysIn_of_stores
]

-- Lanes.Db.DbMSound
lanes_gate [
  Lanes.Db.TableRef.wp_insertFresh,
  Lanes.Db.TableRef.wpTotal_insertFresh,
  Lanes.Db.TableRef.wpResult_insertFresh,
  Lanes.Db.TableRef.wpTotalFresh_insertFresh,
  Lanes.Db.TableRef.wpTotalFresh_insertFresh_of_free,
  Lanes.Db.TableRef.insertFresh_never_collides,
  Lanes.Db.TableRef.insertFresh_never_collides_sql,
  Lanes.Db.TableRef.writesOnly_insertFresh,
  Lanes.Db.TableRef.wpGen_getManyChunked,
  Lanes.Db.TableRef.keysFromChanges_nil,
  Lanes.Db.TableRef.keysFromChanges_other,
  Lanes.Db.TableRef.keysFromChanges_ofRow,
  Lanes.Db.TableRef.keysFromChanges_ofKey,
  Lanes.Db.TableRef.keysFromChanges_coarsened
]

-- Lanes.Db.Memory
lanes_gate [Lanes.Db.Memory.idAt_inj]

