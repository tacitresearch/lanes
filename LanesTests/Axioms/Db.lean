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

-- Lanes.Db.ContractSound
/-- info: 'Lanes.Db.Record.numbered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Record.numbered

/-- info: 'Lanes.Db.Keeps.orders' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Keeps.orders

/-- info: 'Lanes.Db.Keeps.answered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Keeps.answered

/-- info: 'Lanes.Db.Runs.invariant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Runs.invariant

/-- info: 'Lanes.Db.Runs.allowed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Runs.allowed

/-- info: 'Lanes.Db.Runs.of_allowed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Runs.of_allowed

-- Lanes.Db.Counts
/-- info: 'Lanes.Db.Tallies.get_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Tallies.get_count

/-- info: 'Lanes.Db.Tallies.bounded' does not depend on any axioms -/
#guard_msgs in #print axioms Lanes.Db.Tallies.bounded

-- Lanes.Db.MemorySound
/-- info: 'Lanes.Db.Memory.step_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Memory.step_eq

/-- info: 'Lanes.Db.Memory.step_past' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Memory.step_past

/-- info: 'Lanes.Db.Memory.keeps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Memory.keeps

/-- info: 'Lanes.Db.Memory.runs_next' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Memory.runs_next

/-- info: 'Lanes.Db.Memory.Held.declare_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Memory.Held.declare_holds

/-- info: 'Lanes.Db.Memory.Held.declare_refuses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Memory.Held.declare_refuses

/-- info: 'Lanes.Db.Memory.Held.refusal_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Memory.Held.refusal_none

/-- info: 'Lanes.Db.Memory.Held.call_tabled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Memory.Held.call_tabled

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
/-- info: 'Lanes.Db.Migration.rows_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Migration.rows_apply

/-- info: 'Lanes.Db.Db.holds_create' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Db.holds_create

/-- info: 'Lanes.Db.MigrationOp.tabled_applyLayoutAll' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.MigrationOp.tabled_applyLayoutAll

/-- info: 'Lanes.Db.Memory.Held.migrate_tabled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Memory.Held.migrate_tabled

-- Lanes.Db.Ids
/-- info: 'Lanes.Db.Ids.Supply.given_nodup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Ids.Supply.given_nodup

/-- info: 'Lanes.Db.Ids.Supply.move_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Ids.Supply.move_bounded

-- Lanes.Db.Retry
/-- info: 'Lanes.Db.Retry.backoff_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Retry.backoff_le

/-- info: 'Lanes.Db.Retry.half_le_backoff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Retry.half_le_backoff

-- Lanes.Db.Sound
/-- info: 'Lanes.Db.invariant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.invariant

/-- info: 'Lanes.Db.Retry.loop_committed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Retry.loop_committed

/-- info: 'Lanes.Db.Table.clashes_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Table.clashes_none

/-- info: 'Lanes.Db.Table.without_insertSorted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Table.without_insertSorted

/-- info: 'Lanes.Db.Table.find_insertSorted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Table.find_insertSorted

/-- info: 'Lanes.Db.Table.find_insertSorted_without' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Table.find_insertSorted_without

/-- info: 'Lanes.Db.Db.setRows_setRows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Db.setRows_setRows

/-- info: 'Lanes.Db.Op.apply_upsert_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Op.apply_upsert_free

/-- info: 'Lanes.Db.Op.apply_get_held' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Op.apply_get_held

/-- info: 'Lanes.Db.Txn.interp_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Txn.interp_apply

/-- info: 'Lanes.Db.Txn.run_bind' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Txn.run_bind

/-- info: 'Lanes.Db.Op.rows_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Op.rows_apply

/-- info: 'Lanes.Db.Op.apply_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Op.apply_holds

/-- info: 'Lanes.Db.Op.apply_unheld' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Op.apply_unheld

/-- info: 'Lanes.Db.Txn.run_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Txn.run_holds

/-- info: 'Lanes.Db.Txn.All.others' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Txn.All.others

/-- info: 'Lanes.Db.TableOf.get_every' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.TableOf.get_every

/-- info: 'Lanes.Db.Op.insert_rows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Op.insert_rows

/-- info: 'Lanes.Db.Scan.run_eq_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Scan.run_eq_nil

/-- info: 'Lanes.Db.Scan.matches_lookup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Scan.matches_lookup

/-- info: 'Lanes.Db.Value.compare_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Value.compare_eq_iff

/-- info: 'Lanes.Db.world_invariant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.world_invariant

/-- info: 'Lanes.Db.worlds_ne_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.worlds_ne_nil

/-- info: 'Lanes.Db.World.mem_effects' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.World.mem_effects

/-- info: 'Lanes.Db.TableOf.every_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.TableOf.every_apply

/-- info: 'Lanes.Db.Op.unique_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Op.unique_apply

-- Lanes.Db.LiveSound
/-- info: 'Lanes.Db.Live.step_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Live.step_bound

/-- info: 'Lanes.Db.Live.init_bound' does not depend on any axioms -/
#guard_msgs in #print axioms Lanes.Db.Live.init_bound
-- Lanes.Db.VersionSound
/-- info: 'Lanes.Db.Version.atLeast_sees' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Version.atLeast_sees

/-- info: 'Lanes.Db.Version.atLeast_ofCount' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Version.atLeast_ofCount

/-- info: 'Lanes.Db.Version.sees_ofCount' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Version.sees_ofCount

/-- info: 'Lanes.Db.Query.run_withReads' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Query.run_withReads

-- Lanes.Db.MemoryLiveSound
/-- info: 'Lanes.Db.Memory.step_changed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Memory.step_changed

-- Lanes.Db.FootprintSound
/-- info: 'Lanes.Db.Query.run_after' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Query.run_after

/-- info: 'Lanes.Db.Query.run_after_commits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Query.run_after_commits

/-- info: 'Lanes.Db.Query.reads_of_disjoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Query.reads_of_disjoint

/-- info: 'Lanes.Db.Seen.after_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Seen.after_valid

/-- info: 'Lanes.Db.Op.changed_of_seen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Op.changed_of_seen

/-- info: 'Lanes.Db.Query.run_of_disjoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Query.run_of_disjoint

/-- info: 'Lanes.Db.Txn.runChanges_changed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Txn.runChanges_changed

/-- info: 'Lanes.Db.Txn.runChanges_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Txn.runChanges_run

-- Lanes.Db.ReadOnly
/-- info: 'Lanes.Db.Query.txn_bind' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Query.txn_bind

-- Lanes.Db.ReadOnlySound
/-- info: 'Lanes.Db.Query.run_txn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Query.run_txn

/-- info: 'Lanes.Db.Query.txn_reads' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms Lanes.Db.Query.txn_reads

/-- info: 'Lanes.Db.Query.keeps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Query.keeps

/-- info: 'Lanes.Db.QueryOf.txn_get' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.QueryOf.txn_get

/-- info: 'Lanes.Db.QueryOf.txn_scan' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.QueryOf.txn_scan

/-- info: 'Lanes.Db.QueryOf.txn_lookup' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.QueryOf.txn_lookup

/-- info: 'Lanes.Db.World.effects_queries' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.World.effects_queries

-- Lanes.Db.Wp
/-- info: 'Lanes.Db.Txn.wp_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Txn.wp_iff

/-- info: 'Lanes.Db.Preserves.of_wp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Preserves.of_wp

/-- info: 'Lanes.Db.Query.wp_txn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Query.wp_txn

/-- info: 'Lanes.Db.Preserves.of_queries' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Preserves.of_queries

/-- info: 'Lanes.Db.Txn.wp_bind' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Txn.wp_bind

/-- info: 'Lanes.Db.Txn.wp_get' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Txn.wp_get

/-- info: 'Lanes.Db.Txn.wp_scan' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Txn.wp_scan

/-- info: 'Lanes.Db.TableOf.wp_get' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.TableOf.wp_get

/-- info: 'Lanes.Db.TableOf.wp_scan' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.TableOf.wp_scan

/-- info: 'Lanes.Db.TableOf.wp_lookup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.TableOf.wp_lookup

/-- info: 'Lanes.Db.TableOf.Every.get' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.TableOf.Every.get

/-- info: 'Lanes.Db.TableOf.Every.scan' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.TableOf.Every.scan

/-- info: 'Lanes.Db.TableOf.Every.insert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.TableOf.Every.insert

/-- info: 'Lanes.Db.TableOf.Every.update' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.TableOf.Every.update

/-- info: 'Lanes.Db.TableOf.Every.upsert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.TableOf.Every.upsert

/-- info: 'Lanes.Db.TableOf.Every.delete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.TableOf.Every.delete

/-- info: 'Lanes.Db.TableOf.Every.other' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.TableOf.Every.other

-- Lanes.Db.Jobs
/-- info: 'Lanes.Db.Jobs.Run.key_inj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Jobs.Run.key_inj

/-- info: 'Lanes.Db.Jobs.Run.sentKey_inj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Jobs.Run.sentKey_inj

/-- info: 'Lanes.Db.Jobs.Run.key_next_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Jobs.Run.key_next_ne

-- Lanes.Db.JobsSound
/-- info: 'Lanes.Db.Jobs.Queue.addRuns_keeps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Jobs.Queue.addRuns_keeps

/-- info: 'Lanes.Db.Jobs.Queue.jobs_addRuns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Jobs.Queue.jobs_addRuns

/-- info: 'Lanes.Db.Jobs.Queue.onTable_of_adds' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms Lanes.Db.Jobs.Queue.onTable_of_adds

/-- info: 'Lanes.Db.Jobs.Queue.keeps_beside' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Jobs.Queue.keeps_beside

/-- info: 'Lanes.Db.Jobs.Queue.claimed_has' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Jobs.Queue.claimed_has

/-- info: 'Lanes.Db.Jobs.Queue.enqueue_keeps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Jobs.Queue.enqueue_keeps

/-- info: 'Lanes.Db.Jobs.Queue.listDue_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Jobs.Queue.listDue_length

/-- info: 'Lanes.Db.Jobs.Queue.listDue_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Jobs.Queue.listDue_all

/-- info: 'Lanes.Db.Jobs.Queue.claim_stale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Jobs.Queue.claim_stale

/-- info: 'Lanes.Db.Jobs.Queue.claim_attempts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Jobs.Queue.claim_attempts

/-- info: 'Lanes.Db.Jobs.Queue.claim_takes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Jobs.Queue.claim_takes

/-- info: 'Lanes.Db.Jobs.Queue.finish_stale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Jobs.Queue.finish_stale

/-- info: 'Lanes.Db.Jobs.Queue.claim_leases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Jobs.Queue.claim_leases

/-- info: 'Lanes.Db.Jobs.Queue.claim_held' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Jobs.Queue.claim_held

/-- info: 'Lanes.Db.Jobs.Queue.finish_counted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Jobs.Queue.finish_counted

/-- info: 'Lanes.Db.Jobs.Queue.finish_once' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Jobs.Queue.finish_once

/-- info: 'Lanes.Db.Jobs.Queue.finishAll_skips' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Jobs.Queue.finishAll_skips

/-- info: 'Lanes.Db.Jobs.Queue.finishAll_stale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Jobs.Queue.finishAll_stale

/-- info: 'Lanes.Db.Jobs.Queue.one_per_key' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Jobs.Queue.one_per_key

/-- info: 'Lanes.Db.Jobs.Queue.claimed_run' does not depend on any axioms -/
#guard_msgs in #print axioms Lanes.Db.Jobs.Queue.claimed_run

/-- info: 'Lanes.Db.Jobs.Queue.finish_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Jobs.Queue.finish_run

/-- info: 'Lanes.Db.Jobs.Queue.keeps_of_adds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Jobs.Queue.keeps_of_adds

/-- info: 'Lanes.Db.Jobs.Queue.fixed_of_adds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Jobs.Queue.fixed_of_adds

/-- info: 'Lanes.Db.Jobs.Queue.handler_fixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Jobs.Queue.handler_fixed

/-- info: 'Lanes.Db.Jobs.Queue.enqueue_adds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Jobs.Queue.enqueue_adds

-- Lanes.Db.OnceSound
/-- info: 'Lanes.Db.Keys.once_again' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Keys.once_again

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

/-- info: 'Lanes.Db.Jobs.Queue.claims_nodup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Jobs.Queue.claims_nodup

/-- info: 'Lanes.Db.Worker.two_workers_mutex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Worker.two_workers_mutex

-- Lanes.Db.ReadOnlySound
/-- info: 'Lanes.Db.Query.txn_count' does not depend on any axioms -/
#guard_msgs in #print axioms Lanes.Db.Query.txn_count

/-- info: 'Lanes.Db.Query.txn_scanCols' does not depend on any axioms -/
#guard_msgs in #print axioms Lanes.Db.Query.txn_scanCols

/-- info: 'Lanes.Db.QueryOf.txn_count' does not depend on any axioms -/
#guard_msgs in #print axioms Lanes.Db.QueryOf.txn_count

/-- info: 'Lanes.Db.QueryOf.txn_scanCols' does not depend on any axioms -/
#guard_msgs in #print axioms Lanes.Db.QueryOf.txn_scanCols

-- Lanes.Db.Wp
/-- info: 'Lanes.Db.Txn.wp_getForUpdate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Txn.wp_getForUpdate

/-- info: 'Lanes.Db.Txn.wp_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Txn.wp_count

/-- info: 'Lanes.Db.Txn.wp_scanCols' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Txn.wp_scanCols

-- Lanes.Lib.Encoding.Json.SafeSound
/-- info: 'Lanes.Json.depth_le_compress_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Json.depth_le_compress_length

/-- info: 'Lanes.Json.digits_le_compress_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Json.digits_le_compress_length

/-- info: 'Lanes.Json.normalize_mkObj_of_normalized' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Json.normalize_mkObj_of_normalized

-- Lanes.Db.Sound
/-- info: 'Lanes.Db.Txn.All.others_table' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Txn.All.others_table

/-- info: 'Lanes.Db.TableOf.every_of_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.TableOf.every_of_all

/-- info: 'Lanes.Db.Preserves.and' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Preserves.and

/-- info: 'Lanes.Db.Preserves.sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Preserves.sum

-- Lanes.Db.Wp
/-- info: 'Lanes.Db.Txn.wp_mapM_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Txn.wp_mapM_inv

/-- info: 'Lanes.Db.Txn.wp_forIn_list' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Txn.wp_forIn_list

/-- info: 'Lanes.Db.TableOf.wp_scanCol' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.TableOf.wp_scanCol

-- Lanes.Db.OnceSound
/-- info: 'Lanes.Db.Keys.wp_once' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Keys.wp_once

-- Lanes.Db.JobsSound
/-- info: 'Lanes.Db.Jobs.Queue.wp_enqueue_fixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Jobs.Queue.wp_enqueue_fixed

-- Lanes.Db.SequencedSound
/-- info: 'Lanes.Db.Sequenced.wp_sequence_other_table' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Sequenced.wp_sequence_other_table

-- Lanes.Web.Auth.RowsSound
/-- info: 'Lanes.Auth.Rows.Failures.wp_other_table' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Auth.Rows.Failures.wp_other_table

/-- info: 'Lanes.Auth.Rows.Sessions.wp_accepts_other_table' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Auth.Rows.Sessions.wp_accepts_other_table

-- Lanes.Db.LiveSound
/-- info: 'Lanes.Db.Live.tell_notifies' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Live.tell_notifies

/-- info: 'Lanes.Db.Live.recheckTick_advances' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Live.recheckTick_advances

/-- info: 'Lanes.Db.Live.recheck_notifies_within_interval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Live.recheck_notifies_within_interval

-- Lanes.Db.SequencedSound
/-- info: 'Lanes.Db.Sequenced.contiguous_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Sequenced.contiguous_empty

/-- info: 'Lanes.Db.Sequenced.wp_insert_contiguous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Sequenced.wp_insert_contiguous

/-- info: 'Lanes.Db.Sequenced.wp_sequence_contiguous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Sequenced.wp_sequence_contiguous

-- Lanes.Db.LiveSound
/-- info: 'Lanes.Db.Live.Indexed.init_refines' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Live.Indexed.init_refines

/-- info: 'Lanes.Db.Live.Indexed.step_refines' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Live.Indexed.step_refines

/-- info: 'Lanes.Db.Live.Indexed.step_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Live.Indexed.step_bound

-- Lanes.Db.FootprintSound
/-- info: 'Lanes.Db.Db.Changed.rows_eq_of_disjoint_wholeTable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Db.Changed.rows_eq_of_disjoint_wholeTable

/-- info: 'Lanes.Db.Db.Changed.tables_eq_of_disjoint_wholeTables' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Db.Changed.tables_eq_of_disjoint_wholeTables

/-- info: 'Lanes.Db.Change.meets_shares_bucket' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Change.meets_shares_bucket

/-- info: 'Lanes.Db.Change.touches_shares_bucket' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Change.touches_shares_bucket

/-- info: 'Lanes.Db.Returning.changed_of_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Returning.changed_of_eq

/-- info: 'Lanes.Db.Op.changed_of_returning' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Op.changed_of_returning

/-- info: 'Lanes.Db.Returning.precise_secondary_index' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Returning.precise_secondary_index

-- Lanes.Db.JobsSound
/-- info: 'Lanes.Db.Jobs.Queue.finishWith_abort' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Jobs.Queue.finishWith_abort

-- Lanes.Db.TableMap
/-- info: 'Lanes.Db.TableMap.get_upsert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.TableMap.get_upsert

/-- info: 'Lanes.Db.TableMap.get_delete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.TableMap.get_delete

/-- info: 'Lanes.Db.TableMap.get_updateWhere_snd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.TableMap.get_updateWhere_snd

/-- info: 'Lanes.Db.TableMap.existsWhere_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.TableMap.existsWhere_iff

-- Lanes.Db.DbM
/-- info: 'Lanes.Db.DbM.wp_sound' depends on axioms: [propext] -/
#guard_msgs in #print axioms Lanes.Db.DbM.wp_sound

/-- info: 'Lanes.Db.DbM.wpTotal_sound' depends on axioms: [propext] -/
#guard_msgs in #print axioms Lanes.Db.DbM.wpTotal_sound

/-- info: 'Lanes.Db.DbM.commits_sound' depends on axioms: [propext] -/
#guard_msgs in #print axioms Lanes.Db.DbM.commits_sound

/-- info: 'Lanes.Db.DbM.QueryM.preserves_all' does not depend on any axioms -/
#guard_msgs in #print axioms Lanes.Db.DbM.QueryM.preserves_all

/-- info: 'Lanes.Db.DbM.runMemo_eq_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.DbM.runMemo_eq_run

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

-- Lanes.Db.JobsSound
/-- info: 'Lanes.Db.Jobs.Queue.addMsSat_ge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Jobs.Queue.addMsSat_ge

/-- info: 'Lanes.Db.Jobs.Queue.spent_zero_attempts_false' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Jobs.Queue.spent_zero_attempts_false

/-- info: 'Lanes.Db.Jobs.Queue.claimedSafe_no_wrap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Jobs.Queue.claimedSafe_no_wrap

/-- info: 'Lanes.Db.Jobs.Queue.finishedSafe_no_wrap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Jobs.Queue.finishedSafe_no_wrap

/-- info: 'Lanes.Db.Jobs.Queue.enqueue_headroom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Jobs.Queue.enqueue_headroom

/-- info: 'Lanes.Db.Jobs.Queue.claimSafe_keeps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Jobs.Queue.claimSafe_keeps

/-- info: 'Lanes.Db.Jobs.Queue.claimSafe_deadLetters_poison' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Jobs.Queue.claimSafe_deadLetters_poison

/-- info: 'Lanes.Db.Jobs.Queue.finishAllSafe_keeps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Jobs.Queue.finishAllSafe_keeps

/-- info: 'Lanes.Db.Jobs.Queue.finishAllSafe_isolates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Jobs.Queue.finishAllSafe_isolates

/-- info: 'Lanes.Db.Jobs.Queue.pruneTerminalBefore_preserves_pending' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Jobs.Queue.pruneTerminalBefore_preserves_pending

-- Lanes.Db.OnceSound
/-- info: 'Lanes.Db.Keys.pruneBefore_preserves_recent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Keys.pruneBefore_preserves_recent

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
/-- info: 'Lanes.Db.DbM.wpResult_sound' does not depend on any axioms -/
#guard_msgs in #print axioms Lanes.Db.DbM.wpResult_sound

/-- info: 'Lanes.Db.TypedRunnerE.exec_abort_preserves_db' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms Lanes.Db.TypedRunnerE.exec_abort_preserves_db

/-- info: 'Lanes.Db.DbM.runViaSql_eq_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.DbM.runViaSql_eq_run

/-- info: 'Lanes.Db.DbM.runQueryViaSql_eq_runQuery' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.DbM.runQueryViaSql_eq_runQuery

/-- info: 'Lanes.Db.TableRef.getMany_sql_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.TableRef.getMany_sql_sound

/-- info: 'Lanes.Db.TableRef.scanKeyset_sql_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.TableRef.scanKeyset_sql_sound

/-- info: 'Lanes.Db.TableRef.forUpdateSkipLocked_sql_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.TableRef.forUpdateSkipLocked_sql_sound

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

/-- info: 'Lanes.Db.TableRef.modify_sql_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.TableRef.modify_sql_sound

/-- info: 'Lanes.Db.TableRef.modifyReturning_sql_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.TableRef.modifyReturning_sql_sound

-- Lanes.Db.DbMStoreSound
/-- info: 'Lanes.Db.DbM.Store.invariant' depends on axioms: [propext] -/
#guard_msgs in #print axioms Lanes.Db.DbM.Store.invariant

/-- info: 'Lanes.Db.DbM.Store.invariant_sql' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.DbM.Store.invariant_sql

/-- info: 'Lanes.Db.DbM.Store.outside_invariant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.DbM.Store.outside_invariant

-- Lanes.Db.Jobs
/-- info: 'Lanes.Db.Jobs.Payload.JsonWire.decodeJson_encodeJson' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Jobs.Payload.JsonWire.decodeJson_encodeJson

-- Lanes.Db.JobsSound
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

-- Lanes.Db.OnceSound
/-- info: 'Lanes.Db.Keys.onceM_replay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Keys.onceM_replay

/-- info: 'Lanes.Db.Keys.onceM_mismatch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Keys.onceM_mismatch

/-- info: 'Lanes.Db.Keys.pruneBeforeM_preserves_recent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Keys.pruneBeforeM_preserves_recent
