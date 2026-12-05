/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lanes.Semantics

/-! The axiom gate (see `LanesTests/Axioms.lean`) for the theorems of `Lanes/Check/`. -/

-- Lanes.Check.Complete
/-- info: 'Lanes.SysState.mem_successors_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.SysState.mem_successors_iff

-- Lanes.Check.EquivDecide
/-- info: 'Lanes.SysState.equiv_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.SysState.equiv_iff

/-- info: 'Lanes.netEquiv_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.netEquiv_iff

-- Lanes.Check.LassoSound
/-- info: 'Lanes.Check.Lasso.check_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Check.Lasso.check_sound

/-- info: 'Lanes.Check.Lasso.check_sound_of_respects' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Check.Lasso.check_sound_of_respects

/-- info: 'Lanes.Check.live_starved' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Check.live_starved

/-- info: 'Lanes.Check.live_starved_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Check.live_starved_sound

/-- info: 'Lanes.Check.live_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Check.live_sound

/-- info: 'Lanes.Check.live_sound_of_lawful' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Check.live_sound_of_lawful

/-- info: 'Lanes.Check.live_ok_spec_fair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Check.live_ok_spec_fair

/-- info: 'Lanes.Check.live_starved_spec_fair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Check.live_starved_spec_fair

-- Lanes.Check.FingerprintSound
/-- info: 'Lanes.Check.fingerprint_violated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Check.fingerprint_violated

/-- info: 'Lanes.Check.fingerprint_deadlock' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Check.fingerprint_deadlock

/-- info: 'Lanes.Check.fingerprint_witness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Check.fingerprint_witness

/-- info: 'Lanes.Check.fingerprint_fingerprinted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Check.fingerprint_fingerprinted

/-- info: 'Lanes.Check.fingerprint_ok_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Check.fingerprint_ok_spec

-- Lanes.Check.Search
/-- info: 'Lanes.Check.Report.passed_iff' depends on axioms: [propext] -/
#guard_msgs in #print axioms Lanes.Check.Report.passed_iff

/-- info: 'Lanes.Check.Report.exitCode_eq_zero_iff' depends on axioms: [propext] -/
#guard_msgs in #print axioms Lanes.Check.Report.exitCode_eq_zero_iff

/-- info: 'Lanes.Check.Report.ok_iff' depends on axioms: [propext] -/
#guard_msgs in #print axioms Lanes.Check.Report.ok_iff

-- Lanes.Check.SearchSound
/-- info: 'Lanes.Check.search_violated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Check.search_violated

/-- info: 'Lanes.Check.search_deadlock' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Check.search_deadlock

/-- info: 'Lanes.Check.search_witness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Check.search_witness

/-- info: 'Lanes.Check.search_states_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Check.search_states_le

/-- info: 'Lanes.Check.search_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Check.search_sound

/-- info: 'Lanes.Check.search_sound_of_lawful' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Check.search_sound_of_lawful

/-- info: 'Lanes.Check.search_ok_spec_invariant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Check.search_ok_spec_invariant

/-- info: 'Lanes.Check.search_violated_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Check.search_violated_spec

/-- info: 'Lanes.Check.search_witness_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Check.search_witness_spec

/-- info: 'Lanes.Check.search_unreached' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Check.search_unreached

/-- info: 'Lanes.Check.search_deadlock_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Check.search_deadlock_free

/-- info: 'Lanes.Check.search_reached' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Check.search_reached

/-- info: 'Lanes.Check.search_unreached_exists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Check.search_unreached_exists

-- Lanes.Check.SystemSound
/-- info: 'Lanes.Scenario.reachable_iff_exists_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Scenario.reachable_iff_exists_run

/-- info: 'Lanes.Check.Node.trafficHash_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Check.Node.trafficHash_eq

/-- info: 'Lanes.Check.Node.beq_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Check.Node.beq_iff

/-- info: 'Lanes.Scenario.reachable_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Scenario.reachable_iff

/-- info: 'Lanes.Check.system_violated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Check.system_violated

/-- info: 'Lanes.Check.systemFingerprinted_violated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Check.systemFingerprinted_violated

/-- info: 'Lanes.Check.system_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Check.system_sound

/-- info: 'Lanes.Check.system_sound_of_respects' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Check.system_sound_of_respects

/-- info: 'Lanes.World.equiv_flipUnordered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.World.equiv_flipUnordered

/-- info: 'Lanes.Check.Property.alwaysQuiet_equiv' depends on axioms: [propext] -/
#guard_msgs in #print axioms Lanes.Check.Property.alwaysQuiet_equiv

/-- info: 'Lanes.Check.Property.sometimesQuiet_equiv' depends on axioms: [propext] -/
#guard_msgs in #print axioms Lanes.Check.Property.sometimesQuiet_equiv

/-- info: 'Lanes.Check.LeadsTo.quiet_equiv' depends on axioms: [propext] -/
#guard_msgs in #print axioms Lanes.Check.LeadsTo.quiet_equiv

/-- info: 'Lanes.Check.liveSystem_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Check.liveSystem_sound

/-- info: 'Lanes.Check.liveSystem_sound_of_respects' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Check.liveSystem_sound_of_respects

/-- info: 'Lanes.Check.liveSystem_starved_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Check.liveSystem_starved_sound

/-- info: 'Lanes.Check.dstSystem_failure_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Check.dstSystem_failure_valid

-- Lanes.Check.WorldEquiv
/-- info: 'Lanes.World.Equiv.next' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.World.Equiv.next

-- Lanes.Check.DstSound
/-- info: 'Lanes.Check.shrinkTrace_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Check.shrinkTrace_sound

/-- info: 'Lanes.Check.fuzzModel_failure_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Check.fuzzModel_failure_valid

/-- info: 'Lanes.Check.fuzzModel_reached_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Check.fuzzModel_reached_sound

/-- info: 'Lanes.Check.dst_failure_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Check.dst_failure_valid

/-- info: 'Lanes.Check.dst_reached_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Check.dst_reached_sound

/-- info: 'Lanes.Check.dst_sound_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Check.dst_sound_spec

/-- info: 'Lanes.Check.dst_reached_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Check.dst_reached_spec

/-- info: 'Lanes.Check.dstWithRole_sound_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Check.dstWithRole_sound_spec

/-- info: 'Lanes.Check.dstWithRole_reached_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Check.dstWithRole_reached_spec

/-- info: 'Lanes.Check.dstWithPolicy_sound_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Check.dstWithPolicy_sound_spec

/-- info: 'Lanes.Check.dstWithPolicy_reached_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Check.dstWithPolicy_reached_spec
