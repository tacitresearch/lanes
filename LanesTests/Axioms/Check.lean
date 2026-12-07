/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lanes.Semantics

/-! The axiom gate (see `LanesTests/Axioms.lean`) for the theorems of `Lanes/Check/`. -/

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

-- Lanes.Check.ServiceSound
/-- info: 'Lanes.Check.Service.invariant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Check.Service.invariant

/-- info: 'Lanes.Check.Service.Routes.task_keeps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Check.Service.Routes.task_keeps

/-- info: 'Lanes.Check.Service.Routes.task_front' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Check.Service.Routes.task_front

/-- info: 'Lanes.Check.Service.within' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Check.Service.within

/-- info: 'Lanes.Check.Service.tasks_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Check.Service.tasks_le

/-- info: 'Lanes.Check.Service.next_owed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Check.Service.next_owed

/-- info: 'Lanes.Check.Service.startable_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Check.Service.startable_iff

/-- info: 'Lanes.Check.Service.eventSteps_fits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Check.Service.eventSteps_fits

/-- info: 'Lanes.Check.Service.tickSteps_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Check.Service.tickSteps_iff

/-- info: 'Lanes.Check.Service.Routes.serving_mint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Check.Service.Routes.serving_mint

-- Lanes.Check.ServiceStoreSound
/-- info: 'Lanes.Check.Service.refines_store' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Check.Service.refines_store

/-- info: 'Lanes.Check.Service.invariant_of_store' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Check.Service.invariant_of_store

-- Lanes.Check.ServiceTasksSound
/-- info: 'Lanes.Check.Service.Tasks.invariant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Check.Service.Tasks.invariant

/-- info: 'Lanes.Check.Service.Tasks.invariant_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Check.Service.Tasks.invariant_all

-- Lanes.Check.ServiceLiveSound
/-- info: 'Lanes.Check.Service.next_stepped' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Check.Service.next_stepped

/-- info: 'Lanes.Check.Service.Live.base_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Check.Service.Live.base_step

/-- info: 'Lanes.Check.Service.Live.invariant_of_served' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Check.Service.Live.invariant_of_served

/-- info: 'Lanes.Check.Service.Live.shown_forward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Check.Service.Live.shown_forward

/-- info: 'Lanes.Check.Service.Live.recorded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Check.Service.Live.recorded

/-- info: 'Lanes.Check.Service.run_of_not_wrote' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Check.Service.run_of_not_wrote

/-- info: 'Lanes.Check.Service.commit_store' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Check.Service.commit_store
