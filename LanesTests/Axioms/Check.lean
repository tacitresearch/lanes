/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lanes.Proofs

/-! The axiom gate (see `LanesTests/Axioms.lean`) for the theorems of `Lanes/Check/`. -/

-- Lanes.Check.LassoSound
lanes_gate [
  Lanes.Check.Lasso.check_sound,
  Lanes.Check.Lasso.check_sound_of_respects,
  Lanes.Check.live_starved,
  Lanes.Check.live_starved_sound,
  Lanes.Check.live_sound,
  Lanes.Check.live_sound_of_lawful,
  Lanes.Check.live_ok_spec_fair,
  Lanes.Check.live_starved_spec_fair
]

-- Lanes.Check.Search
lanes_gate [
  Lanes.Check.Report.passed_iff,
  Lanes.Check.Report.exitCode_eq_zero_iff,
  Lanes.Check.Report.ok_iff,
  Lanes.Db.Invariant.always_holds
]

-- Lanes.Check.SearchSound
lanes_gate [
  Lanes.Check.search_violated,
  Lanes.Check.search_deadlock,
  Lanes.Check.search_witness,
  Lanes.Check.search_states_le,
  Lanes.Check.search_sound,
  Lanes.Check.search_sound_of_lawful,
  Lanes.Check.search_ok_spec_invariant,
  Lanes.Check.search_violated_spec,
  Lanes.Check.search_witness_spec,
  Lanes.Check.search_unreached,
  Lanes.Check.search_deadlock_free,
  Lanes.Check.search_reached,
  Lanes.Check.search_unreached_exists
]

-- Lanes.Check.DstSound
lanes_gate [
  Lanes.Check.shrinkTrace_sound,
  Lanes.Check.fuzzModel_failure_valid,
  Lanes.Check.fuzzModel_reached_sound,
  Lanes.Check.dstWithRole_sound_spec,
  Lanes.Check.dstWithRole_reached_spec,
  Lanes.Check.dstWithPolicy_sound_spec,
  Lanes.Check.dstWithPolicy_reached_spec
]

-- Lanes.Check.ServiceSound
lanes_gate [
  Lanes.Check.Service.invariant,
  Lanes.Check.Service.invariantAt,
  Lanes.Check.Service.invariantProgram,
  Lanes.Check.Service.Handler.preserves_of_cmd,
  Lanes.Check.Service.Routes.task_preserves,
  Lanes.Check.Service.Routes.program_preserves,
  Lanes.Check.Service.Routes.task_noCalls,
  Lanes.Check.Service.within,
  Lanes.Check.Service.tasks_le,
  Lanes.Check.Service.next_owed,
  Lanes.Check.Service.startable_iff,
  Lanes.Check.Service.eventSteps_fits,
  Lanes.Check.Service.tickSteps_iff,
  Lanes.Check.Service.Routes.serving_mint,
  Lanes.Check.Service.ofApp_invariant,
  Lanes.Check.Service.memInvariant,
  Lanes.Check.Service.distinct,
  Lanes.Check.Service.fresh_not_mem,
  Lanes.Check.Service.launch_ids
]

-- Lanes.Check.ServiceStoreSound
lanes_gate [
  Lanes.Check.Service.refines_store,
  Lanes.Check.Service.refines_storeAt,
  Lanes.Check.Service.invariant_of_store
]

-- Lanes.Check.ServiceTasksSound
lanes_gate [
  Lanes.Check.Service.Tasks.invariant,
  Lanes.Check.Service.Tasks.invariant_all
]

-- Lanes.Check.ServiceLiveSound
lanes_gate [
  Lanes.Check.Service.next_stepped,
  Lanes.Check.Service.Live.base_step,
  Lanes.Check.Service.Live.invariant_of_served,
  Lanes.Check.Service.Live.shown_forward,
  Lanes.Check.Service.Live.recorded,
  Lanes.Check.Service.run_of_not_wrote,
  Lanes.Check.Service.commit_store
]
