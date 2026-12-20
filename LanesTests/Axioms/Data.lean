/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lanes.Proofs

/-! The axiom gate (see `LanesTests/Axioms.lean`) for the theorems of `Lanes/Data/`. -/

-- Lanes.Data.Secret
lanes_gate [Lanes.Secret.toString_eq]

-- Lanes.Data.Mem.Breaker
lanes_gate [Lanes.Mem.Breaker.preserves_bounded]

-- Lanes.Data.Mem.BreakerSound
lanes_gate [
  Lanes.Mem.Breaker.allow_blocked,
  Lanes.Mem.Breaker.allow_ready,
  Lanes.Mem.Breaker.allow_trying,
  Lanes.Mem.Breaker.report_opens,
  Lanes.Mem.Breaker.report_counts,
  Lanes.Mem.Breaker.report_answered,
  Lanes.Mem.Breaker.report_stale
]

-- Lanes.Data.Mem.Cache
lanes_gate [Lanes.Mem.Cache.preserves_bounded]

-- Lanes.Data.Mem.CacheSound
lanes_gate [
  Lanes.Mem.Cache.get_fresh,
  Lanes.Mem.Cache.get_put,
  Lanes.Mem.Cache.get_erase
]

-- Lanes.Data.TimeSound
lanes_gate [
  Lanes.TimeSound.instant_scalar_roundtrip,
  Lanes.TimeSound.duration_scalar_roundtrip,
  Lanes.TimeSound.instant_int64Scalar_inj,
  Lanes.TimeSound.duration_int64Scalar_inj,
  Lanes.TimeSound.instant_value_compare,
  Lanes.TimeSound.duration_value_compare,
  Lanes.TimeSound.instant_json_roundtrip,
  Lanes.TimeSound.duration_json_roundtrip,
  Lanes.TimeSound.instant_json_plain,
  Lanes.TimeSound.duration_json_plain,
  Lanes.TimeSound.instant_add_toInt,
  Lanes.TimeSound.instant_sub_toInt,
  Lanes.TimeSound.instant_diff_toInt,
  Lanes.TimeSound.instant_le_add_of_nonneg,
  Lanes.TimeSound.instant_lt_add_of_pos,
  Lanes.TimeSound.instant_checkedAdd_eq_some_iff,
  Lanes.TimeSound.instant_checkedAdd_isSome_iff,
  Lanes.TimeSound.instant_checkedAdd_toInt,
  Lanes.TimeSound.instant_checkedAdd_none_of_overflow,
  Lanes.TimeSound.instant_checkedSub_eq_some_iff,
  Lanes.TimeSound.instant_checkedSub_isSome_iff,
  Lanes.TimeSound.instant_checkedSub_toInt,
  Lanes.TimeSound.instant_checkedDiff_eq_some_iff,
  Lanes.TimeSound.instant_checkedDiff_isSome_iff,
  Lanes.TimeSound.instant_checkedDiff_toInt,
  Lanes.TimeSound.duration_checkedAdd_eq_some_iff,
  Lanes.TimeSound.duration_checkedAdd_isSome_iff,
  Lanes.TimeSound.duration_checkedAdd_toInt,
  Lanes.TimeSound.duration_checkedSub_eq_some_iff,
  Lanes.TimeSound.duration_checkedSub_isSome_iff,
  Lanes.TimeSound.duration_checkedSub_toInt,
  Lanes.TimeSound.duration_checkedScale_eq_some_iff,
  Lanes.TimeSound.duration_checkedScale_isSome_iff,
  Lanes.TimeSound.duration_checkedScale_toInt,
  Lanes.TimeSound.duration_checkedNeg_eq_some_iff,
  Lanes.TimeSound.duration_checkedNeg_isSome_iff,
  Lanes.TimeSound.duration_checkedNeg_toInt,
  Lanes.TimeSound.instant_saturatingAdd_eq_add_of_bounds,
  Lanes.TimeSound.instant_saturatingAdd_ge_of_nonneg,
  Lanes.TimeSound.instant_saturatingAdd_le_of_nonpos,
  Lanes.TimeSound.instant_saturatingSub_le_of_nonneg,
  Lanes.TimeSound.duration_saturatingAdd_eq_add_of_bounds,
  Lanes.TimeSound.duration_saturatingAdd_ge_of_nonneg,
  Lanes.TimeSound.instant_ofNatMs_toNatMs,
  Lanes.TimeSound.duration_ofNatMs_toNatMs,
  Lanes.TimeSound.instant_toNatMs_ofNatMs,
  Lanes.TimeSound.duration_toNatMs_ofNatMs,
  Lanes.TimeSound.dbM_now_sound
]
