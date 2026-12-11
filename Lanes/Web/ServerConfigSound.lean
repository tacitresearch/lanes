/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Web.ServerConfig

/-! Soundness of `ServerConfig.perCorePending_max` and `clampUInt32`. -/

@[expose] public section

namespace Lanes.Http

theorem ServerConfig.perCorePending_max_zero (config : ServerConfig) (cores : Nat)
    (h : config.gate.pending_max = 0) :
    config.perCorePending_max cores = 0 := by
  simp [ServerConfig.perCorePending_max, h]

theorem ServerConfig.perCorePending_max_le (config : ServerConfig) (cores : Nat) :
    config.perCorePending_max cores ≤ config.gate.pending_max := by
  unfold ServerConfig.perCorePending_max
  split
  · exact Nat.zero_le _
  · exact Nat.min_le_left _ _

theorem ServerConfig.perCorePending_max_pos (config : ServerConfig) (cores : Nat)
    (h : 0 < config.gate.pending_max) :
    0 < config.perCorePending_max cores := by
  unfold ServerConfig.perCorePending_max
  have hne : (config.gate.pending_max == 0) = false := by
    simp [Nat.ne_of_gt h]
  rw [hne]
  simp only [Bool.false_eq_true, ↓reduceIte]
  have h1 : 1 ≤ max (max 1 config.gateMinPerCore) (config.gate.pending_max / max 1 cores) :=
    Nat.le_trans (Nat.le_max_left 1 config.gateMinPerCore) (Nat.le_max_left _ _)
  omega

theorem clampUInt32_toNat (n : Nat) :
    (clampUInt32 n).toNat = min n 0xffffffff := by
  unfold clampUInt32
  have hlt : min n 0xffffffff < UInt32.size := by
    have : min n 0xffffffff ≤ 0xffffffff := Nat.min_le_right _ _
    have hsize : UInt32.size = 4294967296 := rfl
    omega
  simp [UInt32.toNat_ofNat', Nat.mod_eq_of_lt hlt]

theorem clampUInt32_le (n : Nat) :
    (clampUInt32 n).toNat ≤ n ∧ (clampUInt32 n).toNat ≤ 0xffffffff := by
  rw [clampUInt32_toNat]
  exact ⟨Nat.min_le_left _ _, Nat.min_le_right _ _⟩

end Lanes.Http
