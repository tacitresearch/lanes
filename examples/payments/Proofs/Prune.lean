/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Shop.Serve
import Proofs.Charged

/-! Every task the shop's pruner runs keeps every order with its charge. -/

namespace Shop

open Lanes Lanes.Db

/-- **Pruning keeps every order charged**: each transaction of `Serve.pruneTasks` keeps `ShopInv`,
whatever its cutoff. -/
theorem pruneTasks_keep (config : Config) :
    ∀ t ∈ Serve.pruneTasks config, ∀ cutoff_ms, (t.run cutoff_ms).Preserves ShopInv := by
  intro t ht cutoff_ms m db h
  simp only [Serve.pruneTasks, List.mem_singleton] at ht
  subst ht
  simp only [PruneTask.keys, Keys.pruneBeforeM, placed_ref, TableRef.wp_deleteWhereCount,
    ShopDb.placedRef_setMap]
  exact h

end Shop
