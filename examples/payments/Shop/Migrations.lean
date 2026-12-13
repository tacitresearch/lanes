/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Shop.Schema

/-! The migrations that build `ShopDb`, run at start. -/

namespace Shop

open Lanes Lanes.Db

/-- Pinned Day-1 migration creating `lanes_ids` and the `orders`, `charges`, and `placed` tables. -/
def migrations : List Db.Migration :=
  [Db.Migration.ofSchema "0001_initial" ShopDb.schema [.createSequence]]

end Shop
