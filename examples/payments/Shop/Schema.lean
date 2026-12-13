/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lanes

/-! The shop's tables: its orders, the outbox of their charges, and the customers' idempotency keys. -/

namespace Shop

open Lanes Lanes.Db Lanes.Db.Jobs

abbrev IntentId := String

lanes_data structure Charge where
  order : Int64
  amount : Int64
  /-- When the order was placed, in milliseconds since the epoch. -/
  placed_ms : Int64
  deriving DecidableEq, Repr, Hashable, ToJson, FromJson

lanes_data inductive Status where
  | placed
  | paid
  | declined
  deriving DecidableEq, Repr, Hashable, Scalar, TagName

lanes_data structure Order where
  id : Int64
  amount : Int64
  status : Status
  stripeChargeId : Option String := none
  deriving DecidableEq, Repr, Hashable
  table orders key id

lanes_data schema ShopDb where
  orders
  charges : (Jobs.JobRow.tableCodec "charges")
  placed : (IdempotencyKeys.Entry.tableCodec "placed")

end Shop
