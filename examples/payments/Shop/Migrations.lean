import Shop.Schema

/-! The migrations that build `ShopDb`, run at start. Each is pinned, its tables written out:
a migration derived from the live schema would change what a database already migrated ran. -/

namespace Shop

open Lanes Lanes.Db Lanes.Db.Sql

/-- Day-1 `orders`. -/
def ordersV1 : Table :=
  { name := "orders"
    columns :=
      [ { name := "id", ty := .int }, { name := "amount", ty := .int }
      , { name := "status", ty := .text }, { name := "stripe_charge_id", ty := .text, nullable := true } ]
    key := 1 }

/-- Day-1 `charges`, the outbox: a `Jobs.JobRow` table. -/
def chargesV1 : Table :=
  { name := "charges"
    columns :=
      [ { name := "id", ty := .int }, { name := "key", ty := .text }, { name := "work", ty := .text }
      , { name := "due_ms", ty := .int }, { name := "status", ty := .int }
      , { name := "attempts", ty := .int }, { name := "lease", ty := .int }
      , { name := "every_ms", ty := .int }, { name := "note", ty := .text }
      , { name := "created_at_ms", ty := .int }, { name := "runs", ty := .int } ]
    key := 1
    indexes :=
      [ { name := "by_key", columns := [1], unique := true }
      , { name := "by_due", columns := [4, 3, 0] } ] }

/-- Day-1 `placed`, the customers' idempotency keys: an `IdempotencyKeys.Entry` table. -/
def placedV1 : Table :=
  { name := "placed"
    columns :=
      [ { name := "key", ty := .text }, { name := "request_hash", ty := .text }
      , { name := "answer", ty := .text }, { name := "created_at_ms", ty := .int } ]
    key := 1
    indexes := [ { name := "by_created", columns := [3] } ] }

/-- The shop's migrations: the first creates `lanes_ids` and its three tables. -/
def migrations : List Db.Migration :=
  [ Migration.ofOps "0001_initial"
      [ .createTable ordersV1, .createTable chargesV1, .createTable placedV1, .createSequence ] ]

end Shop
