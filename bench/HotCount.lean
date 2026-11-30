/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lanes

/-! The bench's counters: a request adds one to a key's counter; `merged` adds a batch's at once. -/

open Lanes Lanes.Db

lanes_data structure Count where
  id : Int64
  value : Int64
  deriving DecidableEq, Repr, Hashable
  table benchCounts key id

def rows : Nat := 1100000
def rowSpacing : Nat := 1000

def migrations : List (String × String) :=
  [("0001_bench_counts.sql",
    s!"CREATE TABLE bench_counts (id bigint NOT NULL PRIMARY KEY, value bigint NOT NULL);
       INSERT INTO bench_counts SELECT n, 0 FROM generate_series(0, {rows} - 1) AS n;
       ANALYZE bench_counts;")]

structure Request where
  key : Nat
  deriving DecidableEq, Repr, Hashable

def rowOf (key : Nat) : Int64 := Int64.ofNat (rowSpacing * key)

def current (key : Nat) : Txn Count := do
  let id := rowOf key
  return (← benchCounts.get [.int id]).getD { id, value := 0 }

def add (key n : Nat) : Txn Int64 := do
  let c ← current key
  let v := c.value + Int64.ofNat n
  let _ ← benchCounts.upsert { id := rowOf key, value := v }
  return v

def handler : Handler Request Int64 where
  txn q := add q.key 1

def bumps (v : Int64) : Nat → List Int64
  | 0 => []
  | n + 1 => (v + 1) :: bumps (v + 1) n

def bumped (v : Int64) : Nat → Int64
  | 0 => v
  | n + 1 => bumped (v + 1) n

def mergedAdds (key n : Nat) : Txn (List Int64) := do
  let c ← current key
  let _ ← benchCounts.upsert { id := rowOf key, value := bumped c.value n }
  return bumps c.value n

/-- One `get` and one `upsert` for a batch of one key; any other batch in turn
(`bench/HotCountProofs.lean`). -/
def merged : List (Handler.Ctx handler.ids × Request) → Txn (List Int64)
  | [] => pure []
  | (c, q) :: rest =>
    if rest.all (·.2.key == q.key) then mergedAdds q.key (rest.length + 1)
    else ((c, q) :: rest).mapM fun (c, q) => handler.txnAt c q

def merge : HotRows.Merge handler := { merge := merged }
