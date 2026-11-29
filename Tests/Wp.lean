/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lanes.Semantics

/-!
The weakest precondition of `Lanes/Db/Wp.lean`, measured on the counter. The table, the
configuration and the handler are those of `examples/counter/Counter/Counter.lean`, and the three
results are those of `examples/counter/Counter/Proofs.lean`, which proves them by inversion on
`Txn.run`: `current_within`, `upsert_within` and `preserves`. Here each is a `wp` statement
that `txn_wp` rewrites to a goal about rows and `grind` closes.

`sweep` and `rewrite` pin the rest of the lemma set: every operation, typed and untyped, an
abort, and a `match` on what a scan answered, which is split by hand.

Built by `lake build`, not linked into the test executable.
-/

namespace Tests.Wp

open Lanes Lanes.Db

lanes_data structure Count where
  name : String
  value : Int64
  deriving DecidableEq, Repr, Hashable
  table counts key name

inductive Request where
  | increment
  | read
  deriving DecidableEq, Repr, Hashable

structure Response where
  value : Int64
  applied : Bool
  deriving DecidableEq, Repr, Hashable

structure Config where
  limit : Nat := 1000

def counterName : String := "main"

def current : Txn Count := do
  return (← counts.get [.text counterName]).getD { name := counterName, value := 0 }

def handler (config : Config) : Handler Request Response where
  txn
    | .increment => do
      let c ← current
      if c.value.toInt.toNat < config.limit then
        let c := { c with value := Int64.ofNat (c.value.toInt.toNat + 1) }
        let _ ← counts.upsert c
        return ⟨c.value, true⟩
      else return ⟨c.value, false⟩
    | .read => do return ⟨(← current).value, true⟩

/-- A count is between zero and the limit. -/
def Count.Within (config : Config) (c : Count) : Prop :=
  0 ≤ c.value.toInt ∧ c.value.toInt ≤ config.limit

/-- Every count of the table is between zero and the limit. -/
def Within (config : Config) (db : Db) : Prop :=
  counts.Every (Count.Within config) db

variable {config : Config} {db : Db}

theorem ofNat_within (hlimit : config.limit < 2 ^ 63) (name : String) {n : Nat}
    (h : n ≤ config.limit) : Count.Within config { name, value := Int64.ofNat n } := by
  simp only [Count.Within, Int64.toInt_ofNat_of_lt (by omega : n < 2 ^ 63)]
  omega

/-! ## The counter's three results -/

theorem current_within (hw : Within config db) :
    current.wp (fun c db' => db' = db ∧ c.Within config) db := by
  txn_wp [current]
  grind [Within, Count.Within]

theorem upsert_within (hw : Within config db) {c : Count} (hc : c.Within config) :
    (counts.upsert c).wp (fun _ db' => Within config db') db := by
  txn_wp
  grind [Within]

theorem preserves (hlimit : config.limit < 2 ^ 63) :
    Preserves (handler config) (Within config) :=
  Preserves.of_wp fun _ q db hw => by
    cases q <;> txn_wp [handler, current] <;> grind [Within, Count.Within, ofNat_within]

/-! ## Every operation -/

def byValue : Index := { name := "by_value", columns := [1] }

def sweep (c : Count) : Txn Nat := do
  let found ← counts.scan { table := counts.table, limit := 10 }
  let same ← counts.lookup byValue [.int c.value] 1
  if found.length < same.length then Txn.abort "more counts of one value than counts"
  let _ ← counts.insert c
  let _ ← counts.update c
  let _ ← counts.delete [.text c.name]
  let row ← Txn.get counts.table [.text c.name]
  let rows ← Txn.scan { table := counts.table, limit := 10 }
  let alike ← Txn.lookup counts.table byValue [.int c.value] 1
  let _ ← Txn.insert counts.table (counts.toRow c)
  let _ ← Txn.update counts.table (counts.toRow c)
  let _ ← Txn.upsert counts.table (counts.toRow c)
  let _ ← Txn.delete counts.table [.text c.name]
  return found.length + rows.length + alike.length + row.toList.length

theorem sweep_within (hw : Within config db) {c : Count} (hc : c.Within config) :
    (sweep c).wp (fun _ db' => Within config db') db := by
  txn_wp [sweep]
  grind [Within]

/-- Write the first count of the table back. -/
def rewrite : Txn Bool := do
  match ← counts.scan { table := counts.table, limit := 1 } with
  | c :: _ => counts.upsert c
  | [] => return false

theorem rewrite_within (hw : Within config db) :
    rewrite.wp (fun _ db' => Within config db') db := by
  txn_wp [rewrite]
  intro _ found hfound
  have hfound := TableOf.Every.scan counts hw hfound
  cases found <;> txn_wp <;> grind [Within]

end Tests.Wp
