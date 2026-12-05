/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lanes.Semantics

/-!
The theorems of `Lanes/Db/ReadOnlySound.lean` as an application applies them, on the counter of
`LanesTests/Wp.lean` with its read as a query. Marking the read (`queries`) takes it out of the proof
that the handler keeps the invariant (`preserves`), as in `examples/counter/Proofs/Domain.lean`.
What the read answers is a `wp` statement that `txn_wp` rewrites through the embedding
(`read_within`), or one about the query's own run (`read_leaves`).

Built by `lake build`, not linked into the test executable.
-/

namespace LanesTests.ReadOnlyProofs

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

structure Config where
  limit : Nat := 1000

def counterName : String := "main"

def current : Query Count := do
  return (← counts.query.get [.text counterName]).getD { name := counterName, value := 0 }

def read : Query Int64 := do
  return (← current).value

def handler (config : Config) : Handler Request Int64 where
  txn
    | .increment => do
      let c ← current.txn
      if c.value.toInt.toNat < config.limit then
        let c := { c with value := Int64.ofNat (c.value.toInt.toNat + 1) }
        let _ ← counts.upsert c
        return c.value
      else return c.value
    | .read => read.txn

def queries (config : Config) : Queries (handler config)
  | .read => some ⟨read, fun _ => rfl⟩
  | .increment => none

def Count.Within (config : Config) (c : Count) : Prop :=
  0 ≤ c.value.toInt ∧ c.value.toInt ≤ config.limit

def Within (config : Config) (db : Db) : Prop :=
  counts.Every (Count.Within config) db

variable {config : Config} {db : Db}

theorem ofNat_within (hlimit : config.limit < 2 ^ 63) (name : String) {n : Nat}
    (h : n ≤ config.limit) : Count.Within config { name, value := Int64.ofNat n } := by
  simp only [Count.Within, Int64.toInt_ofNat_of_lt (by omega : n < 2 ^ 63)]
  omega

theorem preserves (hlimit : config.limit < 2 ^ 63) :
    Preserves (handler config) (Within config) :=
  Preserves.of_queries (queries config) fun _ q hq db hw => by
    cases q with
    | read => cases hq
    | increment =>
      txn_wp [handler, current]
      grind [Within, Count.Within, ofNat_within]

theorem read_within (hw : Within config db) :
    ((handler config).txn .read).wp (fun n db' => db' = db ∧ 0 ≤ n.toInt ∧ n.toInt ≤ config.limit) db := by
  txn_wp [handler, read, current]
  grind [Within, Count.Within]

theorem read_leaves (post : Db → Prop) (hpost : post db) :
    ((handler config).txn .read).wp (fun _ db' => post db') db :=
  (Query.wp_txn read _ db).mpr fun _ _ => hpost

end LanesTests.ReadOnlyProofs
