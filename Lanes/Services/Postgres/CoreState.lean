/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Lib.Pool
public import Lanes.Db.CallFlow
public import Lanes.Db.Store
public import Lanes.Db.Version
public import Lanes.Services.Postgres.Attempt
public import Lanes.Services.Postgres.Live
public import Lanes.Db.LiveCodec

/-! Pure pool-slice arithmetic (with soundness theorems) and schema DDL statement builders for the
typed `DbM` PostgreSQL driver (`Lanes/Services/Postgres/IO/Core.lean`). -/

@[expose] public section

namespace Lanes.Postgres

open Lanes.Db

/-- The outcome of a call that ended with no answer to deliver, as its caller is told it. -/
def unanswered {E α : Type} : Outcome Empty Empty → Outcome E α
  | .ok a => nomatch a
  | .aborted e => nomatch e
  | .failed why => .failed why
  | .unknown why => .unknown why

def isolationOf : Effect → Isolation
  | .read => .serializableReadOnly
  | .write => .serializable

/-- Single-target descriptor for `Database.address`. -/
inductive Database.Target where
  | address (bytes : ByteArray)
  | name (name : String)

def migrationsLock : Nat := 7406223

def createStatements (schema : Db.Sql.Schema) (sequences : List Sql.Sequence) : List Statement :=
  schema.flatMap Sql.create ++ sequences.map (·.create)

def resetStatements (schema : Db.Sql.Schema) (names : List String) (sequences : List Sql.Sequence) :
    List (String × List (Option String)) :=
  let drops := (schema.map fun t => (s!"DROP TABLE IF EXISTS {Sql.quote t.name} CASCADE", []))
    ++ sequences.map fun q => (s!"DROP SEQUENCE IF EXISTS {Sql.quote q.name}", [])
  let forget := names.map fun n => (s!"DELETE FROM {Sql.migrationsTable} WHERE name = $1", [some n])
  drops ++ [(Sql.migrationsCreate, [])] ++ forget

/-! ## Each core's slice of the pool -/

/-- The connections of core `index` of `cores`: what `max` leaves after the runner's
`runner_max`, split evenly, rounded down, the first `(max - runner_max) % cores` cores one more
each. -/
def coreSlice (max runner_max cores index : Nat) : Nat :=
  (max - runner_max) / cores + if index < (max - runner_max) % cores then 1 else 0

/-- Why the pool's `max` cannot be split between the runner's `runner_max` and `cores` HTTP
cores with at least one connection each, if it cannot. -/
def sliceProblem (max runner_max cores : Nat) : Option String :=
  if runner_max = 0 then some "runner_max is 0: the database's runner needs a connection"
  else if max < runner_max + cores then
    some s!"Pool.Config.max is {max}: the runner's {runner_max} and one for each of {cores} cores \
      need {runner_max + cores}; raise max or lower ServerConfig.cores"
  else none

/-- A pool's `max` raised, if it must be, to the runner's `runner_max` and one for each of `cores`. -/
def fitMax (max runner_max cores : Nat) : Nat := Nat.max max (runner_max + cores)

theorem sliceProblem_fitMax {runner_max : Nat} (max cores : Nat) (h : runner_max ≠ 0) :
    sliceProblem (fitMax max runner_max cores) runner_max cores = none := by
  have : ¬ Nat.max max (runner_max + cores) < runner_max + cores := by
    simp only [Nat.max_def]; split <;> omega
  simp [sliceProblem, fitMax, h, this]

/-- The pool of core `index` of `cores`: its slice of `max`, and its share of `waiting_max`. -/
def corePool (policy : Lanes.Pool.Config) (runner_max cores index : Nat) : Lanes.Pool.Config :=
  { max := coreSlice policy.max runner_max cores index
    waiting_max := Nat.max 1 (policy.waiting_max / cores) }

/-- The pool of the database's runner: `runner_max` connections, and all of `waiting_max`. -/
def runnerPool (policy : Lanes.Pool.Config) (runner_max : Nat) : Lanes.Pool.Config :=
  { max := runner_max, waiting_max := policy.waiting_max }

private theorem sum_slices (q r : Nat) : ∀ k : Nat,
    ((List.range k).map fun i => q + if i < r then 1 else 0).sum = k * q + min k r
  | 0 => by simp
  | k + 1 => by
    rw [List.range_succ, List.map_append, List.sum_append, sum_slices q r k]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.succ_mul]
    split <;> omega

/-- The runner's connections and every core's add up to the pool's `max`. -/
theorem slices_sum (max runner_max cores : Nat) (hcores : 0 < cores) (hrunner : runner_max ≤ max) :
    runner_max + ((List.range cores).map (coreSlice max runner_max cores)).sum = max := by
  have h := sum_slices ((max - runner_max) / cores) ((max - runner_max) % cores) cores
  unfold coreSlice
  rw [h, Nat.min_eq_right (Nat.le_of_lt (Nat.mod_lt _ hcores)), Nat.div_add_mod]
  omega

/-- A pool that `sliceProblem` passes gives every core a connection. -/
theorem coreSlice_pos {max runner_max cores : Nat} (hcores : 0 < cores)
    (h : sliceProblem max runner_max cores = none) (index : Nat) :
    0 < coreSlice max runner_max cores index := by
  simp only [sliceProblem] at h
  split at h
  · cases h
  split at h
  · cases h
  have : 1 ≤ (max - runner_max) / cores := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  simp only [coreSlice]; omega

end Lanes.Postgres
