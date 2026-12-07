import Lanes

/-!
# Counter domain

Typed schema (`lanes_data schema`), pure `QueryME` / `TxnME` operations with typed domain aborts
(`CounterError`), the commands the store runs (`Cmd`, `cmdHandler`), and the `Within` invariant.
Pure: no IO, no HTTP/HTML, and no theorems.
-/

namespace Counter

open Lanes Lanes.Db Lanes.Db.DbM

lanes_data structure Count where
  name : String
  value : Int64
  deriving DecidableEq, Repr, Hashable, ToJson, FromJson
  table counts key name

lanes_data schema CounterDb where
  counts : String => Count := counts

inductive CounterError where
  | outOfBounds (current : Int64) (limit : Nat)
  deriving DecidableEq, Repr

structure Config where
  limit : Nat := 1000
  limit_lt : limit < 2 ^ 63 := by decide

abbrev CounterQuery := QueryME CounterDb CounterError
abbrev CounterTxn := TxnME CounterDb CounterError

def counterName : String := "main"

/-- Schema-generated PostgreSQL initial migration (`CounterDb.postgresDdl`). -/
def postgresMigrations : List (String × String) :=
  [("0001_schema.sql", CounterDb.postgresDdl)]

/-- Schema-generated SQLite initial migration (`CounterDb.sqliteDdl`). -/
def sqliteMigrations : List (String × String) :=
  [("0001_schema.sql", CounterDb.sqliteDdl)]

/-- Tables watched by live queries and announced on commit. -/
def liveTables : List String := [counts.table.name]

/-- Read the counter row, defaulting to `0` when absent. -/
def readCount : CounterQuery Count := do
  return (← CounterDb.countsRef.get counterName).getD { name := counterName, value := 0 }

/-- Increment the counter while strictly below `config.limit`; otherwise abort cleanly with
`CounterError.outOfBounds` (rolling back the transaction). -/
def incrementTxn (config : Config) : CounterTxn Count := do
  let c ← DbM.liftQuery readCount
  if c.value.toInt.toNat < config.limit then
    let next : Count := { name := counterName, value := Int64.ofNat (c.value.toInt.toNat + 1) }
    let _ ← CounterDb.countsRef.upsert next
    return next
  else
    DbM.abort (.outOfBounds c.value config.limit)

/-- What the application writes: the router's routes issue these, and the store runs them. -/
inductive Cmd : Type → Type where
  | increment : Cmd Count

def Cmd.kind : ∀ {R : Type}, Cmd R → String
  | _, .increment => "increment"

def cmdHandler (config : Config) : CmdHandlerE CounterDb CounterError Cmd where
  run
    | .increment => incrementTxn config

/-- A count is between zero and the limit. -/
def Count.Within (config : Config) (c : Count) : Prop :=
  0 ≤ c.value.toInt ∧ c.value.toInt ≤ config.limit

instance (config : Config) : DecidablePred (Count.Within config) :=
  fun _ => inferInstanceAs (Decidable (_ ∧ _))

/-- Every count in `CounterDb` is between zero and the limit. -/
def Within (config : Config) (db : CounterDb) : Prop :=
  ∀ k c, db.counts.get k = some c → Count.Within config c

instance (config : Config) : DecidablePred (Within config) := fun db =>
  decidable_of_iff (∀ kv ∈ db.counts.entries, Count.Within config kv.2) <| by
    constructor
    · intro h k c hg
      exact h (k, c) ((TableMap.get_some_iff_mem db.counts k c).mp hg)
    · intro h kv hmem
      exact h kv.1 kv.2 ((TableMap.get_some_iff_mem db.counts kv.1 kv.2).mpr hmem)

end Counter
