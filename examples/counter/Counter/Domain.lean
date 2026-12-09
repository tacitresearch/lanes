import Lanes

/-!
# Counter domain

Typed schema (`lanes_data schema`), append-only migrations (`Migration.ofOps`), pure `QueryM` /
`TxnM` operations with typed domain aborts (`CounterError`), the commands the store runs (`Cmd`,
`cmdHandler`, `spec`), and the `Within` invariant, written once for the checks (`within`).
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
  counts : Rows counts

/-- Append-only database migrations; add new `0002_...` entries for schema changes rather than
editing earlier ones so existing databases keep their recorded migration checksums. -/
def migrations : List Migration :=
  [ Migration.ofOps "0001_initial"
      [ .createTable
          { name := "counts", key := 1
            columns := [{ name := "name", ty := .text }, { name := "value", ty := .int }] } ] ]

inductive CounterError where
  | outOfBounds (current : Int64) (limit : Int64)
  deriving DecidableEq, Repr

structure Config where
  limit : Int64 := 1000

/-- Read the counter row, defaulting to `0` when absent. -/
def readCount : QueryM CounterDb CounterError Count := do
  match ← CounterDb.countsRef.get "main" with
  | some c => return c
  | none => return { name := "main", value := 0 }

/-- Increment the counter while strictly below `config.limit`; otherwise abort cleanly with
`CounterError.outOfBounds` (rolling back the transaction). -/
def incrementTxn (config : Config) : TxnM CounterDb CounterError Count := do
  let c ← readCount
  if c.value < config.limit then
    let next : Count := { name := "main", value := c.value + 1 }
    CounterDb.countsRef.upsert_ next
    return next
  else
    DbM.abort (.outOfBounds c.value config.limit)

/-- What the application writes: the router's routes issue these, and the store runs them. -/
lanes_data inductive Cmd : Type → Type where
  | increment : Cmd Count
  deriving CmdKind

def cmdHandler (config : Config) : CmdHandler CounterDb CounterError Cmd where
  run
    | .increment => incrementTxn config

/-- Everything the application writes with: its commands, and no worker or prune task. -/
def spec (config : Config) : App.Spec CounterDb CounterError Cmd where
  handler := cmdHandler config

/-- Every count in `CounterDb` is between zero and the limit. -/
abbrev Within (config : Config) (db : CounterDb) : Prop :=
  db.counts.Every fun c => 0 ≤ c.value.toInt ∧ c.value.toInt ≤ config.limit.toInt

def within (config : Config) : Invariant CounterDb :=
  { name := "every count is within the limit", holds := Within config }

end Counter
