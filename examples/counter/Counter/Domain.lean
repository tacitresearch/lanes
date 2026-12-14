import Counter.Schema

/-!
# Counter domain

Pure `QueryM` / `TxnM` operations with typed domain aborts (`CounterError`), the commands the
store runs (`Cmd`, `cmdHandler`, `writes`), and the `Within` invariant, written once for the checks
(`within`). No IO, no HTTP/HTML, and no theorems.
-/

namespace Counter

open Lanes Lanes.Db Lanes.Db.DbM

inductive CounterError where
  | outOfBounds (current : Int64) (limit : Int64)
  deriving DecidableEq, Repr

structure Config where
  limit : Int64 := 1000

/-- The key of the one count the application keeps. -/
def mainKey : String := "main"

/-- Read the counter row, defaulting to `0` when absent. It cannot abort. -/
def readCount : QueryM CounterDb Empty Count := do
  match ← CounterDb.countsRef.get mainKey with
  | some c => return c
  | none => return { name := mainKey, value := 0 }

/-- Increment the counter while strictly below `config.limit`; otherwise abort cleanly with
`CounterError.outOfBounds` (rolling back the transaction). -/
def increment (config : Config) : TxnM CounterDb CounterError Count := do
  let c ← liftQuery (readCount.mapError nofun)
  if c.value < config.limit then
    let next : Count := { name := mainKey, value := c.value + 1 }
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
    | .increment => increment config

/-- Everything the application writes with: its commands, and no worker or prune task. -/
def writes (config : Config) : App.Writes CounterDb CounterError Cmd where
  commands := cmdHandler config

/-- Every count in `CounterDb` is between zero and the limit. -/
def Within (config : Config) (db : CounterDb) : Prop :=
  db.counts.Every fun c => 0 ≤ c.value.toInt ∧ c.value.toInt ≤ config.limit.toInt
  deriving Decidable

def within (config : Config) : Invariant CounterDb :=
  { name := "every count is within the limit", holds := Within config }

end Counter
