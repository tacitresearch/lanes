import Counter.Config
import Counter.Schema

/-!
# Counter domain

Pure `QueryM` / `TxnM` operations with typed domain aborts (`CounterError`), the commands the
store runs (`Cmd`, `cmdHandler`, `writes`), and the `Within` invariant, written once for the checks
(`within`). No IO, no HTTP/HTML, and no theorems.
-/

namespace Counter

open Lanes Lanes.Db Lanes.Db.DbM

/-- Why a command is refused. Each abort rolls its transaction back. -/
inductive CounterError where
  /-- An increment found the count `count`, not below `limit`. -/
  | atLimit (count : Int64) (limit : Limit)
  deriving DecidableEq, Repr

/-- The key of the one count the application keeps. `counts` is keyed, as every table is, so an
application grown from this one adds counts under names of its own. -/
def mainKey : String := "main"

/-- Read the count, `0` when none is stored yet. It cannot abort. -/
def readCount : QueryM CounterDb Empty Count :=
  return (← CounterDb.countsRef.get mainKey).getD { name := mainKey, value := 0 }

/-- Add one to the count while it is below `config.limit`; at the limit, abort with
`CounterError.atLimit`. -/
def increment (config : Config) : TxnM CounterDb CounterError Count := do
  let c ← liftQuery (readCount.mapError nofun)
  if c.value.toInt < (config.limit.val : Int) then
    let next : Count := { name := mainKey, value := c.value + 1 }
    CounterDb.countsRef.upsert_ next
    return next
  else
    DbM.abort (.atLimit c.value config.limit)

/-- What the application writes: the router's routes issue these, and the store runs them. -/
lanes_data inductive Cmd : Type → Type where
  | increment : Cmd Count
  deriving CmdKind

/-- Each command as the transaction the store runs. -/
def cmdHandler (config : Config) : CmdHandler CounterDb CounterError Cmd where
  run
    | .increment => increment config

/-- Everything the application writes with: its commands, and no worker or prune task. -/
def writes (config : Config) : App.Writes CounterDb CounterError Cmd where
  commands := cmdHandler config

/-- Every count in `CounterDb` is from zero to the limit. -/
def Within (config : Config) (db : CounterDb) : Prop :=
  db.counts.Every fun c => 0 ≤ c.value.toInt ∧ c.value.toInt ≤ (config.limit.val : Int)
  deriving Decidable

/-- `Within` as the model check and the counterexample search check it. -/
def within (config : Config) : Invariant CounterDb :=
  { name := "every count is within the limit", holds := Within config }

end Counter
