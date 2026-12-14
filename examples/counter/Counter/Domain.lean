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

/-- The count `db` holds under `mainKey`, `0` when none is stored yet: what `readCount` reads. -/
def countOf (db : CounterDb) : Int64 := ((db.counts.get mainKey).map (·.value)).getD 0

/-- The count under `mainKey`, `0` when none is stored yet. It cannot abort. -/
def readCount : QueryM CounterDb Empty Count := do
  let value := ((← CounterDb.countsRef.get mainKey).map (·.value)).getD 0
  return { name := mainKey, value }

/-- Add one to the count while it is below `limit`; at the limit, abort with
`CounterError.atLimit`. -/
def increment (limit : Limit) : TxnM CounterDb CounterError Count := do
  let c ← readCount
  if c.value < limit then
    let next := { c with value := c.value + 1 }
    CounterDb.countsRef.upsert_ next
    return next
  else
    DbM.abort (.atLimit c.value limit)

/-- What the application writes: the router's routes issue these, and the store runs them. -/
lanes_data inductive Cmd : Type → Type where
  | increment : Cmd Count
  deriving CmdKind

/-- Each command as the transaction the store runs. -/
def cmdHandler (config : Config) : CmdHandler CounterDb CounterError Cmd where
  run
    | .increment => increment config.limit

/-- Everything the application writes with: its commands, and no worker or prune task. -/
def writes (config : Config) : App.Writes CounterDb CounterError Cmd where
  commands := cmdHandler config

/-- Every count in `CounterDb` is from zero to the limit. -/
def Within (limit : Limit) (db : CounterDb) : Prop :=
  db.counts.Every fun c => 0 ≤ c.value ∧ c.value ≤ limit
  deriving Decidable

/-- `Within` as the model check and the counterexample search check it. -/
def within (limit : Limit) : Invariant CounterDb :=
  { name := "every count is within the limit", holds := Within limit }

end Counter
