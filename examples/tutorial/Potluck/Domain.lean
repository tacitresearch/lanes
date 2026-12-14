import Potluck.Config
import Potluck.Schema

/-!
# Potluck domain

Pure `QueryM` / `TxnM` operations with typed domain aborts (`PotluckError`), the commands the
store runs (`Cmd`, `cmdHandler`, `writes`), and the `Seated` invariant, written once for the checks
(`seated`). No IO, no HTTP/HTML, and no theorems.
-/

namespace Potluck

open Lanes Lanes.Db Lanes.Db.DbM

/-- Why a command is refused. Each abort rolls its transaction back. -/
inductive PotluckError where
  /-- Every one of the `seats` is taken. -/
  | full (seats : Seats)
  deriving DecidableEq, Repr

/-- The guests, by name: at most `config.seats` of them, which is all of them. It cannot abort. -/
def guestList (config : Config) : QueryM PotluckDb Empty (List Guest) :=
  PotluckDb.guestsRef.scanWhere .true_ guests.col.name.asc config.seats.val

/-- Sign `guest` up while a seat is free, and answer the row stored; signing up again under a name
changes its dish. When every seat is taken, abort with `PotluckError.full`. -/
def signUp (config : Config) (guest : Guest) : TxnM PotluckDb PotluckError Guest := do
  if (← PotluckDb.guestsRef.countWhere .true_) < config.seats.val then
    PotluckDb.guestsRef.upsert_ guest
    return guest
  else
    DbM.abort (.full config.seats)

/-- What the application writes: the router's routes issue these, and the store runs them. -/
lanes_data inductive Cmd : Type → Type where
  | signUp (guest : Guest) : Cmd Guest
  deriving CmdKind

/-- Each command as the transaction the store runs. -/
def cmdHandler (config : Config) : CmdHandler PotluckDb PotluckError Cmd where
  run
    | .signUp guest => signUp config guest

/-- Everything the application writes with: its commands, and no worker or prune task. -/
def writes (config : Config) : App.Writes PotluckDb PotluckError Cmd where
  commands := cmdHandler config

/-- Never more guests than seats. -/
def Seated (config : Config) (db : PotluckDb) : Prop :=
  db.guests.size ≤ config.seats.val
  deriving Decidable

/-- `Seated` as the model check and the counterexample search check it. -/
def seated (config : Config) : Invariant PotluckDb :=
  { name := "never more guests than seats", holds := Seated config }

end Potluck
