import Chat.Config
import Chat.Schema

/-! The queries that read the room's lines, the command that says one, and what holds of the lines
stored. No IO, no HTTP or HTML, and no theorems. -/

namespace Chat

open Lanes Lanes.Db Lanes.Db.DbM

/-- Lines the page shows: the latest `shown_max`. -/
def shown_max : Nat := 50

/-- Why the room does not say a line. -/
inductive ChatError where
  /-- Every id is taken: the latest line has the greatest `Int64`, and an id past it would wrap
  around to a negative one. -/
  | full
  deriving DecidableEq, Repr

/-- The latest `shown_max` lines, oldest first. It cannot abort. -/
def recentLines : QueryM ChatDb Empty (List ChatLine) := do
  let rows ← ChatDb.linesRef.scanWhere .true_ lines.col.id.desc shown_max
  return rows.reverse

/-- The id after the latest line's, or `1` in an empty room; `none` when the latest line has the
greatest `Int64`. -/
def nextLineId : Option ChatLine → Option LineId
  | none => some ⟨1, by decide⟩
  | some last =>
    if h : last.id.val < Int64.maxValue then
      some ⟨last.id.val + 1, by
        have hpos := Int64.lt_iff_toInt_lt.mp last.id.property
        rw [Int64.lt_iff_toInt_lt, Int64.toInt_add_one_of_lt h]
        simp only [Int64.toInt_zero] at hpos ⊢
        omega⟩
    else none

/-- Say `line`: store it under the id after the latest line's, deleting the oldest line first when
the room holds `config.kept`, and answer the row stored. Aborts with `full` when no id is left. -/
def sayLine (config : Config) (line : Line) : TxnM ChatDb ChatError ChatLine := do
  let latest ← ChatDb.linesRef.scanWhere .true_ lines.col.id.desc 1
  let some id := nextLineId latest.head? | DbM.abort .full
  if config.kept.val ≤ (← ChatDb.linesRef.countWhere .true_) then
    if let oldest :: _ ← ChatDb.linesRef.scanWhere .true_ lines.col.id.asc 1 then
      ChatDb.linesRef.delete_ oldest.id
  let row : ChatLine := { id, body := line.val }
  ChatDb.linesRef.upsert_ row
  return row

/-- What the room commits. -/
lanes_data inductive Cmd : Type → Type where
  | say (line : Line) : Cmd ChatLine
  deriving CmdKind

/-- The room's commands as the store runs them. -/
def cmdHandler (config : Config) : CmdHandler ChatDb ChatError Cmd where
  run
    | .say line => sayLine config line

/-- Everything the room writes with: its commands, and no worker or prune task (`say` keeps the
room within `config.kept` lines itself). -/
def writes (config : Config) : App.Writes ChatDb ChatError Cmd where
  commands := cmdHandler config

/-- Every stored line is valid text under its own id, and the room holds at most `config.kept`. -/
def Valid (config : Config) (db : ChatDb) : Prop :=
  db.lines.Every (fun l => ValidText l.body) ∧ db.lines.EveryEntry (fun id l => l.id = id)
    ∧ db.lines.size ≤ config.kept.val
  deriving Decidable

/-- `Valid`, named for the checks. -/
def valid (config : Config) : Invariant ChatDb :=
  { name := "every stored line is valid text under its own id, and the room holds at most kept"
    holds := Valid config }

end Chat
