import Chat.Schema

/-! The queries that read the room's lines, the command that says one, and what holds of every line stored. -/

namespace Chat

open Lanes Lanes.Db Lanes.Db.DbM

/-- Lines the page shows: the latest `shown_max`. -/
def shown_max : Nat := 50

inductive ChatError where
  | idTaken (id : Int64) -- Guards against Int64 wrap-around at Int64.max.
  deriving DecidableEq, Repr

/-- The latest `shown_max` lines, oldest first. It cannot abort. -/
def recentLines : QueryM ChatDb Empty (List ChatLine) := do
  let rows ← ChatDb.linesRef.scanWhere .true_ lines.col.id.desc shown_max
  return rows.reverse

/-- Up to `limit` lines after the line `cursor`, oldest first. It cannot abort. -/
def linesAfter (cursor : Int64) (limit : Nat := shown_max) : QueryM ChatDb Empty (List ChatLine) :=
  ChatDb.linesRef.scanKeyset .true_ lines.col.id.asc
    (some (KeysetCursor.of1 lines.col.id cursor .asc)) (min limit shown_max)

def nextLineId : List ChatLine → Int64
  | last :: _ => last.id + 1
  | [] => 1

def sayLine (line : Line) : TxnM ChatDb ChatError ChatLine := do
  let latest ← ChatDb.linesRef.scanWhere .true_ lines.col.id.desc 1
  let nextId := nextLineId latest
  let row : ChatLine := { id := nextId, body := line.val }
  if ← ChatDb.linesRef.insert row then
    return row
  else
    DbM.abort (.idTaken nextId)

/-- What the room commits. -/
lanes_data inductive Cmd : Type → Type where
  | say (line : Line) : Cmd ChatLine
  deriving CmdKind

def cmdHandler : CmdHandler ChatDb ChatError Cmd where
  run
    | .say line => sayLine line

/-- Everything the room writes with: its commands, and no worker or prune task. -/
def writes : App.Writes ChatDb ChatError Cmd where
  commands := cmdHandler

/-- Every line stored is valid. -/
abbrev ValidDb (db : ChatDb) : Prop :=
  db.lines.Every fun l => ValidText l.body

def valid : Invariant ChatDb :=
  { name := "every stored line is at most line_max bytes, on one line, with no NUL byte"
    holds := ValidDb }

end Chat
