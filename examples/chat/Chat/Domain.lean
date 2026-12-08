import Lanes

/-! The room's lines: their table, the queries that read them, the command that says one, and what holds of every line stored. -/

namespace Chat

open Lanes Lanes.Db Lanes.Db.DbM

lanes_data structure ChatLine where
  id : Int64
  body : String
  deriving DecidableEq, Repr, Hashable, ToJson, FromJson
  table lines key id

lanes_data schema ChatDb where
  lines : Rows lines

/-- Lines the page shows: the latest `shown_max`. -/
def shown_max : Nat := 50

/-- Bytes of a line. -/
def line_max : Nat := 500

abbrev Line := { s : String // s.utf8ByteSize ≤ line_max ∧ '\n' ∉ s.toList ∧ '\x00' ∉ s.toList }

def Line.parse (text : String) : Except (Nat × String) Line :=
  if hlen : text.utf8ByteSize ≤ line_max then
    if hnl : '\n' ∉ text.toList then
      if hnul : '\x00' ∉ text.toList then
        if text.isEmpty then .error (400, "a line is not empty\n")
        else .ok ⟨text, ⟨hlen, hnl, hnul⟩⟩
      else .error (400, "a line must not contain NUL bytes\n")
    else .error (400, "a line must be on one line\n")
  else .error (413, s!"a line is at most {line_max} bytes\n")

inductive ChatError where
  | idTaken (id : Int64) -- Guards against Int64 wrap-around at Int64.max.
  deriving DecidableEq, Repr

abbrev ChatQuery := QueryM ChatDb ChatError
abbrev ChatTxn := TxnM ChatDb ChatError

def liveTables : List String := [lines.table.name]

def recentLines : ChatQuery (List ChatLine) := do
  let rows ← ChatDb.linesRef.scanWhere .true_ lines.col.id.desc shown_max
  return rows.reverse

def linesAfter (cursor : Int64) (limit : Nat := shown_max) : ChatQuery (List ChatLine) :=
  ChatDb.linesRef.scanKeyset .true_ lines.col.id.asc
    (some (KeysetCursor.of1 lines.col.id cursor .asc)) (min limit shown_max)

def nextLineId : List ChatLine → Int64
  | last :: _ => last.id + 1
  | [] => 1

def sayLine (line : Line) : ChatTxn ChatLine := do
  let latest ← ChatDb.linesRef.scanWhere .true_ lines.col.id.desc 1
  let nextId := nextLineId latest
  let row : ChatLine := { id := nextId, body := line.val }
  if ← ChatDb.linesRef.insert row then
    return row
  else
    DbM.abort (.idTaken nextId)

/-- What the room commits. -/
inductive ChatCmd : Type → Type where
  | say (line : Line) : ChatCmd ChatLine

def cmdHandler : CmdHandler ChatDb ChatError ChatCmd where
  run
    | .say line => sayLine line

def ChatCmd.kind {α : Type} : ChatCmd α → String
  | .say _ => "say"

/-- The line is at most `line_max` bytes, with no line break or NUL byte. -/
def ValidLine (l : ChatLine) : Prop :=
  l.body.utf8ByteSize ≤ line_max ∧ '\n' ∉ l.body.toList ∧ '\x00' ∉ l.body.toList

/-- Every line stored is valid. -/
def ValidDb (db : ChatDb) : Prop :=
  ∀ k l, db.lines.get k = some l → ValidLine l

end Chat
