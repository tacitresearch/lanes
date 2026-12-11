import Lanes

/-! The room's lines: their table, the queries that read them, the command that says one, and what holds of every line stored. -/

namespace Chat

open Lanes Lanes.Db Lanes.Db.DbM

lanes_data structure ChatLine where
  id : Int64
  body : String
  channel : String := "general"
  deriving DecidableEq, Repr, Hashable, ToJson, FromJson
  live table lines key id

lanes_data schema ChatDb where
  lines

/-- Day-1 schema of `lines` (before `channel` was added). -/
def linesV1 : Db.Sql.Table :=
  { name := "lines"
    columns :=
      [ { name := "id", ty := .int }
      , { name := "body", ty := .text } ]
    key := 1
    live := true }

/-- Day-2 migration adding `channel` defaulted to `"general"`. -/
def migration0002 : Db.Migration :=
  .addColumn "0002_add_channel" linesV1 { name := "channel", ty := .text } (.text "general")

def migrations : List Db.Migration :=
  [ Migration.ofOps "0001_initial" [ .createTable linesV1 ]
  , migration0002 ]

/-- Lines the page shows: the latest `shown_max`. -/
def shown_max : Nat := 50

/-- Bytes of a line. -/
def line_max : Nat := 500

/-- A valid line text: at most `line_max` bytes, with no line break or NUL byte. -/
def ValidText (s : String) : Prop :=
  s.utf8ByteSize ≤ line_max ∧ '\n' ∉ s.toList ∧ '\x00' ∉ s.toList

abbrev Line := { s : String // ValidText s }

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

def liveTables : List String := [lines.table.name]

def recentLines : QueryM ChatDb ChatError (List ChatLine) := do
  let rows ← ChatDb.linesRef.scanWhere .true_ lines.col.id.desc shown_max
  return rows.reverse

def linesAfter (cursor : Int64) (limit : Nat := shown_max) : QueryM ChatDb ChatError (List ChatLine) :=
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
def spec : App.Spec ChatDb ChatError Cmd where
  handler := cmdHandler

/-- Every line stored is valid. -/
abbrev ValidDb (db : ChatDb) : Prop :=
  db.lines.Every fun l => ValidText l.body

instance : DecidablePred ValidText := fun _ => inferInstanceAs (Decidable (_ ∧ _ ∧ _))

def valid : Invariant ChatDb :=
  { name := "every stored line is at most line_max bytes, on one line, with no NUL byte"
    holds := ValidDb }

end Chat
