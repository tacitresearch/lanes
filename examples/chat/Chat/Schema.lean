import Lanes

/-! The room's table of lines, and what a valid line is. -/

namespace Chat

open Lanes Lanes.Db

/-- A line's id: above zero. The room numbers its lines from 1 in the order they are said, so the
latest line has the greatest id. -/
abbrev LineId := { i : Int64 // 0 < i }

/-- The id `i` names, if it is above zero. -/
def LineId.of? (i : Int64) : Option LineId := if h : 0 < i then some ⟨i, h⟩ else none

/-- The channel a line is said in. The room has one: the column came with migration `0002`, which
shows how a column is added to a table that already holds rows (`Chat.Migrations`). -/
lanes_data inductive Channel where
  | general
  deriving DecidableEq, Repr, Hashable, Scalar

/-- A line said in the room, under its id. -/
lanes_data structure ChatLine where
  id : LineId
  body : String
  channel : Channel := .general
  deriving DecidableEq, Repr, Hashable
  live table lines key id

lanes_data schema ChatDb where
  lines

/-- The most bytes a line may have. -/
def line_max : Nat := 500

/-- A valid line text: not empty, at most `line_max` bytes, with no line break or NUL byte. -/
def ValidText (s : String) : Prop :=
  s ≠ "" ∧ s.utf8ByteSize ≤ line_max ∧ s.contains '\n' = false ∧ s.contains '\x00' = false
  deriving Decidable

/-- A line's text, valid by its type: what the form's field parses to and the command says. -/
abbrev Line := { s : String // ValidText s }

/-- Why a text is not a line. -/
inductive LineError where
  | empty
  | tooLong
  | twoLines
  | nul
  deriving DecidableEq, Repr

/-- The text as a line, or the first reason it is not one. -/
def Line.parse (text : String) : Except LineError Line :=
  if hempty : text = "" then .error .empty
  else if hlen : text.utf8ByteSize ≤ line_max then
    if hnl : text.contains '\n' = false then
      if hnul : text.contains '\x00' = false then .ok ⟨text, hempty, hlen, hnl, hnul⟩
      else .error .nul
    else .error .twoLines
  else .error .tooLong

end Chat
