import Lanes

/-! The room's table of lines, and what a valid line is. -/

namespace Chat

open Lanes Lanes.Db

lanes_data structure ChatLine where
  id : Int64
  body : String
  channel : String := "general"
  deriving DecidableEq, Repr, Hashable
  live table lines key id

lanes_data schema ChatDb where
  lines

/-- Bytes of a line. -/
def line_max : Nat := 500

/-- A valid line text: at most `line_max` bytes, with no line break or NUL byte. -/
def ValidText (s : String) : Prop :=
  s.utf8ByteSize ≤ line_max ∧ '\n' ∉ s.toList ∧ '\x00' ∉ s.toList

-- `deriving Decidable` refuses this definition: its `∉ s.toList` clauses reach `String.toList`,
-- which the deriving handler takes for noncomputable.
instance : DecidablePred ValidText := fun _ => inferInstanceAs (Decidable (_ ∧ _ ∧ _))

abbrev Line := { s : String // ValidText s }

/-- Why a text is not a line. -/
inductive LineError where
  | empty
  | tooLong
  | twoLines
  | nul
  deriving DecidableEq, Repr

def Line.parse (text : String) : Except LineError Line :=
  if hlen : text.utf8ByteSize ≤ line_max then
    if hnl : '\n' ∉ text.toList then
      if hnul : '\x00' ∉ text.toList then
        if text.isEmpty then .error .empty
        else .ok ⟨text, ⟨hlen, hnl, hnul⟩⟩
      else .error .nul
    else .error .twoLines
  else .error .tooLong

end Chat
