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

instance : DecidablePred ValidText := fun _ => inferInstanceAs (Decidable (_ ∧ _ ∧ _))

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

end Chat
