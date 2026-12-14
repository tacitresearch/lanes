import Lanes

/-! The guest list: `Guest` rows in `PotluckDb`, and the short texts they hold. -/

namespace Potluck

open Lanes Lanes.Db

/-- The most characters a name or a dish has. -/
def Short.max : Nat := 40

/-- A short text: one to `Short.max` characters. -/
def Short.Valid (s : String) : Prop :=
  s ≠ "" ∧ s.length ≤ Short.max
  deriving Decidable

/-- A short text, valid by its type: what the form's fields parse to and a guest's row holds. -/
abbrev Short := { s : String // Short.Valid s }

/-- Why a text is not a short one. -/
inductive ShortError where
  | empty
  | tooLong
  deriving DecidableEq, Repr

/-- The text, without the spaces around it, as a short text, or why it is not one. -/
def Short.parse (text : String) : Except ShortError Short :=
  let s := text.trimAscii.toString
  if hempty : s = "" then .error .empty
  else if hlen : s.length ≤ Short.max then .ok ⟨s, hempty, hlen⟩
  else .error .tooLong

/-- A guest, under their name, and the dish they bring: a row of the live table `guests`, which
`/_lanes/live` watches, so the page that lists it refreshes when it changes. -/
lanes_data structure Guest where
  name : Short
  dish : Short
  deriving DecidableEq, Repr, Hashable
  live table guests key name

/-- The application's database: its one table. -/
lanes_data schema PotluckDb where
  guests

end Potluck
