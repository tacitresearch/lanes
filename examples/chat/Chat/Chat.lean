import Lanes

/-! # A chat room: each line said is staged under its call's order and numbered once committed (`Db.Sequenced`), and the room's page shows the last `shown_max` on a live route (`docs/LIVE.md`) -/

namespace Chat

open Lanes Lanes.Db

lanes_data structure ChatLine where
  id : Int64
  body : String
  deriving DecidableEq, Repr, Hashable
  table lines key id

def messages : Sequenced ChatLine := { base := lines, retain_max := 1000 }

/-- Lines the page shows: the last ones numbered. -/
def shown_max : Nat := 50

/-- Bytes of a line. -/
def line_max : Nat := 500

/-- A line said: at most `line_max` bytes, with no line break. -/
abbrev Line := { s : String // s.utf8ByteSize ≤ line_max ∧ '\n' ∉ s.toList }

inductive Request where
  | say (line : Line)
  /-- The page's live route: the last `shown_max` lines numbered. -/
  | recent
  deriving DecidableEq

inductive Answer where
  | taken
  | lines (shown : List (Numbered ChatLine))
  deriving DecidableEq, Repr

def recentScan : Scan := { table := messages.numberedTable, order := .desc, limit := shown_max }

def recentQ : Query Answer := (fun ns => .lines ns.reverse) <$> messages.numbered.query.scan recentScan

def handler : Handler Request Answer where
  ids := 1
  txnAt c
    | .say line => do messages.insert c { id := c.id 0, body := line.val }; return .taken
    | .recent => recentQ.txn

def program : Program Request Answer :=
  { schema := messages.tables, handler
    queries := fun | .recent => some ⟨recentQ, fun _ => rfl⟩ | .say _ => none
    kind := fun | .say _ => "say" | .recent => "recent"
    ordered := fun | .say _ => true | .recent => false
    live := fun | .recent => true | .say _ => false
    liveTables := [messages.numberedTable.name] }

end Chat
