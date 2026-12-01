import Lanes

/-! # A chat room: each line said is staged under its call's order and numbered once committed (`Db.Sequenced`), and the room's page shows the last `shown_max` on a live route (`docs/LIVE.md`) -/

namespace Chat

open Lanes Lanes.Db

def lines : TableOf (Int64 × String) where
  table := { name := "lines", key := 1, columns := [{ name := "id", ty := .int }, { name := "body", ty := .text }] }
  toRow p := [.int p.1, .text p.2]
  ofRow | [.int i, .text b] => some (i, b) | _ => none
  ofRow_toRow _ := rfl

def messages : Sequenced (Int64 × String) := { base := lines, retain_max := 1000 }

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
  /-- Number at most `limit` lines said, for the sequencer. -/
  | number (limit : Nat)
  deriving DecidableEq

inductive Answer where
  | taken
  | lines (shown : List (Numbered (Int64 × String)))
  | numbered (count : Nat)
  deriving DecidableEq, Repr

def recentScan : Scan := { table := messages.numberedTable, order := .desc, limit := shown_max }

def recentQ : Query Answer := (fun ns => .lines ns.reverse) <$> messages.numbered.query.scan recentScan

def handler : Handler Request Answer where
  ids := 1
  txnAt c
    | .say line => do messages.insert c (c.id 0, line.val); return .taken
    | .recent => recentQ.txn
    | .number limit => .numbered <$> messages.sequence limit

def program : Program Request Answer :=
  { schema := messages.tables, handler
    queries := fun | .recent => some ⟨recentQ, fun _ => rfl⟩ | .say _ | .number _ => none
    kind := fun | .say _ => "say" | .recent => "recent" | .number _ => "number"
    ordered := fun | .say _ => true | .recent | .number _ => false
    live := fun | .recent => true | .say _ | .number _ => false
    liveTables := [messages.numberedTable.name] }

end Chat
