import Lanes

/-!
# Chat domain

Typed schema (`lanes_data schema ChatDb`), pure `QueryME` / `TxnME` operations with immediate
read-your-writes, keyset cursor pagination (`linesAfter`), and the `ValidDb` invariant. Pure: no IO,
no HTTP/HTML, and no theorems.
-/

namespace Chat

open Lanes Lanes.Db Lanes.Db.DbM

lanes_data structure ChatLine where
  id : Int64
  body : String
  deriving DecidableEq, Repr, Hashable, ToJson, FromJson
  table lines key id

lanes_data schema ChatDb where
  lines : Int64 => ChatLine := lines

/-- Lines the page shows: the latest `shown_max`. -/
def shown_max : Nat := 50

/-- Bytes of a line. -/
def line_max : Nat := 500

/-- A line said: at most `line_max` bytes, with no line break or NUL byte. -/
abbrev Line := { s : String // s.utf8ByteSize ≤ line_max ∧ '\n' ∉ s.toList ∧ '\x00' ∉ s.toList }

inductive ChatError where
  | idTaken (id : Int64)
  deriving DecidableEq, Repr

abbrev ChatQuery := QueryME ChatDb ChatError
abbrev ChatTxn := TxnME ChatDb ChatError

/-- Schema-generated PostgreSQL initial migration (`ChatDb.postgresDdl`). -/
def postgresMigrations : List (String × String) :=
  [("0001_schema.sql", ChatDb.postgresDdl)]

/-- Tables watched by live queries and announced on commit. -/
def liveTables : List String := [lines.table.name]

/-- Read the latest `shown_max` lines in chronological order. -/
def recentLines : ChatQuery (List ChatLine) := do
  let rows ← ChatDb.linesRef.scanWhere .true_ lines.col.id.desc shown_max
  return rows.reverse

/-- Keyset cursor query: read up to `min limit shown_max` lines strictly after `cursor`. -/
def linesAfter (cursor : Int64) (limit : Nat := shown_max) : ChatQuery (List ChatLine) :=
  ChatDb.linesRef.scanKeyset .true_ lines.col.id.asc
    (some (KeysetCursor.of1 lines.col.id cursor .asc)) (min limit shown_max)

def nextLineId : List ChatLine → Int64
  | last :: _ => last.id + 1
  | [] => 1

/-- Append a validated line with the next monotonic id in one `SERIALIZABLE` transaction
(immediate read-your-writes, zero background sequencer). -/
def sayLine (line : Line) : ChatTxn ChatLine := do
  let latest ← ChatDb.linesRef.scanWhere .true_ lines.col.id.desc 1
  let nextId := nextLineId latest
  let row : ChatLine := { id := nextId, body := line.val }
  if ← ChatDb.linesRef.insert row then
    return row
  else
    DbM.abort (.idTaken nextId)

/-- Indexed command GADT for `Chat` store proofs (`DbM.Store.invariant_sql`). -/
inductive Op : Type → Type where
  | recent : Op (List ChatLine)
  | after (cursor : Int64) (limit : Nat) : Op (List ChatLine)
  | say (line : Line) : Op ChatLine

def cmdHandler : CmdHandlerE ChatDb ChatError Op where
  run
    | .recent => DbM.liftQuery recentLines
    | .after cursor limit => DbM.liftQuery (linesAfter cursor limit)
    | .say line => sayLine line

/-- Every line stored fits within `line_max` bytes and contains no line break or NUL byte. -/
def ValidLine (l : ChatLine) : Prop :=
  l.body.utf8ByteSize ≤ line_max ∧ '\n' ∉ l.body.toList ∧ '\x00' ∉ l.body.toList

/-- Every line in `ChatDb` satisfies `ValidLine`. -/
def ValidDb (db : ChatDb) : Prop :=
  ∀ k l, db.lines.get k = some l → ValidLine l

end Chat
