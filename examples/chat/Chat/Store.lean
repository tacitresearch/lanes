import Chat.Chat

/-! The room's feed in the store, and the program that writes to it and reads it. -/

namespace Chat

open Lanes Lanes.Db

def feed : Feed String := { name := "lines", payload := Jobs.Payload.text }

def app : Handler String Int64 := { txn := feed.publish }

def program : Program (String ⊕ Feed.Ask) (Int64 ⊕ Feed.Answer String) :=
  { schema := [feed.table], handler := Jobs.beside app feed.handler
    queries := Jobs.besideQueries (fun _ => none) feed.queries }

/-- On PostgreSQL, the feed's table, whose rule tells every instance listening that a line was
written. -/
def migration : String × String :=
  ("0001_lines.sql",
    "CREATE TABLE lines (seq bigint NOT NULL PRIMARY KEY, body text COLLATE \"C\" NOT NULL);\n"
    ++ "CREATE RULE lines_notify AS ON INSERT TO lines DO ALSO NOTIFY lines;\n")

structure Live where
  /-- Its `conns_max` is the room's `members_max`. -/
  hub : Hub.Config := {}
  /-- Hub inputs waiting at once; one more is refused. -/
  inbox_max : Nat := 1024
  wake_ms : Nat := 1000
  /-- Tries of an input the room's core or the hub refused, the `k`th after `k * retry_ms`; the
  input is then dropped, and said on standard error. -/
  tries_max : Nat := 50
  retry_ms : Nat := 20

/-- What the room is told when its line was written, if anything. -/
def written (socket : ReqId) : Result (Int64 ⊕ Feed.Answer String) → Option Request
  | .committed (.inl _) => none
  | .committed (.inr _) => some (.drop socket)
  | .failed _ => some (.drop socket)
  | .unknown => some (.drop socket)

/-- What the room is told when the feed's head was read for a member. -/
def headed (socket : ReqId) : Option (Feed.Answer String) → Request
  | some (.head seq) => .head socket seq.toInt.toNat
  | some (.events _) => .drop socket
  | none => .drop socket

end Chat
