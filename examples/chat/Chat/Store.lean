import Chat.Chat

/-! The room's feed in the store, and the program that writes to it and reads it. -/

namespace Chat

open Lanes Lanes.Db

def feed : Feed String := { name := "lines", payload := Jobs.Payload.text }

def app : Handler String Unit := { ids := 1, txnAt := fun c line => feed.publish (c.id 0) line }

def program : Program (String ⊕ Feed.Op) (Unit ⊕ Feed.Answer String) :=
  { schema := feed.tables, handler := Jobs.beside app feed.handler
    queries := Jobs.besideQueries (fun _ => none) feed.queries }

/-- On PostgreSQL, the feed's tables, whose rules tell every instance listening that a line was
written or numbered, and the sequence the store takes ids from. -/
def migration : String × String :=
  ("0001_lines.sql",
    "CREATE TABLE lines (seq bigint NOT NULL PRIMARY KEY, id bigint NOT NULL, body text COLLATE \"C\" NOT NULL);\n"
    ++ "CREATE TABLE lines_staged (id bigint NOT NULL PRIMARY KEY, body text COLLATE \"C\" NOT NULL);\n"
    ++ "CREATE RULE lines_notify AS ON INSERT TO lines DO ALSO NOTIFY lines;\n"
    ++ "CREATE RULE lines_staged_notify AS ON INSERT TO lines_staged DO ALSO NOTIFY lines;\n"
    ++ "CREATE SEQUENCE lanes_ids AS bigint INCREMENT BY 1024 MINVALUE 1 NO CYCLE;\n")

structure Live where
  /-- Its `conns_max` is the room's `members_max`. -/
  hub : Hub.Config := {}
  /-- Hub inputs waiting at once; one more is refused. -/
  inbox_max : Nat := 1024
  wake_ms : Nat := 1000
  /-- Lines numbered at a time. -/
  batch_max : Nat := 64
  /-- Tries of an input the room's core or the hub refused, the `k`th after `k * retry_ms`; the
  input is then dropped, and said on standard error. -/
  tries_max : Nat := 50
  retry_ms : Nat := 20

/-- What the room is told when its line was written, if anything. -/
def written (socket : ReqId) : Result (Unit ⊕ Feed.Answer String) → Option Request
  | .committed (.inl _) => none
  | .committed (.inr _) => some (.drop socket)
  | .failed _ => some (.drop socket)
  | .unknown => some (.drop socket)

/-- What the room is told when the feed's head was read for a member. -/
def headed (socket : ReqId) : Option (Feed.Answer String) → Request
  | some (.head seq) => .head socket seq.toInt.toNat
  | some (.events _) | some (.waiting _) | some (.numbered _) => .drop socket
  | none => .drop socket

end Chat
