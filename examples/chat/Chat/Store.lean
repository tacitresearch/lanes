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
  hub : Hub.Config := {}
  /-- Hub inputs waiting at once; one more is refused (rule 2.6). -/
  inbox_max : Nat := 1024
  wake_ms : Nat := 1000

end Chat
