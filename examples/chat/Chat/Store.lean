import Chat.Chat
import Lanes.Services.Postgres

/-! The room's tables on PostgreSQL: generated DDL for the numbered and staged tables and id sequence, plus the rule that wakes every instance's sequencer -/

namespace Chat

open Lanes Lanes.Db

def ids : Postgres.Sql.Sequence := { name := "lines_ids", block := 64 }

def channel : String := "lines_staged"

def migration : String × String :=
  ("0001_lines.sql",
    Postgres.Sql.ddl messages.tables [ids]
    ++ s!"CREATE RULE lines_staged_notify AS ON INSERT TO lines_staged DO ALSO NOTIFY {channel};\n")

end Chat
