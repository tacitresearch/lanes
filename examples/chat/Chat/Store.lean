import Chat.Chat
import Lanes.Services.Postgres

/-! The room's tables on PostgreSQL: the numbered lines, the lines staged, whose rule wakes every instance's sequencer, and the sequence the store takes ids from -/

namespace Chat

open Lanes Lanes.Db

def ids : Postgres.Sql.Sequence := { name := "lines_ids", block := 64 }

def channel : String := "lines_staged"

def migration : String × String :=
  ("0001_lines.sql",
    "CREATE TABLE lines (seq bigint NOT NULL PRIMARY KEY, id bigint NOT NULL, body text COLLATE \"C\" NOT NULL);\n"
    ++ "CREATE TABLE lines_staged (order_key bigint NOT NULL, id bigint NOT NULL, body text COLLATE \"C\" NOT NULL, "
    ++ "PRIMARY KEY (order_key, id));\n"
    ++ s!"CREATE RULE lines_staged_notify AS ON INSERT TO lines_staged DO ALSO NOTIFY {channel};\n"
    ++ "CREATE SEQUENCE lines_ids AS bigint INCREMENT BY 64 MINVALUE 1 NO CYCLE;\n")

end Chat
