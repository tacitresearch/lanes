import Chat.Schema

/-! The migrations that build the room's table, run at start: the first, and the one that added `channel`. -/

namespace Chat

open Lanes Lanes.Db

/-- Day-1 schema of `lines` (before `channel` was added). -/
def linesV1 : Db.Sql.Table :=
  { name := "lines"
    columns :=
      [ { name := "id", ty := .int }
      , { name := "body", ty := .text } ]
    key := 1
    live := true }

/-- Day-2 migration adding `channel` defaulted to `"general"`. -/
def migration0002 : Db.Migration :=
  .addColumn "0002_add_channel" linesV1 { name := "channel", ty := .text } (.text "general")

/-- Append-only database migrations; add new `0003_...` entries for schema changes rather than
editing earlier ones so existing databases keep their recorded migration checksums. -/
def migrations : List Db.Migration :=
  [ Migration.ofOps "0001_initial" [ .createTable linesV1 ]
  , migration0002 ]

end Chat
