/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! The seams of rule 5.12, for `lanes lint`: which files are one, and the catch-alls each had
when the rule began. -/

namespace Lanes.Cli.Seams

/-- The pure files of Lanes that class one component's outcome for another. -/
def files : List String :=
  ["Lanes/Db/Model.lean",
   "Lanes/Db/Retry.lean",
   "Lanes/Db/Worker.lean",
   "Lanes/Lib/Mail/Outbox.lean",
   "Lanes/Outside/Cache.lean",
   "Lanes/Outside/Store/Basic.lean",
   "Lanes/Services/Aws/Ses.lean",
   "Lanes/Services/Postgres/Sql.lean",
   "Lanes/Services/S3/Multipart.lean"]

/-- A file in a directory `IO`, in any project, or one of `files`. -/
def isSeam (path : String) : Bool :=
  (path.splitOn "/").dropLast.contains "IO" || files.contains path

def catchAllPattern (pattern : String) : Bool :=
  (pattern.splitOn ",").all (·.trimAscii.toString == "_")

/-- The arms `| _ =>` (of any number of `_`) and the handlers `catch _ =>` of a line of code. -/
def catchAlls (code : String) : Nat :=
  ((code.splitOn "=>").dropLast.filter fun before =>
    let words := (before.splitOn " ").filter (· != "")
    words.drop (words.length - 2) == ["catch", "_"]
      || match (before.splitOn "|").reverse with
        | pattern :: _ :: _ => catchAllPattern pattern
        | _ => false).length

/-- How many catch-alls a seam of Lanes may keep (issue #468). A file not here may have none. -/
def baseline : List (String × Nat) :=
  [("Lanes/Db/Worker.lean", 12),
   ("Lanes/Lib/Mail/IO/Smtp.lean", 3),
   ("Lanes/Outside/Cache.lean", 10),
   ("Lanes/Outside/IO/FileSystem.lean", 2),
   ("Lanes/Outside/Store/Basic.lean", 9),
   ("Lanes/Runtime/IO/Shell.lean", 2),
   ("Lanes/Services/Aws/IO/Credentials.lean", 3),
   ("Lanes/Services/Aws/IO/Ses.lean", 1),
   ("Lanes/Services/Postgres/IO/Client.lean", 16),
   ("Lanes/Services/Postgres/IO/Core.lean", 1),
   ("Lanes/Services/Postgres/IO/Db.lean", 4),
   ("Lanes/Services/Postgres/IO/Pool.lean", 2),
   ("Lanes/Services/Postgres/IO/Worker.lean", 1),
   ("Lanes/Services/Postgres/Sql.lean", 5),
   ("Lanes/Services/S3/IO/Client.lean", 2),
   ("Lanes/Services/S3/Multipart.lean", 2),
   ("Lanes/Web/IO/Client.lean", 5),
   ("Lanes/Web/IO/Server.lean", 11),
   ("Lanes/Web/IO/SignIn.lean", 1),
   ("Lanes/Web/IO/Store.lean", 1),
   ("Lanes/Web/IO/Transport.lean", 2)]

def allowed (path : String) : Nat :=
  ((baseline.find? (·.1 == path)).map (·.2)).getD 0

end Lanes.Cli.Seams
