/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Std.Data.String

/-! Migrations, in whichever store's language: the statements of a file, and the files not yet run. -/

@[expose] public section

namespace Lanes.Db.MigrationText

/-- The statements of a migration file: each ends with `;` at the end of a line. Lines that are
blank or start with `--` between statements are dropped. -/
def statements (file : String) : List String :=
  let lines := (file.splitOn "\n").map (·.trimAscii.toString)
  let (done, cur) := lines.foldl (fun (acc : List String × List String) line =>
    let (done, cur) := acc
    if cur.isEmpty && (line.isEmpty || line.startsWith "--") then (done, cur)
    else if line.endsWith ";" then (done ++ ["\n".intercalate (cur ++ [line])], [])
    else (done, cur ++ [line])) ([], [])
  if cur.isEmpty then done else done ++ ["\n".intercalate cur]

/-- The migrations, each a name and a text, that `applied` does not name, in the order of their
names. -/
def pending (applied : List String) (files : List (String × String)) : List (String × String) :=
  (files.mergeSort fun a b => decide (a.1 ≤ b.1)).filter (!applied.contains ·.1)

end Lanes.Db.MigrationText
