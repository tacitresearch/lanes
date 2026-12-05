/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lanes
import Lanes.Services.Sqlite.IO.Database
import LanesTests.Fixtures.Todo

/-!
The to-do list of `LanesTests/Fixtures/Todo.lean` on SQLite, chosen as `main` chooses a store from
`DATABASE_URL=sqlite:PATH` (`Db.Choice.of`): on a file with the migrations of
`LanesTests/Fixtures/todos/sqlite/`, again on the next life of the file, and on `sqlite::memory:`.
-/

namespace LanesTests.Sqlite.Todo

open Lanes LanesTests.Fixtures.Todo

/-- The store `sqlite:PATH` asks for, as `main` would choose it. -/
def chosen (url : String) (migrations : List (String × String)) : IO (Option Sqlite.Database) := do
  match Db.Choice.of [] url false "a database" with
  | .ok (.sqlite path, _) => return some (← Sqlite.Database.open path migrations)
  | .ok (.memory, _) | .ok (.database, _) | .error _ => return none

def asked : List Request :=
  [.add 7 "milk", .add 7 "eggs", .add 7 "milk", .add 8 "milk", .complete 7 2, .list 7]

def callAll (db : Sqlite.Database) (rs : List Request) : IO (List (Db.Result Answer)) := do
  match ← (Db.Store.start db (program true)).block with
  | .ok calls => rs.mapM fun r => (calls.call r).block
  | .error problems => throw (IO.userError s!"sqlite: {problems}")

def live : IO (List (String × Bool)) := do
  let migrations ← (← System.FilePath.readDir "LanesTests/Fixtures/todos/sqlite").toList.mapM fun e =>
    return (e.fileName, ← IO.FS.readFile e.path)
  let path := (← IO.FS.createTempDir) / "todos.db"
  let some file ← chosen s!"sqlite:{path}" migrations | return [("sqlite to-dos: the URL chooses SQLite", false)]
  let answers ← callAll file asked
  let some again ← chosen s!"sqlite:{path}" migrations | return [("sqlite to-dos: the URL chooses SQLite", false)]
  let later ← callAll again [.list 7, .add 7 "tea"]
  let some memory ← chosen "sqlite::memory:" [] | return [("sqlite to-dos: the URL chooses SQLite", false)]
  let inMemory ← callAll memory [.add 7 "milk", .list 7]
  let listed : List Todo := [{ id := 2, owner := 7, title := "eggs", done := true }, { id := 1, owner := 7, title := "milk" }]
  return [
    ("sqlite to-dos: adds, a title twice, a completion and a list answer as on PostgreSQL",
      answers == [.committed (.added 1), .committed (.added 2), .committed (.existing 1),
        .committed (.added 4), .committed .done, .committed (.list listed)]),
    ("sqlite to-dos: the next life of the file reads what was committed, and gives a new id no earlier call had",
      match later with
      | [.committed (.list l), .committed (.added id)] => l == listed && 1024 < id
      | _ => false),
    ("sqlite to-dos: in memory, the program's table is made, and a to-do added and listed",
      match inMemory with
      | [.committed (.added id), .committed (.list [t])] => t.id == id && t.title == "milk"
      | _ => false) ]

end LanesTests.Sqlite.Todo
