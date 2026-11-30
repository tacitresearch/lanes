/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lanes
import TodoDb
import Lanes.Testing
import Lanes.Services.Sqlite.IO.Database

/-!
The to-do list against a user and the typed store's model (`Lanes/Db/Model.lean`), run by `lake
test`. The store answers each call with what one run of the handler gives, fails it, or loses
the answer; a lost `COMMIT` may have taken effect, or may take effect at any later moment, or
never, and the model keeps every database consistent with what the system has seen. Check
before you prove (Lanes rule 5.1).

Then the program on SQLite, chosen as `main` chooses a store from `DATABASE_URL=sqlite:PATH`
(`Db.Choice.of`): on a file with the migrations of `migrations-sqlite/`, again on the next life
of the file, and on `sqlite::memory:`.

With the unchecked handler the checker finds a duplicate: the answer to an `add` is lost, the
actor sends it again, and in a database the answers allow the title is there twice. With the
checked handler no database the store may be in has a title twice for one user, which
`TodoDb.unique_always` proves for every run.
-/

open Lanes TodoDb

instance : sig.Inspect := by instance_by_cases
instance (cfg : TodoDb.Config) : (system cfg).Inspect := by instance_by_cases

/-- The user: the requests still to send, and what the system answered. -/
structure User where
  toSend : List (Nat × Request)
  answered : List (Nat × Answer) := []
  gaveUp : List Nat := []
  deriving DecidableEq, Hashable

instance : BEq User := instBEqOfDecidableEq

def user (requests : List (Nat × Request)) : Outside sig User where
  init := { toSend := requests }
  allow d
    | .request n r => if (n, r) ∈ d.toSend then some { d with toSend := d.toSend.erase (n, r) } else none
    | .store _ => none
  observe d
    | .answered n a => { d with answered := d.answered ++ [(n, a)] }
    | .gaveUp n => { d with gaveUp := d.gaveUp ++ [n] }
    | .call _ => d

abbrev D := User × Db.State Request Answer

/-- The contexts the store's model runs a call at: one of two ids, so that two adds may be
given two ids, or the same one. -/
def ctxs (_ : Db.Call Request) : List (Db.Handler.Ctx 1) := [{ block := #v[0] }, { block := #v[1] }]

def world (cfg : TodoDb.Config) (requests : List (Nat × Request)) :=
  (user requests).both (Db.outside {} (handler cfg.checked) (Db.Db.empty schema) port ctxs)
    fun x => x matches .request ..

abbrev W (cfg : TodoDb.Config) := World (system cfg) D

def samples (cfg : TodoDb.Config) (failures : Bool) (d : D) : List In :=
  d.1.toSend.map (fun (n, r) => .request n r) ++ Db.samples (handler cfg.checked) port failures true d.2 ctxs

/-- No user has two to-dos with one title, in any database the store may be in. -/
def unique (w : W cfg) : Bool :=
  w.driver.2.worlds.all fun db =>
    let titles := (db.db.rows todos.table.name).map todos.byTitle.project
    titles.eraseDups.length == titles.length

def check (cfg : TodoDb.Config) (requests : List (Nat × Request)) (failures : Bool) :=
  Check.system (system cfg) { driver := (world cfg requests).driver (samples cfg failures) }
    [ .always "no user has two to-dos with one title" unique,
      .sometimes "a to-do is added" fun w => w.driver.1.answered.any fun | (_, .added _) => true | _ => false,
      .sometimes "an answer is lost" fun w => w.driver.2.worlds.any fun db => !db.lost.isEmpty ]
    {}

def report (r : Check.Report (W cfg) (Event sig)) : String :=
  match r.failure with
  | none => s!"PASS ({if r.ok then "complete" else "bounded"}, {r.states} states)"
  | some (.violated p t) =>
    s!"FAIL: \"{p}\" after {t.steps.length} steps:\n" ++ "\n".intercalate (t.steps.map fun (e, _) => "  " ++ (Event.render e))
  | some (.unreached ps) => s!"FAIL: never reached {ps}"
  | some (.deadlock _) => "FAIL: deadlock"

def duplicate (r : Check.Report (W cfg) (Event sig)) : Bool :=
  match r.failure with
  | some (.violated p _) => p == "no user has two to-dos with one title"
  | _ => false

def milk : List (Nat × Request) := [(1, .add 7 "milk")]

def tests (json : Bool) : IO (List (String × Bool)) := do
  let unchecked := check { checked := false } milk false
  let checked := check {} milk true
  let two := check {} [(1, .add 7 "milk"), (2, .add 7 "milk")] false
  let mixed := check { attempts_max := 1 } [(1, .add 7 "milk"), (2, .complete 7 0), (3, .remove 7 0)] false
  unless json do
    IO.println s!"unchecked, a lost answer and a retry: {report unchecked}"
    IO.println s!"checked, with failures: {report checked}"
    IO.println s!"checked, the same title twice: {report two}"
    IO.println s!"checked, add, complete and remove: {report mixed}"
  return [
    ("adding without looking, and retrying a lost answer, stores a title twice", duplicate unchecked),
    ("the checked add never stores a title twice, with failures", checked.ok),
    ("nor when a user adds the same title twice", two.ok),
    ("nor with add, complete and remove at once", mixed.ok) ]

/-- The invariant, tried from every small database that satisfies it, reachable or not. -/
def found (rows_max work_max : Nat) : Find.Report :=
  Find.Problem.run { Find.Problem.of (handler true)
    [{ name := "a user's to-dos are unique by title", holds := TitlesUnique },
      { name := "to-dos are unique by id", holds := IdsUnique }]
    schema (pools := { ints := [0, 1] }) (now_ms := [0]) (isQuery := fun q => (queries true q).isSome) with rows_max, work_max }

/-- `lake exe check find` runs these alone (`Find.command`). -/
def searches : List Find.Search :=
  [{ name := "every transaction keeps the to-dos unique", bounds := { rows_max := some 3, work_max := 200000 }
     run := fun b => found (b.rows_max.getD 3) b.work_max }]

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

def onSqlite : IO (List (String × Bool)) := do
  let migrations ← (← System.FilePath.readDir "migrations-sqlite").toList.mapM fun e =>
    return (e.fileName, ← IO.FS.readFile e.path)
  let path := (← IO.FS.createTempDir) / "todos.db"
  let some file ← chosen s!"sqlite:{path}" migrations | return [("sqlite: the URL chooses SQLite", false)]
  let answers ← callAll file asked
  let some again ← chosen s!"sqlite:{path}" migrations | return [("sqlite: the URL chooses SQLite", false)]
  let later ← callAll again [.list 7, .add 7 "tea"]
  let some memory ← chosen "sqlite::memory:" [] | return [("sqlite: the URL chooses SQLite", false)]
  let inMemory ← callAll memory [.add 7 "milk", .list 7]
  let listed : List Todo := [{ id := 2, owner := 7, title := "eggs", done := true }, { id := 1, owner := 7, title := "milk" }]
  return [
    ("on SQLite: adds, a title twice, a completion and a list answer as on PostgreSQL",
      answers == [.committed (.added 1), .committed (.added 2), .committed (.existing 1),
        .committed (.added 4), .committed .done, .committed (.list listed)]),
    ("on SQLite: the next life of the file reads what was committed, and gives a new id no earlier call had",
      match later with
      | [.committed (.list l), .committed (.added id)] => l == listed && 1024 < id
      | _ => false),
    ("on SQLite in memory: the program's table is made, and a to-do added and listed",
      match inMemory with
      | [.committed (.added id), .committed (.list [t])] => t.id == id && t.title == "milk"
      | _ => false) ]

def main (args : List String) : IO UInt32 := do
  if let some find := Find.command args searches then return ← find
  let results := (← tests (Lanes.Testing.wantsJson args)) ++ (← onSqlite)
  Lanes.Testing.report args (Lanes.Testing.Result.tests results .check ++
    searches.map (·.result))
