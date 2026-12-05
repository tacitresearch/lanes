/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lanes
import Lanes.Testing
import LanesTests.Fixtures.Todo

/-!
The to-do list of `LanesTests/Fixtures/Todo.lean` against a user and the typed store's model
(`Lanes/Db/Model.lean`). The store answers each call with what one run of the handler gives,
fails it, or loses the answer; a lost `COMMIT` may take effect at any later moment, or never.
With the unchecked handler the checker finds a duplicate: the answer to an `add` is lost, the
machine sends it again, and in a database the answers allow the title is there twice. With the
checked handler no database the store may be in has a title twice for one user, which
`LanesTests.Fixtures.Todo.unique_always` proves for every run. Then the search for a counterexample to
the invariant, from every small database that satisfies it, reachable or not.
-/

namespace LanesTests.Todo

open Lanes LanesTests.Fixtures.Todo

instance : sig.Inspect := {}
instance (cfg : LanesTests.Fixtures.Todo.Config) : (system cfg).Inspect := {}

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

def world (cfg : LanesTests.Fixtures.Todo.Config) (requests : List (Nat × Request)) :=
  (user requests).both (Db.outside {} (handler cfg.checked) (Db.Db.empty schema) port ctxs)
    fun x => x matches .request ..

abbrev W (cfg : LanesTests.Fixtures.Todo.Config) := World (system cfg) D

def samples (cfg : LanesTests.Fixtures.Todo.Config) (failures : Bool) (d : D) : List In :=
  d.1.toSend.map (fun (n, r) => .request n r) ++ Db.samples (handler cfg.checked) port failures true d.2 ctxs

/-- No user has two to-dos with one title, in any database the store may be in. -/
def unique (w : W cfg) : Bool :=
  w.driver.2.worlds.all fun db =>
    let titles := (db.db.rows todos.table.name).map todos.byTitle.project
    titles.eraseDups.length == titles.length

def check (cfg : LanesTests.Fixtures.Todo.Config) (requests : List (Nat × Request)) (failures : Bool) :=
  Check.system (system cfg) { driver := (world cfg requests).driver (samples cfg failures) }
    [ .always "no user has two to-dos with one title" unique,
      .sometimes "a to-do is added" fun w => w.driver.1.answered.any fun | (_, .added _) => true | _ => false,
      .sometimes "an answer is lost" fun w => w.driver.2.worlds.any fun db => !db.lost.isEmpty ]
    {}

def duplicate (r : Check.Report (W cfg) (Event sig)) : Bool :=
  match r.failure with
  | some (.violated p _) => p == "no user has two to-dos with one title"
  | _ => false

def milk : List (Nat × Request) := [(1, .add 7 "milk")]

/-- The invariant, tried from every small database that satisfies it, reachable or not. -/
def found (rows_max work_max : Nat) : Find.Report :=
  Find.Problem.run { Find.Problem.of (handler true)
    [{ name := "a user's to-dos are unique by title", holds := TitlesUnique },
      { name := "to-dos are unique by id", holds := IdsUnique }]
    schema (pools := { ints := [0, 1] }) (now_ms := [0]) (isQuery := fun q => (queries true q).isSome) with rows_max, work_max }

set_option compiler.extract_closed false in
def pureTasks : List (Unit → List (String × Bool)) :=
  [ fun _ =>
      let unchecked := check { checked := false } milk false
      [("to-dos: adding without looking, and retrying a lost answer, stores a title twice", duplicate unchecked)],
    fun _ =>
      let checked := check {} milk true
      [("to-dos: the checked add never stores a title twice, with failures", checked.ok)],
    fun _ =>
      let two := check {} [(1, .add 7 "milk"), (2, .add 7 "milk")] false
      [("to-dos: nor when a user adds the same title twice", two.ok)],
    fun _ =>
      let mixed := check { attempts_max := 1 } [(1, .add 7 "milk"), (2, .complete 7 0), (3, .remove 7 0)] false
      [("to-dos: nor with add, complete and remove at once", mixed.ok)],
    fun _ =>
      [("to-dos: every transaction keeps the to-dos unique, in every database of up to 3 rows",
        (found 3 200000).status == .passed)] ]

set_option compiler.extract_closed false in
def tests (_ : Unit) : List (String × Bool) :=
  (pureTasks.map Task.spawn).flatMap Task.get

end LanesTests.Todo
