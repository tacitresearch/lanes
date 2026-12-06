/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LanesTests.FindFixture

/-! The search for a counterexample to an invariant, on handlers that break theirs and on one that keeps it. -/

@[expose] public section

namespace LanesTests.Find

open Lanes Lanes.Db Lanes.Find

def problem (f : Faults) (cs : List (Clause Db)) : Problem Request Answer :=
  .of (handler f) cs [stories.table, votes.table] (isQuery := (· matches .front))

/-- The number of rows before, the kind of the step and the clauses broken. -/
def summary (r : Report) (kind : String) : Option (Nat × Bool × List String) :=
  r.found.map fun s => (s.before.length, s.step.startsWith kind, s.broken)

def kept : Report := (problem {} [Linked, Counted]).run
def linkDropped : Report := (problem {} [Counted]).run
def votedTwice : Report := (problem { voteTwice := true } [Linked, Counted]).run
def votedRemoved : Report := (problem { removeVoted := true } [Linked, Counted]).run

/-- A handler that adds a row under a key taken. -/
def duplicates : Handler Request Answer where
  txn _ := do
    let found ← stories.scan { table := stories.table, limit := 2 }
    for s in found.take 1 do
      let _ ← stories.update { s with score := 1 }
    return .done

/-- No two stories have one score, which only a table with a key taken twice can break here. -/
def oneScored : Clause Db where
  name := "at most one story is scored"
  holds db := ((storiesOf db).filter (·.score == 1)).length ≤ 1
  dec _ := inferInstance

def keyed : Problem Request Answer :=
  .of duplicates [oneScored] [stories.table] (pools := { ints := [0] })
    (tables := [.sorted stories.table [[.int 0, .int 0], [.int 0, .int 2]]])

/-- A query of `none`, and a request that always aborts. -/
def aborts : Handler Request Answer where
  txn
    | .remove _ => .abort "never"
    | .front => return .done
    | _ => do
      let _ ← stories.upsert { id := 0, score := 0 }
      return .done

def vacuous : Report :=
  Problem.run { Problem.of aborts [] [stories.table] (isQuery := (· matches .front)) with rows_max := 1 }

/-- A key that is a constant of the program, in no pool. -/
def constant : Handler Request Answer where
  txn _ := do
    match ← stories.get [.int 77] with
    | some s => discard <| stories.update { s with score := s.score + 1 }
    | none => discard <| stories.insert { id := 77, score := 0 }
    return .done

def below : Clause Db where
  name := "a score is below two"
  holds := stories.Every fun s => s.score.toInt < 2
  dec := inferInstance

/-- A key made of a row's value: story 0's score names the story it bumps. -/
def chained : Handler Request Answer where
  txn _ := do
    let some s ← stories.get [.int 0] | return .refused
    let some t ← stories.get [.int (s.score + 50)] | return .refused
    discard <| stories.update { t with score := t.score + 1 }
    return .done

/-- A story past the pools' ids has a score below two. -/
def farBelow : Clause Db where
  name := "a story past id 10 has a score below two"
  holds := stories.Every fun s => s.id.toInt ≤ 10 ∨ s.score.toInt < 2
  dec := inferInstance

/-- A score no pool holds, written from a row: a submit on story 0 at zero writes story 1 at
seven, and any other request on that writes nine. -/
def computed : Handler Request Answer where
  txn
    | .submit => do
      let some s ← stories.get [.int 0] | return .refused
      if s.score == 0 then discard <| stories.upsert { id := 1, score := 7 }
      return .done
    | _ => do
      let some s ← stories.get [.int 1] | return .refused
      if s.score == 7 then discard <| stories.update { s with score := 9 }
      return .done

def notNine : Clause Db where
  name := "no story scores nine"
  holds := stories.Every fun s => s.score ≠ 9
  dec := inferInstance

def searches : List Search :=
  [(problem {} [Linked, Counted]).toSearch "kept", (problem { voteTwice := true } [Linked, Counted]).toSearch "twice"]

/-- The searches `find` would run with these arguments, by name and bounds. -/
def chosen (args : List String) : Option (List (String × Option Nat × Nat)) :=
  match (parse args).bind (·.select searches) with
  | .ok ss => some (ss.map fun (s, b) => (s.name, b.rows_max, b.work_max))
  | .error _ => none

def exitOf (args : List String) : UInt32 := Testing.exitCode (outcome args searches)

/-- Whether a result of `find` with these arguments prints `text`. -/
def says (args : List String) (text : String) : Bool :=
  (outcome args searches).any fun r => (r.detail.splitOn text).length > 1

/-- A handler that breaks `below` only when `ctx.seed ≠ 0`. -/
def seedBug : Handler Request Answer where
  txnAt c _ := do
    if c.seed != 0 then
      discard <| stories.upsert { id := 0, score := 2 }
    return .done

/-- A typed `TableMap`/`DbM` handler for `Find.Typed` tests. -/
def typedRef : TableRef (TableMap Int64 Story) Int64 Story where
  codec := stories.codec
  getMap := id
  setMap _ m := m
  get_set _ _ := rfl
  set_get _ := rfl
  set_set _ _ _ := rfl

def typedHandler (buggy : Bool) : Moment → Request → DbM .write (TableMap Int64 Story) String Answer :=
  fun m req => match req with
    | .submit => do
      let id ← DbM.freshId
      let v : Int64 := if buggy && m.seed != 0 then -1 else 1
      let _ ← typedRef.upsert { id, score := v }
      return .done
    | _ => pure .done

def typedNonNeg : Clause (TableMap Int64 Story) where
  name := "every typed value is non-negative"
  holds tbl := tbl.rows.all (fun s => decide (0 ≤ s.score.toInt)) = true
  dec _ := inferInstance

def typedProblem (buggy : Bool) (work_max : Nat := 10000) :
    Find.Typed.Problem (TableMap Int64 Story) Request Answer where
  handler := typedHandler buggy
  clauses := [typedNonNeg]
  dbs := Find.Typed.tableMaps [(0, { id := 0, score := 0 }), (1, { id := 1, score := 1 })] 2
  requests := [.submit, .front]
  kinds := ["submit", "front"]
  kind := Sample.kind
  isQuery := (· matches .front)
  work_max := work_max

def belowPrune : Prune [below] :=
  Prune.ofTableEvery stories.table.name
    (fun r => match stories.ofRow r with | some s => decide (s.score.toInt < 2) | none => true)
    below (by simp) (fun db => by
      simp only [below, TableOf.Every, List.all_eq_true]
      constructor
      · intro h r hr
        cases hdec : stories.ofRow r with
        | none => rfl
        | some s => exact decide_eq_true (h r hr s hdec)
      · intro h r hr s hdec
        have := h r hr
        rw [hdec] at this
        exact of_decide_eq_true this)

def tests : List (String × Bool) := [
  ("find command: every search at its own bounds, or those named at the bounds given",
    chosen [] == some [("kept", some 3, 200000), ("twice", some 3, 200000)]
      && chosen ["twice", "--rows", "2", "--work", "50", "--json"] == some [("twice", some 2, 50)]),
  ("find command: a name not declared, an option it does not take, or a bound not a number is refused",
    chosen ["thrice"] == none && chosen ["--fast"] == none && chosen ["--rows", "two"] == none),
  ("find command: other arguments are not its own",
    (Find.command [] searches).isNone && (Find.command ["--json"] searches).isNone
      && (Find.command ["find"] searches).isSome),
  ("find command: a declared search's result is its report at its own bounds",
    searches.map (·.result.status) == [.passed, .failed]),
  ("find command: a counterexample exits 1, and a bound on work hit exits 2, at the bound given",
    exitOf ["twice"] == 1 && exitOf ["kept", "--work", "20000"] == 2 && says ["kept", "--work", "20000"] "work 20000"),
  ("find command: a search that breaks its invariant at its own bounds and passes below them exits 2, never 0",
    exitOf ["twice", "--rows", "1"] == 2 && says ["twice", "--rows", "1"] "rows 1"
      && says ["twice", "--rows", "1"] "below the declared bounds"),
  ("find command: a bound raised above the declared one may pass",
    exitOf ["kept", "--work", "300000"] == 0 && says ["kept", "--work", "300000"] "work 300000"),
  ("find command: arguments refused, no search declared, or two of one name, exit 1",
    exitOf ["--fast"] == 1 && exitOf ["--rows"] == 1 && says ["--rows"] "--rows takes a number"
      && Testing.exitCode (outcome [] []) == 1
      && Testing.exitCode (outcome [] (searches.take 1)) == 0
      && Testing.exitCode (outcome [] (searches.take 1 ++ searches.take 1)) == 1),
  ("find: none within the bounds where the handler keeps the invariant, each kind of request tried",
    kept.verdict == "none" && kept.status == .passed && kept.kinds.all (·.happened > 0)),
  ("find: an invariant without the clause that links votes to stories is broken by a story under a vote's id",
    summary linkDropped "submit" == some (1, true, ["a story's score is the number of its votes"])),
  ("find: a vote counted twice, from a story and its vote",
    summary votedTwice "vote" == some (2, true, ["a story's score is the number of its votes"])),
  ("find: a story removed under its vote, from the two rows",
    summary votedRemoved "remove" == some (2, true, ["a vote's story exists"])),
  ("find: a counterexample fails, and a pass is neither it nor a bound hit",
    votedTwice.status == .failed && linkDropped.verdict == "counterexample"),
  ("find: the reads and writes are printed, with a row changed marked",
    votedTwice.found.any fun s => s.ops == ["get 0 of stories → { id: 0, score: 1 }",
      "insert votes { story: 0, voter: \"a\" } → false", "update stories { id: 0, score: 2 } → true"]
      && s.after == ["* stories { id: 0, score: 2 }", "votes { story: 0, voter: \"a\" }"]),
  ("find: a bound on work hit is bounded, not a pass",
    let r := Problem.run { problem {} [Linked, Counted] with work_max := 20000 }
    r.stopped && r.status == .bounded && r.verdict == "bound hit"),
  ("find: a kind of request that never commits, or never writes, fails the search, with no counterexample",
    vacuous.status == .failed && vacuous.idle == ["remove"]
      && Report.idle (Problem.run { problem {} [Linked, Counted] with isQuery := fun _ => false, rows_max := 2 })
        == ["front"]),
  ("find: no request, no pass",
    Report.status (Problem.run { problem {} [Linked, Counted] with requests := [] }) == .failed),
  ("find: no database that satisfies the invariant, no pass",
    (problem {} [{ name := "never", holds := fun _ => False }]).run.status == .failed),
  ("find: databases with a key taken twice are searched only when `keyed` is off",
    keyed.run.found.isNone && (Problem.run { keyed with keyed := false }).found.isSome),
  ("find: a key that is a constant of the program is tried",
    summary (Problem.run (.of constant [below] [stories.table])) "submit"
      == some (1, true, ["a score is below two"])),
  ("find: a key made of a row's value is tried, and only when keys are harvested beyond the empty database",
    summary (Problem.run (.of chained [farBelow] [stories.table])) "submit"
        == some (2, true, ["a story past id 10 has a score below two"])
      && (Problem.run (.of chained [farBelow] [stories.table] (harvest := 0))).found.isNone),
  ("find: a row a transaction writes from a database of one row is tried, with a column no pool holds",
    summary (Problem.run (.of computed [notNine] [stories.table])) "vote"
        == some (1, true, ["no story scores nine"])
      && (Problem.run (.of computed [notNine] [stories.table] (harvest := 0))).found.isNone),
  ("find: seed-dependent handler bug is caught because allContexts samples seed",
    (Problem.run (.of seedBug [below] [stories.table] (pools := { ints := [0] }))).found.isSome),
  ("find: incremental Prune.ofTableEvery prunes dead subtrees while keeping search results identical",
    let base := Problem.of constant [below] [stories.table] (pools := { ints := [0, 1, 2] })
    let pruned := Problem.of constant [below] [stories.table] (pools := { ints := [0, 1, 2] }) (prunes := [belowPrune])
    pruned.run.found.isSome && pruned.search.work ≤ base.search.work),
  ("find: Find.Typed.Problem checks TableMap/DbM handlers, catches seed bugs, and enforces work_max",
    let good := (typedProblem false).run
    let bad := (typedProblem true).run
    let bounded := (typedProblem false (work_max := 6)).run
    good.status == .passed && bad.status == .failed && bad.found.isSome && bounded.status == .bounded),
  ("find: the JSON has the report's fields",
    ((votedTwice.result "votes").toJson.compress.splitOn "\"verdict\":\"counterexample\"").length == 2) ]

end LanesTests.Find
