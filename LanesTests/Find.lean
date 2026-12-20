/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LanesTests.FindFixture

/-! Counterexample search (`Find.Db.Problem`) on `DbM` handlers that keep or break invariants. -/

@[expose] public section

namespace LanesTests.Find

open Lanes Lanes.Db Lanes.Find

def candidateStories : List (Int64 × Story) :=
  [(0, { id := 0, score := 0 }), (0, { id := 0, score := 1 }),
   (1, { id := 1, score := 0 }), (1, { id := 1, score := 1 })]

def candidateVotes : List ((Int64 × String) × Vote) :=
  [((0, "a"), { story := 0, voter := "a" }),
   ((1, "a"), { story := 1, voter := "a" })]

def forumDbs (maxStories maxVotes : Nat) : List ForumDb :=
  (Find.Db.tableMaps candidateStories maxStories).flatMap fun st =>
    (Find.Db.tableMaps candidateVotes maxVotes).map fun vt =>
      { stories := st, votes := vt }

def sampleRequests : List Request :=
  [.submit, .vote 0 "a", .vote 1 "a", .remove 0, .remove 1, .front]

def problem (f : Faults) (cs : List (Db.Invariant ForumDb)) (maxStories : Nat := 2) (maxVotes : Nat := 2)
    (work_max : Nat := 20000) : Find.Db.Problem ForumDb Request Answer where
  handler := handler f
  invariants := cs
  dbs := forumDbs maxStories maxVotes
  requests := sampleRequests
  kinds := ["submit", "vote", "remove", "front"]
  kind := Sample.kind
  isQuery := (· matches .front)
  work_max := work_max

def summary (r : Report) (kind : String) : Option (Bool × List String) :=
  r.found.map fun s => (s.step.startsWith kind, s.broken)

def kept : Report := (problem {} [Linked, Counted]).run
def linkDropped : Report := (problem {} [Counted]).run
def votedTwice : Report := (problem { voteTwice := true } [Linked, Counted]).run
def votedRemoved : Report := (problem { removeVoted := true } [Linked, Counted]).run
def seedBugged : Report := (problem { seedBug := true } [Linked, Counted]).run

def searches : List Search :=
  [(problem {} [Linked, Counted]).toSearch "kept",
   (problem { voteTwice := true } [Linked, Counted]).toSearch "twice"]

def chosen (args : List String) : Option (List (String × Option Nat × Nat)) :=
  match (parse args).bind (·.select searches) with
  | .ok ss => some (ss.map fun (s, b) => (s.name, b.rows_max, b.work_max))
  | .error _ => none

def exitOf (args : List String) : UInt32 := Testing.exitCode (outcome args searches)

def says (args : List String) (text : String) : Bool :=
  (outcome args searches).any fun r => (r.detail.splitOn text).length > 1

open scoped Find.Db.Product in
def tests : List (String × Bool) := [
  ("find command: every search at its own bounds, or those named at the bounds given",
    chosen [] == some [("kept", none, 20000), ("twice", none, 20000)]
      && chosen ["twice", "--work", "50", "--json"] == some [("twice", none, 50)]),
  ("find command: a name not declared, an option it does not take, or a bound not a number is refused",
    chosen ["thrice"] == none && chosen ["--fast"] == none && chosen ["--work", "two"] == none),
  ("find command: other arguments are not its own",
    (Find.command [] searches).isNone && (Find.command ["--json"] searches).isNone
      && (Find.command ["find"] searches).isSome),
  ("find command: a declared search's result is its report at its own bounds",
    searches.map (·.result.status) == [.passed, .failed]),
  ("find command: a counterexample exits 1, and a bound on work hit exits 2",
    exitOf ["twice"] == 1 && exitOf ["kept", "--work", "100"] == 2 && says ["kept", "--work", "100"] "work 100"),
  ("find command: a bound raised above the declared one may pass",
    exitOf ["kept", "--work", "30000"] == 0 && says ["kept", "--work", "30000"] "work 30000"),
  ("find command: arguments refused, no search declared, or two of one name, exit 1",
    exitOf ["--fast"] == 1 && exitOf ["--work"] == 1
      && Testing.exitCode (outcome [] []) == 1
      && Testing.exitCode (outcome [] (searches.take 1)) == 0
      && Testing.exitCode (outcome [] (searches.take 1 ++ searches.take 1)) == 1),
  ("find: none within bounds where DbM handler keeps the invariant, each kind of request tried",
    kept.verdict == "none" && kept.status == .passed && kept.kinds.all (·.happened > 0)),
  ("find: an invariant without Linked is broken by submitting under a dangling vote's id",
    summary linkDropped "submit" == some (true, ["a story's score is the number of its votes"])),
  ("find: a vote counted twice is caught on DbM",
    summary votedTwice "vote" == some (true, ["a story's score is the number of its votes"])),
  ("find: removing a story with votes breaks Linked",
    summary votedRemoved "remove" == some (true, ["a vote's story exists"])),
  ("find: seed-dependent handler bug is caught because Find.Db samples seed",
    seedBugged.status == .failed && seedBugged.found.isSome),
  ("find: a bound on work hit is bounded, not a pass",
    let r := (problem {} [Linked, Counted] (work_max := 100)).run
    r.stopped && r.status == .bounded && r.verdict == "bound hit"),
  ("find: bounded row products keep the traversal order of explicit keys",
    let dbs : List ForumDb := do
      let stories ← Find.Db.rows ForumDb.storiesRef (candidateStories.map Prod.snd) 2
      let votes ← Find.Db.rows ForumDb.votesRef (candidateVotes.map Prod.snd) 2
      return { stories, votes }
    dbs == forumDbs 2 2),
  ("find: a declared kind with no sample still fails coverage",
    let p := problem {} [Linked, Counted]
    let r := { p with requests := sampleRequests.dropLast }.run
    r.status == .failed && r.idle == ["front"]),
  ("find: the first failing request replays with the same stream, post-state and next id",
    let p := { problem { seedBug := true } [Linked, Counted] with idStreams := [[73, 74], [75]] }
    p.search.found.any fun e =>
      e.request == .submit && e.ids == ([73, 74] : List Int64) && e.nextId == 1 &&
      e.after.stories.get 73 == some { id := 73, score := -1 } &&
      match (p.handler e.moment e.request).run e.moment (Find.Db.idStream e.ids) 0 e.before with
      | .ok (answer, after, next) => answer == e.answer && after == e.after && next == e.nextId
      | .error _ => false),
  ("find: no request, no pass",
    ({ problem {} [Linked, Counted] with requests := [] }).run.status == .failed),
  ("find: no database satisfying the invariant, no pass",
    (problem {} [{ name := "never", holds := fun _ => False }]).run.status == .failed),
  ("find: the JSON report includes the verdict",
    ((votedTwice.result "votes").toJson.compress.splitOn "\"verdict\":\"counterexample\"").length == 2) ]

end LanesTests.Find
