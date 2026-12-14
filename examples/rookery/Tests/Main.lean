import Tests.Fixtures
import Tests.Web
import Tests.Service
import Tests.Live
import Lanes.Services.Postgres
import Lanes.Services.Postgres.Testing

/-! # Test runner (`lake test`) for rookery -/

namespace Rookery.Check

open Lanes Lanes.Db Rookery

/-- The embedded live tests, in a directory of their own that is removed after. -/
def liveEmbedded : IO (List (String × Bool)) := do
  let dir ← IO.FS.createTempDir
  try Rookery.Live.runEmbedded dir
  finally IO.FS.removeDirAll dir

def livePostgres : IO (List (String × Bool)) :=
  Postgres.Testing.withReset "rookery on PostgreSQL" RookeryDb.schema migrations Rookery.Live.run

def findConfig : Config :=
  { config with maxPerWindow := 1, maxFailures := 1 }

/-- The commands the search asks: how each is shown, its kind, and its transaction. -/
def asks : List (String × String × TxnM RookeryDb RookeryError Unit) :=
  let ask {β : Type} (shown : String) (name : Name) (op : Op β) :=
    let c : Cmd β := ⟨name, op⟩
    (shown, CmdKind.cmdKind c, discard ((cmdHandler findConfig).run c))
  [ ask "ann signs up" ann (.signUp stored .person), ask "bob signs up, a bot" bob (.signUp stored .bot),
    ask "ann logs in" ann (.logIn 0 (.right stored none)),
    ask "ann logs in, wrong" ann (.logIn 0 (.wrong (some stored))),
    ask "ann logs out" ann (.logOut 0 1), ask "ann takes a token" ann (.newToken 0 1),
    ask "bob takes a token" bob (.newToken 0 2),
    ask "ann posts hi" ann (.web 0 1 (.post hi)), ask "ann deletes 1" ann (.web 0 1 (.delete 1)),
    ask "ann follows bob" ann (.web 0 1 (.follow bob)),
    ask "ann unfollows bob" ann (.web 0 1 (.unfollow bob)),
    ask "bob posts hi, seq 1" bob (.api 0 1 1 (.post hi)),
    ask "bob posts yo, seq 2" bob (.api 0 1 2 (.post yo)),
    ask "bob deletes 1, seq 2" bob (.api 0 1 2 (.delete 1)),
    ask "bob follows ann, seq 2" bob (.api 0 1 2 (.follow ann)),
    ask "bob unfollows ann, seq 2" bob (.api 0 1 2 (.unfollow ann)) ]

abbrev Asked := Fin asks.length

instance : Repr Asked := ⟨fun i _ => asks[i].1⟩

def findProblem : Find.Db.Problem RookeryDb Asked Unit RookeryError :=
  let cfg := findConfig
  let memberRows : List (Name × Member) :=
    [ (ann, { name := ann, hash := stored, kind := .person, token := none, lastSeq := 0 }),
      (bob, { name := bob, hash := stored, kind := .bot, token := some 1, lastSeq := 1 }) ]
  let postRows : List ((Name × Int64) × Post) :=
    [ ((ann, 1), { author := ann, id := 1, body := hi, posted_s := 0 }) ]
  let followRows : List ((Name × Name) × Follow) :=
    [ ((bob, ann), { follower := bob, followee := ann }),
      ((ann, bob), { follower := ann, followee := bob }) ]
  let winRows : List (Name × Window) :=
    [ (ann, { name := ann, start_s := 0, count := 1 }) ]
  let failRows : List (String × Auth.Rows.AttemptsRow) :=
    [ ("ann", { user := "ann", failures := 0, locked := false, lockedAt_s := 0 }),
      ("ann", { user := "ann", failures := 1, locked := true, lockedAt_s := 0 }) ]
  let sessRows : List (Int64 × Auth.Rows.SessionRow) :=
    [ (1, { id := 1, user := "ann", started_s := 0, used_s := 0 }),
      (2, { id := 2, user := "bob", started_s := 0, used_s := 0 }) ]
  let keyRows : List (String × IdempotencyKeys.Entry) :=
    [ (keyOf bob 1,
        { key := keyOf bob 1, requestHash := (Action.post hi).text,
          answer := apiKeysCodec.payload.encode (.posted 1), created_at_ms := 0 }) ]
  let dbs : List RookeryDb :=
    (Find.Db.tableMaps memberRows 2).flatMap fun members =>
    (Find.Db.tableMaps postRows 1).flatMap fun posts =>
    (Find.Db.tableMaps followRows 1).flatMap fun follows =>
    (Find.Db.tableMaps winRows 1).flatMap fun windows =>
    (Find.Db.tableMaps failRows 1).flatMap fun failures =>
    (Find.Db.tableMaps sessRows 2).flatMap fun sessions =>
    (Find.Db.tableMaps keyRows 1).map fun apiKeys =>
      { members, posts, follows, windows, apiKeys, failures, sessions }
  -- Each kind `CmdKind Cmd` names: the account's own commands, listed by hand since `Op` is an
  -- indexed family with no `Sample`, then each action from the browser and from the API, its
  -- names derived from `Action`'s constructors.
  let actions := Sample.kinds Action
  let allKinds : List String :=
    ["signUp", "logIn", "logOut", "newToken"] ++ actions.map ("web." ++ ·) ++ actions.map ("api." ++ ·)
  { handler := fun _ i => asks[i].2.2
    invariants := invariants cfg
    dbs
    requests := List.finRange asks.length
    moments := [{ now_ms := 0, seed := 0 }]
    idStreams := [[2, 3]]
    kinds := allKinds
    kind := fun i => asks[i].2.1
    isQuery := fun _ => false
    work_max := 200000 }

def searches : List Find.Search :=
  [findProblem.toSearch
    "every transaction keeps bounds, foreign keys, and each remembered API key"]

def main (args : List String) : IO UInt32 := do
  if let some find := Find.command args searches then return ← find
  Testing.report args (searches.map (·.result)
    ++ [← Testing.build "the proofs and their axiom gate" ["Proofs.Axioms"]]
    ++ Testing.Result.tests RouterTests.tests
    ++ ServiceTests.results
    ++ Testing.Result.tests ServiceTests.tests
    ++ Testing.Result.tests (← liveEmbedded)
    ++ Testing.Result.tests (← livePostgres))

end Rookery.Check

def main (args : List String) : IO UInt32 := Rookery.Check.main args
