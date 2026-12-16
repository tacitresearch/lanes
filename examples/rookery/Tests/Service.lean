import Lanes.Check
import Lanes.Testing
import Rookery.Model
import Tests.Fixtures

/-!
# The pure checks of rookery: its routes between their steps, and its commands from many databases

Requests run here as `Web.router` decides them, every way their steps interleave
(`Check.Service.model`). `POST /login` reads the stored hash, checks the password off the loop,
then opens a session in a transaction: of two log-ins of an account whose hash has an older cost,
the first to commit stores the hash again, which makes the other's check stale. Posts, a sign-up,
a follow and failed log-ins keep `Valid` at its bounds. Then the typed counterexample search of
`cmdHandler` (`Find.Db`) asks every command of many small databases. `Proofs/Checked.lean` proves
the theorem is of these runs.
-/

namespace Rookery.Check.ServiceTests

open Lanes Lanes.Db Lanes.Check Rookery Rookery.Web

/-- Two sessions an account, so that both log-ins can be let in. -/
def twoSessions : Web.Settings := { settings with config := { config with maxSessions := 2 } }

/-- `ann`, signed up with a hash of another cost than the settings'. -/
def start : RookeryDb :=
  seed ((cmdHandler twoSessions.config).run ⟨ann, .signUp storedOther .person⟩)

/-- Ann's log-in, from no one's browser. -/
def logIn : Http.Request :=
  formPost Routes.logIn [("name", "ann"), ("password", "longenough")] (arrived_ms := 3000 * 1000)

/-- A state of the runs. -/
abbrev St := Rookery.State

/-- How many requests were answered `status`. -/
def answered (s : St) (status : Nat) : Nat := (s.results.filter (·.2 == status)).length

/-- Whether every request is answered or lost. -/
def idle (s : St) : Bool := s.todo.isEmpty && s.tasks.isEmpty && s.lost.isEmpty

/-- How many sessions are open. -/
def sessions (s : St) : Nat := s.db.sessions.entries.length

/-- Ann's stored hash. -/
def hash (s : St) : Option PasswordHash := (s.db.members.get ann).map (·.hash)

/-- What holds of two log-ins at once, with `crashes` crashes. -/
def claims (crashes : Nat) : List (Check.Property St) :=
  [ .always "a session is open only once the hash is stored at the present cost" fun s =>
      sessions s == 0 || hash s == some stored,
    .always "the sessions open are at most the log-ins let in, not answered, in flight or crashed" fun s =>
      sessions s ≤ answered s 303 + answered s 504 + s.tasks.length + (crashes - s.faults.crashes),
    .always "with every log-in answered, each one let in has its session" fun s =>
      !idle s || answered s 504 > 0 || s.results.length < 2 || sessions s == answered s 303 ]

/-- Two log-ins of ann at once, with `faults`. -/
def logIns (faults : Service.Faults) : Service.Closed Http.Request RookeryDb RookeryError Nat :=
  service twoSessions start (3000 * 1000) [logIn, logIn] faults [salt]

/-- The model check of `setup` against `properties`, as the result `name`. -/
def checked (name : String) (setup : Service.Closed Http.Request RookeryDb RookeryError Nat)
    (properties : List (Check.Property St)) : IO Testing.Result := do
  let r := Check.search (Service.model setup) properties { states_max := 500000 } Service.Label.kind
  return .check name r (r.render (fun _ => "") reprStr)

/-- The model check of `logIns`, against `claims` and `extra`, as the result `name`. -/
def check (name : String) (faults : Service.Faults := {}) (extra : List (Check.Property St) := []) :
    IO Testing.Result :=
  checked name (logIns faults) (claims faults.crashes ++ extra)

/-- Two log-ins at once, with no fault. -/
def interleaved : IO Testing.Result :=
  check "rookery's log-in route, two at once: a stale check opens no session" {}
    [ .sometimes "a log-in checked against a hash stored again since is refused, and opens no session"
        fun s => idle s && answered s 303 == 1 && answered s 503 == 1 && sessions s == 1,
      .sometimes "a log-in that reads the hash after it was stored again is let in" fun s =>
        idle s && answered s 303 == 2 && sessions s == 2,
      .sometimes "both log-ins have read the older hash and neither has committed" fun s =>
        s.tasks.length == 2 && s.tasks.all (·.seen.length == 1) && hash s == some storedOther ]

/-- The faults the runs below have: a crash, a store call failed, and one not answered. -/
def faults : Service.Faults := { crashes := 1, storeFails := 1, storeUnknowns := 1 }

/-- Two log-ins at once, with `faults`. -/
def faulty : IO Testing.Result :=
  check "rookery's log-in route, two at once, with a crash, a failed and an unanswered store call"
    faults
    [ .sometimes "a log-in not answered opens its session late" fun s =>
        idle s && answered s 504 == 1 && sessions s == 2,
      .sometimes "a log-in crashes after its session is open" fun s =>
        idle s && s.results.length == 1 && sessions s == 2 ]

/-! ## `Valid` at its bounds -/

/-- When the requests below arrive. -/
def now_ms : Nat := 1500 * 1000

/-- A form posted by no one's browser. -/
def anonymous (route : Http.Route Unit) (fields : List (String × String)) : Http.Request :=
  formPost route fields (arrived_ms := now_ms)

/-- `Valid`, part by part, and `LastKeys`. -/
def valid : List (Check.Property St) := properties twoSessions.config

/-- `requests` from `seededDb`, with `faults`. -/
def fromSeeded (requests : List Http.Request) : Service.Closed Http.Request RookeryDb RookeryError Nat :=
  service twoSessions seededDb now_ms requests faults [salt]

/-- Three posts of ann's at once, at a window of two. -/
def threePosts : List Http.Request :=
  [asAnn Routes.post [("body", "one")] now_ms, asAnn Routes.post [("body", "two")] now_ms,
    asAnn Routes.post [("body", "three")] now_ms]

/-- Three posts at once, at a window of two. -/
def posts : IO Testing.Result :=
  checked "rookery's post route, three at once at a window of two, with faults: Valid"
    (fromSeeded threePosts) (valid ++ [
      .sometimes "the window is full, and a third post was refused" fun s =>
        idle s && answered s 303 == 2 && answered s 429 == 1 && s.db.posts.entries.length == 2
          && (s.db.windows.get ann).map (·.count) == some 2 ])

/-- Bob's sign-up beside ann's follow of him. -/
def signUpAndFollow : List Http.Request :=
  [anonymous Routes.signUp [("name", "bob"), ("password", "bob password")],
    asAnn Routes.follow [("name", "bob")] now_ms]

/-- A sign-up beside a follow of the account. -/
def follow : IO Testing.Result :=
  checked "rookery's sign-up beside a follow of the account, with faults: Valid"
    (fromSeeded signUpAndFollow) (valid ++ [
      .sometimes "ann follows bob, signed up beside her" fun s =>
        (s.db.follows.get (ann, bob)).isSome,
      .sometimes "a follow before the sign-up finds no account" fun s =>
        idle s && (s.db.members.get bob).isSome && s.db.follows.entries.isEmpty ])

/-- Two failed log-ins at once, from one visitor. -/
def twoWrong : List Http.Request :=
  [anonymous Routes.logIn [("name", "ann"), ("password", "not the one")],
    anonymous Routes.logIn [("name", "ann"), ("password", "nor this one")]]

/-- Two failed log-ins at a bound of two. -/
def failed : IO Testing.Result :=
  checked "rookery's log-in route, two failed at a bound of two, with faults: Valid"
    (fromSeeded twoWrong) (valid ++ [
      .sometimes "the visitor's failed log-ins are at the bound, and it is locked out" fun s =>
        (s.db.failures.get (Visitor.name ann).key).any (·.count == 2) ])

/-- The model checks. -/
def modelChecks : List (IO Testing.Result) := [interleaved, faulty, posts, follow, failed]

/-! ## The counterexample search (`Find.Db`) -/

/-- The limits the search runs at: one post a window, one failed log-in, one visitor. -/
def findConfig : Config :=
  { config with maxPerWindow := 1, maxFailures := 1, maxVisitors := 1 }

/-- The commands the search asks: how each is shown, its kind, and its transaction. -/
def asks : List (String × String × TxnM RookeryDb RookeryError Unit) :=
  let ask {β : Type} (shown : String) (name : Name) (op : Op β) :=
    let c : Cmd β := ⟨name, op⟩
    (shown, CmdKind.cmdKind c, discard ((cmdHandler findConfig).run c))
  [ ask "ann signs up" ann (.signUp stored .person), ask "bob signs up, a bot" bob (.signUp stored .bot),
    ask "ann logs in" ann (.logIn 0 (.name ann) (.right stored none)),
    ask "ann logs in, wrong" ann (.logIn 0 (.name ann) (.wrong (some stored))),
    ask "ann logs out" ann (.logOut 0 ⟨1⟩), ask "ann takes a token" ann (.newToken 0 ⟨1⟩),
    ask "bob takes a token" bob (.newToken 0 ⟨2⟩),
    ask "ann posts hi" ann (.web 0 ⟨1⟩ (.post hi)), ask "ann deletes 1" ann (.web 0 ⟨1⟩ (.delete ⟨1, by decide⟩)),
    ask "ann follows bob" ann (.web 0 ⟨1⟩ (.follow bob)),
    ask "ann unfollows bob" ann (.web 0 ⟨1⟩ (.unfollow bob)),
    ask "bob posts hi, seq 1" bob (.api 0 ⟨1⟩ (seqOf 1) (.post hi)),
    ask "bob posts yo, seq 2" bob (.api 0 ⟨1⟩ (seqOf 2) (.post yo)),
    ask "bob deletes 1, seq 2" bob (.api 0 ⟨1⟩ (seqOf 2) (.delete ⟨1, by decide⟩)),
    ask "bob follows ann, seq 2" bob (.api 0 ⟨1⟩ (seqOf 2) (.follow ann)),
    ask "bob unfollows ann, seq 2" bob (.api 0 ⟨1⟩ (seqOf 2) (.unfollow ann)) ]

/-- A command the search asks, by its place in `asks`. -/
abbrev Asked := Fin asks.length

instance : Repr Asked := ⟨fun i _ => asks[i].1⟩

/-- The search: from every database of a few rows each, every command of `asks`. -/
def findProblem : Find.Db.Problem RookeryDb Asked Unit RookeryError :=
  let cfg := findConfig
  let memberRows : List (Name × Member) :=
    [ (ann, { name := ann, hash := stored, kind := .person, token := none, lastSeq := seqOf 0 }),
      (bob, { name := bob, hash := stored, kind := .bot, token := some ⟨1⟩, lastSeq := seqOf 1 }) ]
  let postRows : List ((Name × Int64) × Post) :=
    [ ((ann, 1), { author := ann, id := 1, body := hi, posted_s := 0 }) ]
  let followRows : List ((Name × Name) × Follow) :=
    [ ((bob, ann), { follower := bob, followee := ann }),
      ((ann, bob), { follower := ann, followee := bob }) ]
  let winRows : List (Name × Window) :=
    [ (ann, { name := ann, start_s := 0, count := 1 }) ]
  let failRows : List (String × FailedLogIns) :=
    [ ("@ann", { visitor := "@ann", start_s := 0, count := 0 }),
      ("@ann", { visitor := "@ann", start_s := 0, count := 1 }),
      ("@bob", { visitor := "@bob", start_s := 0, count := 1 }) ]
  let sessRows : List (Int64 × Auth.Rows.SessionRow) :=
    [ (1, { id := 1, user := "ann", started_s := 0, used_s := 0 }),
      (2, { id := 2, user := "bob", started_s := 0, used_s := 0 }) ]
  let keyRows : List (String × IdempotencyKeys.Entry) :=
    [ (keyOf bob (seqOf 1),
        { key := keyOf bob (seqOf 1), requestHash := (Action.post hi).text,
          answer := RookeryDb.apiKeysKeys.payload.encode (.posted 1), created_at_ms := 0 }) ]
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

/-- The counterexample searches (`lake exe check find` runs them alone). -/
def searches : List Find.Search :=
  [findProblem.toSearch
    "every transaction keeps bounds, foreign keys, and each remembered API key"]

end Rookery.Check.ServiceTests
