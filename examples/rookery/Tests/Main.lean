import Tests.Model
import Tests.Web
import Tests.Service
import Tests.Live
import Lanes.Services.Postgres
import Lanes.Services.Postgres.Testing

/-! # Test runner (`lake test`) for rookery -/

namespace Rookery.Check

open Lanes Lanes.Db Rookery

def liveEmbedded : IO (List (String × Bool)) := do
  let dir : System.FilePath := ".lake/live-embedded"
  if ← dir.pathExists then IO.FS.removeDirAll dir
  IO.FS.createDirAll dir
  Rookery.Live.runEmbedded dir

def livePostgres : IO (List (String × Bool)) := do
  let some spec ← IO.getEnv "LANES_POSTGRES"
    | return ← Lanes.Testing.skip "rookery on PostgreSQL" .postgres
  let [host, portText] := spec.splitOn ":" | return [("LANES_POSTGRES is host:port", false)]
  let pg : Postgres.Client.Config :=
    { host, port := (portText.toNat?.getD 5432).toUInt16, sslmode := .disable,
      conn := { user := "lanes_trust", database := "lanes_test" } }
  let dir : System.FilePath := ".lake/live-pg"
  if ← dir.pathExists then IO.FS.removeDirAll dir
  IO.FS.createDirAll dir
  Rookery.Live.run dir pg

/-- Typed counterexample search (`Find.Typed`) over `RookeryDb` and `Rookery.run`: checks
`WindowsWithin`, `FailuresBounded`, `PostsForeignKey`, `FollowsForeignKey`, and `lastKey` from
small valid states across all request kinds. -/
def findProblem : Find.Typed.Problem RookeryDb Ask Reply RookeryError :=
  let cfg : Config :=
    { config with
      maxPerWindow := 1, maxPerWindow_lt := by decide
      maxFailures := 1, maxFailures_lt := by decide }
  let memberRows : List (String × Member) :=
    [ ("ann", { name := "ann", hash := "h", bot := false, token := 1, lastSeq := 0, lockedAt_s := 0 }),
      ("bob", { name := "bob", hash := "h", bot := true, token := 1, lastSeq := 1, lockedAt_s := 0 }) ]
  let postRows : List ((String × Int64) × Post) :=
    [ (("ann", 1), { author := "ann", id := 1, body := "hi", posted_s := 0 }) ]
  let followRows : List ((String × String) × Follow) :=
    [ (("bob", "ann"), { follower := "bob", followee := "ann" }),
      (("ann", "bob"), { follower := "ann", followee := "bob" }) ]
  let winRows : List (String × Window) :=
    [ ("ann", { name := "ann", start_s := 0, count := 1 }) ]
  let failRows : List (String × Auth.Rows.AttemptsRow) :=
    [ ("ann", { user := "ann", failures := 0, locked := false, lockedAt_s := 0 }),
      ("ann", { user := "ann", failures := 1, locked := true, lockedAt_s := 0 }) ]
  let sessRows : List (Int64 × Auth.Rows.SessionRow) :=
    [ (1, { id := 1, user := "ann", started_s := 0, used_s := 0 }) ]
  let keyRows : List (String × Keys.KeyEntry) :=
    [ (keyOf "bob" 1,
        { key := keyOf "bob" 1, requestHash := (Action.post hi).text,
          answer := apiKeysCodec.payload.encode (1, 1), created_at_ms := 0 }) ]
  let dbs : List RookeryDb :=
    (Find.Typed.tableMaps memberRows 2).flatMap fun members =>
    (Find.Typed.tableMaps postRows 1).flatMap fun posts =>
    (Find.Typed.tableMaps followRows 1).flatMap fun follows =>
    (Find.Typed.tableMaps winRows 1).flatMap fun windows =>
    (Find.Typed.tableMaps failRows 1).flatMap fun failures =>
    (Find.Typed.tableMaps sessRows 1).flatMap fun sessions =>
    (Find.Typed.tableMaps keyRows 1).map fun apiKeys =>
      { members, posts, follows, windows, counters := TableMap.empty, apiKeys, failures, sessions }
  let requests : List Ask :=
    [ at0 (.signUp ann "h" false), at0 (.signUp bob "h" true),
      at0 (.logIn ann (.right "h" none)), at0 (.logIn ann (.wrong (some "h"))),
      at0 (.logOut ann 1), at0 (.newToken ann 1),
      at0 (.web ann 1 (.post hi)), at0 (.web ann 1 (.delete 1)),
      at0 (.web ann 1 (.follow bob)), at0 (.web ann 1 (.unfollow bob)),
      at0 (.web ann 1 (.timeline none)),
      at0 (.api bob 1 1 (.post hi)), at0 (.api bob 1 2 (.post yo)),
      at0 (.api bob 1 2 (.delete 1)), at0 (.api bob 1 2 (.follow ann)),
      at0 (.api bob 1 2 (.unfollow ann)), at0 (.api bob 1 2 (.timeline none)),
      at0 (.profile ann none), at0 (.watch ann 1 none) ]
  let allKinds : List String :=
    [ "signup", "login", "logout", "token",
      "web.post", "web.delete", "web.follow", "web.unfollow", "web.timeline",
      "api.post", "api.delete", "api.follow", "api.unfollow", "api.timeline",
      "profile", "watch" ]
  { handler := fun _ a => run cfg a.at_s a.request
    clauses :=
      [ { name := "no window holds more than maxPerWindow posts", holds := WindowsWithin cfg },
        { name := "no account has more than maxFailures failed log-ins", holds := FailuresBounded cfg },
        { name := "every post's author exists in members", holds := PostsForeignKey },
        { name := "both endpoints of every follow exist in members", holds := FollowsForeignKey },
        { name := "every remembered API key is its member's last", holds := fun db => lastKey db = true } ]
    dbs
    requests
    moments := [{ now_ms := 0, seed := 0 }]
    idStreams := [[2, 3]]
    kinds := allKinds
    kind := fun a => a.request.kind
    isQuery := fun a =>
      a.request.kind == "web.timeline" || a.request.kind == "api.timeline"
        || a.request.kind == "profile" || a.request.kind == "watch"
    work_max := 200000 }

def searches : List Find.Search :=
  [findProblem.toSearch
    "every transaction keeps bounds, foreign keys, and each remembered API key"]

def main (args : List String) : IO UInt32 := do
  if let some find := Find.command args searches then return ← find
  let json := Testing.wantsJson args
  let results : List (String × Check.Report W (Lanes.Model.Process.Event RIn ROut)) :=
    [ ("posts, a follow, a timeline after a delete, a delete by another", check social socialClaims),
      ("a bot's token, a post retried with its seq, an older seq, the window full, a seq reused",
        check bots botClaims),
      ("a lock and its lifting, a session closed by another log-in, a session of another account",
        check abuse abuseClaims),
      ("a log-in checked against a hash stored again since", check stale staleClaims),
      ("a post retried with its seq, answers lost and the process restarting",
        check lost lostClaims (losses := true) (restarts := 1)) ]
  let showW : W → String := fun _ => ""
  let checks := results.map fun (name, r) =>
    Testing.Result.check s!"rookery beside the DbM store model: {name}" r (r.renderModel showW reprStr)
  let dst := dstCheck 120
  let dstResult := Testing.Result.ofBool .check
    "rookery (DST): combined social, bot retries, network faults, lost answers, and restarts"
    dst.ok (if dst.ok then "" else dst.renderModel showW reprStr)
  unless json do
    for (name, r) in results do IO.println s!"== {name}\n{r.renderModel showW reprStr}"
    IO.println s!"== combined (DST)\n{dst.renderModel showW reprStr}"
  Testing.report args (checks ++ [dstResult] ++ searches.map (·.result)
    ++ [← Testing.build "the proofs and their axiom gate" ["Proofs.Axioms"]]
    ++ Testing.Result.tests RouterTests.tests
    ++ ServiceTests.results
    ++ Testing.Result.tests (← liveEmbedded)
    ++ Testing.Result.tests (← livePostgres))

end Rookery.Check

def main (args : List String) : IO UInt32 := Rookery.Check.main args
