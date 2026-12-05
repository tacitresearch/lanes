import Tests.Model
import Tests.Web
import Tests.Live
import Lanes.Services.Postgres
import Lanes.Services.Postgres.Testing

/-! # Test runner (`lake test`) for rookery -/

namespace Rookery.Check

open Lanes Lanes.Db Rookery

/-! ## Running them -/

def live : IO (List (String × Bool)) := do
  let some spec ← IO.getEnv "LANES_POSTGRES"
    | return ← Lanes.Testing.skip "rookery on PostgreSQL" .postgres
  let [host, portText] := spec.splitOn ":" | return [("LANES_POSTGRES is host:port", false)]
  let pg : Postgres.Client.Config :=
    { host, port := (portText.toNat?.getD 5432).toUInt16, sslmode := .disable,
      conn := { user := "lanes_trust", database := "lanes_test" } }
  let dir : System.FilePath := ".lake/live"
  if ← dir.pathExists then IO.FS.removeDirAll dir
  IO.FS.createDirAll dir
  Rookery.Live.run dir pg

/-- The invariant, tried from every small database that satisfies it, reachable or not. Columns
that no transaction decides by take one value. The bounds are 1, where the model check's are 2,
so that a database of two rows can already be at a bound: a third post in a window, or a second
failed log-in, is then a step from it. -/
def found (rows_max work_max : Nat) : Find.Report :=
  let config : Config := { config with
    maxPerWindow := 1, maxPerWindow_lt := by decide, maxFailures := 1, maxFailures_lt := by decide }
  let zero : List Value := [.int 0]
  let problem := Find.Problem.of (handler config)
    [{ name := "no window holds more than maxPerWindow posts", holds := WindowsWithin config },
      { name := "no account has more than maxFailures failed log-ins, and one with that many is locked",
        holds := FailuresBounded config },
      { name := "every API change remembered is its member's last", holds := fun db => lastKey db = true }]
    (schema config) (pools := { ints := [0, 1] }) (now_ms := [0]) (seeds := [0]) (orders := [0])
    (only := [("members", [("hash", [.text "a"]), ("bot", [.bool true]), ("last_seq", zero), ("locked_at_s", zero)]),
      ("posts", [("body", [.text "a"]), ("posted_s", zero)]), ("windows", [("start_s", zero)]),
      ("counters", [("name", [.text "members"])]), ("api_keys", [("created_at_ms", zero)]),
      ("sessions", [("started_s", zero), ("used_s", zero)])])
    (isQuery := fun q => (queries config q).isSome)
  Find.Problem.run { problem with
    kinds := Sample.kinds Request, kind := fun q => Sample.kind q.request, rows_max, work_max }

/-- `lake exe rookeryCheck find` runs these alone (`Find.command`). -/
def searches : List Find.Search :=
  [{ name := "every transaction keeps the bounds, and each API change remembered its member's last", bounds := { rows_max := some 2, work_max := 300000 }
     run := fun b => found (b.rows_max.getD 2) b.work_max }]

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
    Testing.Result.check s!"rookery beside the store's model: {name}" r (r.renderModel showW reprStr)
  let dst := dstCheck 120
  let dstResult := Testing.Result.ofBool .check
    "rookery (DST): combined social, bot retries, network faults, lost answers, and restarts"
    dst.ok (if dst.ok then "" else dst.renderModel showW reprStr)
  unless json do
    for (name, r) in results do IO.println s!"== {name}\n{r.renderModel showW reprStr}"
    IO.println s!"== combined (DST)\n{dst.renderModel showW reprStr}"
  Testing.report args (checks ++ [dstResult] ++ searches.map (·.result)
    ++ [← Testing.build "the proofs and their axiom gate" ["Proofs.Axioms"]]
    ++ Testing.Result.tests RouterTests.tests ++ Testing.Result.tests (← live))

end Rookery.Check

def main (args : List String) : IO UInt32 := Rookery.Check.main args
