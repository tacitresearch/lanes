/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Check.Dst
public import Lanes.Check.Lasso
public import Lanes.Lib.Encoding.Json.Printer

/-!
The runner behind an application's `lake test`, and Lanes' own: named results of tests, model
checks, proofs and builds, printed as text or, with `--json`, as one JSON object, and an exit
code that tells a complete pass from a bounded one.

Each result has a kind, so that a program reading the output knows what failed without parsing
text: the code did not build, a proof does not hold, a model check failed, or a test did. A
check whose search hit a bound is `bounded`: it passed only in the part of its instance it
explored, and the run exits 2, not 0. A test that did not run, for want of a server or a
command, is `skipped` (`skip`): it is printed and counted, it is no pass, and it is a failure
when `LANES_REQUIRE` names what it needs.
-/

@[expose] public section

namespace Lanes.Testing

inductive Kind where
  | build | proof | check | test
  deriving DecidableEq, Repr

def Kind.label : Kind → String
  | .build => "build" | .proof => "proof" | .check => "check" | .test => "test"

inductive Status where
  | passed
  /-- A model check passed, but only in the part of its instance it explored. -/
  | bounded
  /-- A test did not run: what it needs is not here. -/
  | skipped
  | failed
  deriving DecidableEq, Repr

def Status.label : Status → String
  | .passed => "passed" | .bounded => "bounded" | .skipped => "skipped" | .failed => "failed"

def Status.ofVerdict : Check.Verdict → Status
  | .complete => .passed
  | .bounded => .bounded
  | .failed => .failed

/-- What a test may need that is not here. -/
inductive Need where
  | postgres | postgresTls | postgresPrepared | psql | openssl | go | python | network | redis
  /-- An application's own, which its `report` names in `own`. -/
  | own (name : String)
  deriving DecidableEq, Repr

namespace Need

def all : List Need :=
  [.postgres, .postgresTls, .postgresPrepared, .psql, .openssl, .go, .python, .network, .redis]

def label : Need → String
  | .postgres => "postgres" | .postgresTls => "postgres-tls"
  | .postgresPrepared => "postgres-prepared" | .psql => "psql" | .openssl => "openssl"
  | .go => "go" | .python => "python" | .network => "network" | .redis => "redis"
  | .own name => name

/-- `LANES_REQUIRE`, names separated by commas, as the needs a run must not skip a test for and
the names that are none. `all` is every need. -/
def parse (value : Option String) (own : List String := []) : List Need × List String :=
  let needs := all ++ own.map .own
  let names := ((value.getD "").splitOn ",").map (·.trimAscii.toString) |>.filter (· != "")
  let unknown := names.filter fun name => name != "all" && !needs.any (·.label == name)
  (if names.contains "all" then needs else needs.filter fun need => names.contains need.label, unknown)

end Need

structure Result where
  name : String
  kind : Kind
  status : Status
  /-- What to show with it: a check's report, or a build's messages when it failed. -/
  detail : String := ""
  /-- The detail's fields, for `--json`. -/
  data : Json := .null
  deriving DecidableEq

namespace Result

def ofBool (kind : Kind) (name : String) (ok : Bool) (detail : String := "") : Result :=
  { name, kind, status := if ok then .passed else .failed, detail }

/-- Named tests, each passed or failed. -/
def tests (results : List (String × Bool)) (kind : Kind := .test) : List Result :=
  results.map fun (name, ok) => ofBool kind name ok

/-- A model check, by its report: a complete pass passes, a bounded one is `bounded`. `detail`
is what to print, usually the report rendered. -/
def check {S L : Type} (name : String) (r : Check.Report S L) (detail : String := "") : Result :=
  { name, kind := .check, status := Status.ofVerdict r.verdict, detail }

/-- A liveness check (`Check.live`), by its report, as `check` takes a search's. -/
def live {S L : Type} (name : String) (r : Check.LiveReport S L) (detail : String := "") : Result :=
  { name, kind := .check, status := Status.ofVerdict r.verdict, detail }

/-- Simulated runs (`Check.dstWithRole`): passed when no property failed and every `sometimes`
one was reached. Runs explore no instance whole, so a pass is not `bounded`. -/
def dst {S L : Type} (name : String) (r : Check.DstReport S L) (detail : String := "") : Result :=
  ofBool .check name r.ok detail

/-- A test that did not run for want of `need`: skipped, or failed when it is required. -/
def skipped (required : List Need) (name : String) (need : Need) : Result :=
  let must := required.contains need
  { name := s!"{name}: needs {need.label}", kind := .test
    status := if must then .failed else .skipped
    detail := if must then s!"LANES_REQUIRE names {need.label}, and it is not here" else "" }

/-- What the recorded skips are under `LANES_REQUIRE`; a name in it that is no need is a failure. -/
def ofSkips (value : Option String) (skips : List (String × Need)) (own : List String := []) :
    List Result :=
  let (required, unknown) := Need.parse value own
  skips.map (fun (name, need) => match need with
    | .own label =>
      if own.contains label then skipped required name need
      else ofBool .test s!"{name}: needs {label}" false s!"`{label}` is no need `report` declares"
    | _ => skipped required name need) ++ unknown.map fun name =>
    ofBool .test s!"LANES_REQUIRE: `{name}` is a need" false
      s!"the needs are {", ".intercalate (Need.all.map (·.label) ++ own)}, and `all`"

def toJson (r : Result) : Json :=
  .obj (#[("name", .str r.name), ("kind", .str r.kind.label), ("status", .str r.status.label),
    ("detail", .str r.detail)] ++ if r.data = .null then #[] else #[("data", r.data)])

end Result

def count (results : List Result) (s : Status) : Nat :=
  results.countP (·.status == s)

/-- 1 if anything failed; else 2 if a check was bounded; else 0. -/
def exitCode (results : List Result) : UInt32 :=
  if count results .failed > 0 then 1
  else if count results .bounded > 0 then 2
  else 0

theorem count_pos_iff (results : List Result) (s : Status) :
    count results s > 0 ↔ ∃ r ∈ results, r.status = s := by
  simp [count, List.countP_pos_iff]

theorem count_eq_zero_iff (results : List Result) (s : Status) :
    count results s = 0 ↔ ∀ r ∈ results, r.status ≠ s := by
  simp [count, List.countP_eq_zero]

theorem exitCode_eq_one_iff (results : List Result) :
    exitCode results = 1 ↔ ∃ r ∈ results, r.status = .failed := by
  unfold exitCode
  split
  · next h => exact ⟨fun _ => (count_pos_iff results .failed).mp h, fun _ => rfl⟩
  · next h =>
    have h0 := (count_eq_zero_iff results .failed).mp (Nat.eq_zero_of_not_pos h)
    split <;> exact ⟨fun heq => absurd heq (by decide), fun ⟨r, hr, hst⟩ => absurd hst (h0 r hr)⟩

theorem exitCode_eq_two_iff (results : List Result) :
    exitCode results = 2 ↔
      (∀ r ∈ results, r.status ≠ .failed) ∧ ∃ r ∈ results, r.status = .bounded := by
  unfold exitCode
  split
  · next h =>
    have ⟨r, hr, hst⟩ := (count_pos_iff results .failed).mp h
    exact ⟨fun heq => absurd heq (by decide), fun ⟨hall, _⟩ => absurd hst (hall r hr)⟩
  · next h =>
    have h0 : count results .failed = 0 := Nat.eq_zero_of_not_pos h
    split
    · next hb =>
      exact ⟨fun _ => ⟨(count_eq_zero_iff results .failed).mp h0, (count_pos_iff results .bounded).mp hb⟩,
        fun _ => rfl⟩
    · next hb =>
      have hb0 : count results .bounded = 0 := Nat.eq_zero_of_not_pos hb
      refine ⟨fun heq => absurd heq (by decide), fun ⟨_, r, hr, hst⟩ => ?_⟩
      exact absurd hst ((count_eq_zero_iff results .bounded).mp hb0 r hr)

theorem exitCode_eq_zero_iff (results : List Result) :
    exitCode results = 0 ↔ ∀ r ∈ results, r.status = .passed ∨ r.status = .skipped := by
  unfold exitCode
  split
  · next h =>
    have ⟨r, hr, hst⟩ := (count_pos_iff results .failed).mp h
    refine ⟨fun heq => absurd heq (by decide), fun hall => ?_⟩
    rcases hall r hr with hp | hs <;> simp_all
  · next h =>
    have h0 : count results .failed = 0 := Nat.eq_zero_of_not_pos h
    split
    · next hb =>
      have ⟨r, hr, hst⟩ := (count_pos_iff results .bounded).mp hb
      refine ⟨fun heq => absurd heq (by decide), fun hall => ?_⟩
      rcases hall r hr with hp | hs <;> simp_all
    · next hb =>
      have hb0 : count results .bounded = 0 := Nat.eq_zero_of_not_pos hb
      refine ⟨fun _ r hr => ?_, fun _ => rfl⟩
      have hnf := (count_eq_zero_iff results .failed).mp h0 r hr
      have hnb := (count_eq_zero_iff results .bounded).mp hb0 r hr
      cases hst : r.status with
      | passed => exact .inl rfl
      | skipped => exact .inr rfl
      | failed => exact absurd hst hnf
      | bounded => exact absurd hst hnb

def toJson (results : List Result) : Json :=
  .obj #[("passed", .num (count results .passed)), ("bounded", .num (count results .bounded)),
    ("skipped", .num (count results .skipped)), ("failed", .num (count results .failed)),
    ("results", .arr (results.map (·.toJson)).toArray)]

/-- The line naming a result; for one that passed, only if `passes`. A skipped one always has
its line. -/
def line (r : Result) (passes : Bool := false) : Option String :=
  match r.status with
  | .passed => if passes then some s!"ok ({r.kind.label}) {r.name}" else none
  | .bounded => some s!"BOUNDED ({r.kind.label}) {r.name}"
  | .skipped => some s!"SKIPPED ({r.kind.label}) {r.name}"
  | .failed => some s!"FAIL ({r.kind.label}) {r.name}"

/-- What the runner prints as text: each result's detail and a line naming it, then the counts,
and after them a line saying that tests did not run when any was skipped, so that a run of
passes and skips does not read as a full run. A result that passed gets its line only if
`passes`, for a long list. The first `shown` results were printed already. -/
def render (results : List Result) (shown : Nat := 0) (passes : Bool := true) : String :=
  let each := (results.drop shown).flatMap fun r =>
    (if r.detail.isEmpty then [] else [r.detail]) ++ (line r passes).toList
  let counts := s!"{count results .passed} passed, {count results .bounded} bounded, \
    {count results .skipped} skipped, {count results .failed} failed"
  let unrun := if count results .skipped = 0 then [] else
    [s!"{count results .skipped} did not run: LANES_REQUIRE naming what they need, or all, makes that a failure"]
  "\n".intercalate (each ++ [counts] ++ unrun)

def wantsJson (args : List String) : Bool :=
  args.contains "--json"

initialize skips : IO.Ref (Array (String × Need)) ← IO.mkRef #[]

/-- Say that the test `name` did not run for want of `need`. `report` adds it to the results:
it is the test's whole answer, so that a run cannot count it as passed. -/
def skip (name : String) (need : Need) : IO (List (String × Bool)) := do
  skips.modify (·.push (name, need))
  return []

/-- Print the results with `print`, as JSON if `args` holds `--json` and as text otherwise
(`render`), and return the exit code. -/
def print (args : List String) (results : List Result) (shown : Nat := 0)
    (passes : Bool := true) (print : String → IO Unit := IO.println) : IO UInt32 := do
  print (if wantsJson args then (toJson results).compress else render results shown passes)
  (← IO.getStdout).flush
  return exitCode results

/-- `print` the results and the tests `skip` recorded, each a failure if `LANES_REQUIRE` names
what it needs. -/
def report (args : List String) (results : List Result) (shown : Nat := 0)
    (passes : Bool := true) (own : List String := []) (print : String → IO Unit := IO.println) :
    IO UInt32 := do
  let skipped := Result.ofSkips (← IO.getEnv "LANES_REQUIRE") (← skips.get).toList own
  Testing.print args (results ++ skipped) shown passes print

/-- What Lake printed, without its `trace:` lines, which give each command it ran. -/
def messages (output : String) : String :=
  "\n".intercalate ((output.trimAscii.toString.splitOn "\n").filter (!·.startsWith "trace:"))

/-- Build `modules` with `lake build --wfail`, so that a `sorry`, which is only a warning, fails
too: a result of kind `proof` named `name`. A test driver builds them first, then runs its tests
and model checks, which do not import the modules, so a broken proof does not stop them. -/
def build (name : String) (modules : List String) (kind : Kind := .proof) : IO Result := do
  try
    let out ← IO.Process.output { cmd := "lake", args := #["build", "--wfail"] ++ modules.toArray }
    let ok := out.exitCode == 0
    return .ofBool kind name ok (if ok then "" else messages (out.stdout ++ out.stderr))
  catch e =>
    return .ofBool kind name false s!"`lake build` did not start: {e}"

/-- A part of a test program, which `run` runs at its turn: a build, tests, or checks. It is an
action, not a value, because Lean computes a value declared at the top level as the program
starts, before the build that is to come first; so a test program declares its tests and checks
as actions (`IO`), and each runs when `run` reaches it. -/
structure Step where
  run : IO (List Result)

namespace Step

/-- `build` as a step: the modules built with warnings as errors. -/
def build (name : String) (modules : List String) (kind : Kind := .proof) : Step :=
  ⟨return [← Testing.build name modules kind]⟩

/-- Named tests, each passed or failed, run in order. -/
def tests (tests : List (IO (List (String × Bool)))) : Step :=
  ⟨return Result.tests (← tests.flatMapM id)⟩

/-- Checks, such as model checks (`Result.check`), run in order. -/
def checks (checks : List (IO Result)) : Step :=
  ⟨checks.mapM id⟩

/-- Results of any kind. -/
def results (results : IO (List Result)) : Step :=
  ⟨results⟩

end Step

/-- Run `steps` in order and `report` their results: the proofs built first, then the tests, then
the model checks, so that a broken proof is said before a long search runs. A step's pure work,
such as a search inside a check's action, is computed when the step runs: a closed term the
compiler lifts out of an action is computed at its first use, not as the program starts
(`LanesTests/Testing.lean` checks it). -/
def run (args : List String) (steps : List Step) (shown : Nat := 0) (passes : Bool := true)
    (own : List String := []) (print : String → IO Unit := IO.println) : IO UInt32 := do
  report args (← steps.flatMapM (·.run)) shown passes own print

end Lanes.Testing
