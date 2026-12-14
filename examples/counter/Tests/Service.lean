import Lanes.Check
import Lanes.Testing
import Counter.Model

/-! The pure checks of `counter`: the model check of `service` (requests through `Web.router`,
with a crash and store calls failed and not answered), and the typed counterexample search of
`cmdHandler` (`Find.Db`). `Proofs/Checked.lean` proves the theorem is of these runs. -/

namespace Counter.ServiceTests

open Lanes Lanes.Db Lanes.Check Counter

/-- A limit low enough that the checks reach it. -/
def config : Config := { limit := 2 }

/-- The origin the tests' server is configured with and their requests come from. -/
def testOrigin : String := "http://127.0.0.1"

/-- What the model check runs: three increments from the page's origin, one from another, and a
read of the page, with a crash and a store call failed and one not answered. -/
def checked : Service.Closed Http.Request CounterDb CounterError Nat :=
  let origins := List.replicate 3 testOrigin ++ ["https://evil.example"]
  let requests := Web.Routes.increment.requests [()] [()] (origins.map fun o => [("origin", o)])
    ++ Web.Routes.home.requests [()] [()]
  service config testOrigin requests { crashes := 1, storeFails := 1, storeUnknowns := 1 }

instance : DecidableEq State := Service.instDecidableEqState
instance : BEq State := instBEqOfDecidableEq

set_option compiler.extract_closed false in
/-- The model check of `checked` against `properties`. A function, so that it runs when `main`
calls it, after the build and the tests, not as the program starts. -/
def modelCheck (_ : Unit) : Testing.Result :=
  let report := Check.search (Service.model checked) (properties config) { states_max := 250000 }
    Service.Label.kind
  .check "counter in the service model: no request takes the count past the limit, with a crash \
    and calls to the store failed and not answered" report (report.render (fun _ => "") reprStr)

/-- Databases of up to two counts, under `mainKey` and another name, each from below zero to
past the limit. -/
def candidateDbs : List CounterDb :=
  let rows := [mainKey, "other"].flatMap fun n =>
    ([-1, 0, 1, 2, 3] : List Int64).map fun v => (n, ({ name := n, value := v } : Count))
  (Find.Db.tableMaps rows 2).map fun m => { counts := m }

/-- The counterexample search: from each candidate database `within` holds of, no increment
leaves one it does not (`lake exe check find` runs it alone). -/
def searches : List Find.Search :=
  let problem : Find.Db.Problem CounterDb Unit Count CounterError := {
    handler := fun _ () => (cmdHandler config).run .increment
    invariants := [within config]
    dbs := candidateDbs
    requests := [()]
    kinds := ["increment"]
    kind := fun () => "increment"
    showState := fun db => db.counts.entries.map fun (k, c) => s!"{k} = {c.value}"
  }
  [problem.toSearch "every command keeps every count within the limit"]

end Counter.ServiceTests
