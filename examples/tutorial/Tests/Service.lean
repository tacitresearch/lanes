import Lanes.Check
import Lanes.Testing
import Potluck.Model

/-! The pure checks of `potluck`: the model check of `service` (requests through `Web.router`,
with a crash and store calls failed and not answered), and the typed counterexample search of
`cmdHandler` (`Find.Db`). `Proofs/Checked.lean` proves the theorem is of these runs. -/

namespace Potluck.ServiceTests

open Lanes Lanes.Db Lanes.Check Potluck

/-- Two seats, few enough that the checks fill them. -/
def config : Config := { seats := ⟨2, by decide⟩ }

/-- The origin the tests' server is configured with and their requests come from. -/
def testOrigin : String := "http://127.0.0.1"

/-- The short text `s`, which must be one. -/
def short (s : String) (h : Short.Valid s := by decide) : Short := ⟨s, h⟩

/-- A browser's post of the sign-up form, without htmx, from `origin`. -/
def signUpRequest (name dish : String) (origin := testOrigin) : Http.Request :=
  Web.Routes.signUp.formRequest () () [("name", name), ("dish", dish)] [("origin", origin)]

/-- What the model check runs: three guests signing up for two seats and one from another
origin, with a crash and a store call failed and one not answered. -/
def checked : Service.Closed Http.Request PotluckDb PotluckError Nat :=
  service config testOrigin
    [ signUpRequest "Ada" "bread", signUpRequest "Bo" "soup", signUpRequest "Cy" "cake",
      signUpRequest "Eve" "pie" "https://evil.example" ]
    { crashes := 1, storeFails := 1, storeUnknowns := 1 }

instance : DecidableEq State := Service.instDecidableEqState
instance : BEq State := instBEqOfDecidableEq

/-- The model check of `checked` against `properties`. -/
def modelCheck : Testing.Result :=
  let report := Check.search (Service.model checked) (properties config) { states_max := 250000 }
    Service.Label.kind
  .check "potluck in the service model: no request seats more guests than there are seats, with \
    a crash and calls to the store failed and not answered" report (report.render (fun _ => "") reprStr)

/-- Guest lists of up to three guests, the seats or one more. -/
def candidateDbs : List PotluckDb :=
  let rows := [short "a", short "b", short "c"].map fun name =>
    (name, ({ name, dish := short "soup" } : Guest))
  (Find.Db.tableMaps rows 3).map fun m => { guests := m }

/-- The counterexample search: from each candidate database `seated` holds of, no sign-up leaves
one it does not (`lake exe check find` runs it alone). -/
def searches : List Find.Search :=
  let problem : Find.Db.Problem PotluckDb Guest Guest PotluckError := {
    handler := fun _ guest => (cmdHandler config).run (.signUp guest)
    invariants := [seated config]
    dbs := candidateDbs
    requests := [{ name := short "a", dish := short "pie" }, { name := short "d", dish := short "tea" }]
    kinds := ["signUp"]
    kind := fun _ => "signUp"
    showState := fun db => db.guests.entries.map fun (k, g) => s!"{k.val}: {g.dish.val}"
  }
  [problem.toSearch "every command keeps the guests within the seats"]

end Potluck.ServiceTests
