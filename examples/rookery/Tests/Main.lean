import Tests.Fixtures
import Tests.Web
import Tests.Service
import Tests.Live
import Lanes.Services.Postgres
import Lanes.Services.Postgres.Testing

/-! # Test runner (`lake test`) for rookery: the proofs and their axiom gate built, the router in
`Loopback`, the server on memory, SQLite and PostgreSQL (when `LANES_POSTGRES` is set), then the
model checks and the counterexample search (`Tests/Service.lean`). -/

namespace Rookery.Check

open Lanes Lanes.Db Rookery ServiceTests

/-- The embedded live tests, in a directory of their own that is removed after. -/
def liveEmbedded : IO (List (String × Bool)) := do
  let dir ← IO.FS.createTempDir
  try Rookery.Live.runEmbedded dir
  finally IO.FS.removeDirAll dir

/-- The live tests on PostgreSQL, when `LANES_POSTGRES` names a server. -/
def livePostgres : IO (List (String × Bool)) :=
  Postgres.Testing.withReset "rookery on PostgreSQL" RookeryDb.schema migrations Rookery.Live.run

/-- `lake test`: the proofs built, then the tests, then the model checks and the search (D7), each
when its turn comes; or `lake exe check find` for the search alone. -/
def main (args : List String) : IO UInt32 := do
  if let ["--startup-probe", mode] := args then return ← Rookery.Live.probe mode
  if let some find := Find.command args searches then return ← find
  Testing.run args
    [ .build "the proofs and their axiom gate" ["Proofs.Axioms"],
      .tests (RouterTests.tests ++ [liveEmbedded, livePostgres]),
      .checks modelChecks,
      .searches searches ]

end Rookery.Check

def main (args : List String) : IO UInt32 := Rookery.Check.main args
