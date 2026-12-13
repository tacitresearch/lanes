/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Services.Postgres.Migration
public import Lanes.Services.Postgres.IO.Engine
public import Lanes.Testing.Run

/-! PostgreSQL's test kit, which no binary that serves links: a migration's SQL against its
function (`Postgres.runMigration`), and the server a test runs against (`Postgres.Testing.withServer`). -/

@[expose] public section

namespace Lanes.Postgres.Testing

/-- The server `host:port` names, as `scripts/with-postgres` starts it: the user `lanes_trust` on
the database `lanes_test`, without TLS or a password, whatever the shell's `PG*` variables say. -/
def ofHostPort? (spec : String) : Option Client.Config :=
  match spec.splitOn ":" with
  | [host, port] =>
    (port.toNat?.filter fun p => 0 < p ∧ p < 65536).bind fun p =>
      if host.isEmpty then none
      else some { host, port := p.toUInt16, sslmode := .disable,
                  conn := { user := "lanes_trust", database := "lanes_test" } }
  | _ => none

/-- The server `spec` names: `host:port` (`ofHostPort?`), or a `postgresql://` URI or libpq
`keyword=value` pairs, read as `Client.fromEnv` reads them, the `PG*` variables filling in what
they leave out. -/
def config (spec : String) : IO (Except String Client.Config) := do
  if let some cfg := ofHostPort? spec then return .ok cfg
  if (spec.splitOn "://").length > 1 || (spec.splitOn "=").length > 1 then
    try return .ok (← Client.fromEnv spec)
    catch e => return .error (toString e)
  return .error "LANES_POSTGRES is host:port, a postgresql:// URI, or libpq keyword=value pairs"

/-- `test` against the server `LANES_POSTGRES` names. With none named, the test `name` is skipped
for want of PostgreSQL (`Testing.skip`), which `LANES_REQUIRE=postgres` makes a failure; a value
`config` cannot read fails. -/
def withServer (name : String) (test : Client.Config → IO (List (String × Bool))) :
    IO (List (String × Bool)) := do
  let spec := (← IO.getEnv "LANES_POSTGRES").getD ""
  if spec.isEmpty then return ← Lanes.Testing.skip name .postgres
  match ← config spec with
  | .ok cfg => test cfg
  | .error why => return [(s!"{name}: {why}", false)]

end Lanes.Postgres.Testing
