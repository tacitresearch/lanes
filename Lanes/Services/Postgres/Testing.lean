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

/-- The server `host:port` names, as `scripts/with-postgres` starts it: `user` (`lanes_trust`) on
`database` (`lanes_test`), without TLS. -/
def ofHostPort? (spec : String) (user : String := "lanes_trust") (database : String := "lanes_test")
    (password : Option String := none) : Option Client.Config :=
  match spec.splitOn ":" with
  | [host, port] =>
    (port.toNat?.filter (· < 65536)).bind fun p =>
      if host.isEmpty then none
      else some { host, port := p.toUInt16, sslmode := .disable,
                  conn := { user, database, password := password.map Secret.mk } }
  | _ => none

/-- The server `spec` names: `host:port` (`ofHostPort?`, as `PGUSER`, `PGDATABASE` and
`PGPASSWORD` name the user, the database and the password when set), or a `postgresql://` URI or
libpq `keyword=value` pairs, read as `Client.fromEnv` reads them. -/
def config (spec : String) : IO (Except String Client.Config) := do
  let user := (← IO.getEnv "PGUSER").getD "lanes_trust"
  let database := (← IO.getEnv "PGDATABASE").getD "lanes_test"
  if let some cfg := ofHostPort? spec user database (← IO.getEnv "PGPASSWORD") then return .ok cfg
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
