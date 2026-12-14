/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Services.Postgres.Migration
public import Lanes.Services.Postgres.IO.Database
public import Lanes.Testing.Run

/-! PostgreSQL's test kit, which no binary that serves links: a migration's SQL against its
function (`Postgres.runMigration`), the server a test runs against (`Postgres.Testing.withServer`),
and that server cleared of an application's tables and migrations first (`Postgres.Testing.withReset`).

Use `Postgres.Testing.withReset` for an application's tests on PostgreSQL. Instead of: `withServer`
with a reset of the tables, the id sequence and the migrations' records copied into each
application.
-/

@[expose] public section

namespace Lanes.Postgres.Testing

/-- The host and port of `host:port`, or of `[address]:port` for an IPv6 address, with the port
in `1..65535`. -/
def hostPort? (spec : String) : Option (String × UInt16) := do
  let (host, port) ← match spec.toList with
    | '[' :: rest =>
      match (String.ofList rest).splitOn "]:" with
      | [address, port] => if address.contains ':' then some (address, port) else none
      | _ => none
    | _ =>
      match spec.splitOn ":" with
      | [host, port] => some (host, port)
      | _ => none
  if host.isEmpty || host.contains '[' || host.contains ']' then none
  let p ← port.toNat?
  if p = 0 ∨ 65535 < p then none
  return (host, p.toUInt16)

/-- The server at `host` and `port` as `scripts/with-postgres` starts it: the user `lanes_trust` on
the database `lanes_test`, without TLS or a password, whatever the shell's `PG*` variables say. -/
def trust (host : String) (port : UInt16) : Client.Config :=
  { host, port, sslmode := .disable, conn := { user := "lanes_trust", database := "lanes_test" } }

/-- The server `host:port` (or `[address]:port`) names, as `scripts/with-postgres` starts it
(`trust`). -/
def ofHostPort? (spec : String) : Option Client.Config :=
  (hostPort? spec).map fun (host, port) => trust host port

/-- The server `spec` names, the one reader of `LANES_POSTGRES` for tests and benchmarks:
`host:port` (`ofHostPort?`), or a `postgresql://` URI or libpq `keyword=value` pairs, read as
`Client.fromEnv` reads them, the `PG*` variables filling in what they leave out. The whole
configuration is kept: its user, password, database and TLS as well as its address. -/
def config (spec : String) : IO (Except String Client.Config) := do
  if let some cfg := ofHostPort? spec then return .ok cfg
  if (spec.splitOn "://").length > 1 || (spec.splitOn "=").length > 1 then
    try return .ok (← Client.fromEnv spec)
    catch e => return .error (toString e)
  return .error "LANES_POSTGRES is host:port, [address]:port, a postgresql:// URI, or libpq keyword=value pairs"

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

/-- `test` against the server `LANES_POSTGRES` names (`withServer`), cleared first for an
application of `schema` and `migrations`: their tables and the id sequence dropped and the
migrations forgotten (`Postgres.reset`), so a `Database.open` of the test runs every migration
afresh. A reset that fails fails the test `name`. Use it instead of `withServer` with a reset of the
tables, the id sequence and the migrations' records copied into each application's tests. -/
def withReset (name : String) (schema : Db.Sql.Schema) (migrations : List Db.Migration)
    (test : Client.Config → IO (List (String × Bool))) : IO (List (String × Bool)) :=
  withServer name fun cfg => do
    let errors ← (Database.once cfg (reset schema (migrations.map (·.name)) [{}])).block
    unless errors.isEmpty do return [(s!"{name}: the database is reset: {errors}", false)]
    test cfg

end Lanes.Postgres.Testing
