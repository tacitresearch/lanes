/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lanes
import Lanes.Services.Postgres
import LanesTests.PostgresLive

/-!
A migration that ran may not change: each arm of `Postgres.Sql.plan` and the core's `Db.Migration.plan` it calls, and `Typed.migrateOnce` on
a real PostgreSQL when `LANES_POSTGRES` names one, in a schema of its own. There a table from
before the hash column gets the column and its hashes at the first start, an edited migration
refuses every start that follows and runs nothing, and the text that ran starts again.
-/

namespace LanesTests.PostgresMigrations

open Lanes Lanes.Postgres Std.Async

def one : String × String := ("0001_a.sql", "CREATE TABLE lanes_mig_a (id bigint PRIMARY KEY);\n")
def two : String × String := ("0002_b.sql", "CREATE TABLE lanes_mig_b (id bigint PRIMARY KEY);\n")
def edited : String × String := ("0001_a.sql", "CREATE TABLE lanes_mig_a (id bigint PRIMARY KEY, n bigint);\n")

def hashed : List String := ["name", "sha256"]

def row (name : String) (hash : Option String) : List (Option String) := [some name, hash]

def tests : List (String × Bool) :=
  [ ("migrations: the core plan takes the store's hash, and refuses or runs as PostgreSQL's does",
      Db.Migration.plan String.toUpper [("0001_a.sql", some "X;")] [("0001_a.sql", "x;"), two]
          == .run [] [two]
        && Db.Migration.plan String.toUpper [("0001_a.sql", some "x;")] [("0001_a.sql", "x;")]
          == .refused [Db.Migration.editedMessage "0001_a.sql"]),
    ("migrations: the hash of a text is its SHA-256 in lowercase hex",
      Sha256.hexOf "" == "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"),
    ("migrations: none recorded, every migration runs, in the order of their names",
      Sql.plan hashed [] [two, one] == .run true [] [one, two]),
    ("migrations: one recorded with the hash of its text does not run again",
      Sql.plan hashed [row one.1 (some (Sha256.hexOf one.2))] [two, one] == .run true [] [two]),
    ("migrations: one recorded without a hash gets the hash of its text, and does not run again",
      Sql.plan hashed [row one.1 none] [one, two] == .run true [(one.1, Sha256.hexOf one.2)] [two]),
    ("migrations: a table without the hash column gets it, and each row the hash of its text",
      Sql.plan ["name"] [[some one.1]] [one, two] == .run false [(one.1, Sha256.hexOf one.2)] [two]),
    ("migrations: one recorded with the hash of another text refuses the start, and nothing runs",
      Sql.plan hashed [row one.1 (some (Sha256.hexOf one.2))] [edited, two]
        == .refused [Db.Migration.editedMessage one.1]),
    ("migrations: the migrations refused are named in the order of their names",
      Sql.plan hashed [row two.1 (some "00"), row one.1 (some "00")] [two, one]
        == .refused [Db.Migration.editedMessage one.1, Db.Migration.editedMessage two.1]),
    ("migrations: a row without a name refuses the start",
      Sql.plan hashed [[none, some "00"]] [one] == .refused ["lanes_migrations holds a row without a name"]),
    ("migrations: one recorded that is not among the migrations is left as it is",
      Sql.plan hashed [row "0000_gone.sql" (some "00")] [one] == .run true [] [one]),
    ("migrations: the refusal names the migration and says a change is a new migration",
      Db.Migration.editedMessage one.1 == "migration 0001_a.sql is not the text that ran: a migration that \
        ran may not change, so make the change a new migration"),
    ("migrations: a run adds the hash column only when it is missing",
      (Sql.Plan.steps false [] []).map (·.2.1) == ["ALTER TABLE lanes_migrations ADD COLUMN sha256 text COLLATE \"C\""]
        && Sql.Plan.steps true [] [] == []),
    ("migrations: a run records each migration with its hash, after its statements",
      Sql.Plan.steps true [("0000_old.sql", "ab")] [one] ==
        [("0000_old.sql", "UPDATE lanes_migrations SET sha256 = $2 WHERE name = $1", [some "0000_old.sql", some "ab"]),
         ("0001_a.sql: CREATE TABLE lanes_mig_a (id bigint PRIMARY KEY);",
           "CREATE TABLE lanes_mig_a (id bigint PRIMARY KEY);", []),
         ("0001_a.sql", "INSERT INTO lanes_migrations (name, sha256) VALUES ($1, $2)",
           [some "0001_a.sql", some (Sha256.hexOf one.2)])]) ]

def recorded (s : Session) : Async (List (List (Option String))) := do
  match ← s.exec (.statement { sql := "SELECT name, sha256 FROM lanes_migrations ORDER BY name" }) with
  | .rows r => return r.rows
  | _ => return []

def made (s : Session) (table : String) : Async Bool := do
  match ← s.exec (.statement { sql := "SELECT to_regclass($1)::text", params := [some table] }) with
  | .rows r => return r.rows == [[some table]]
  | _ => return false

def lockTaken (cfg : Client.Config) : IO Bool := do
  let .ok other ← (connect cfg).block | return false
  let sql := s!"SELECT pg_try_advisory_lock({Typed.migrationsLock}), pg_advisory_unlock_all()"
  let reply ← (other.exec (.statement { sql })).block
  (other.close).block
  return match reply with
    | .rows r => r.rows.head?.bind (·.head?) == some (some "t")
    | _ => false

def notOwnerStarts (cfg : Client.Config) : IO (List String) := do
  let .ok s ← (connect cfg).block | return ["connects"]
  discard <| (s.exec (.statement { sql := "SET search_path TO lanes_mig" })).block
  let errors ← (Typed.migrateOnce s [one, two]).block
  (s.close).block
  return errors

def live : IO (List (String × Bool)) := do
  let some (host, port) ← LanesTests.PostgresLive.server
    | return ← Lanes.Testing.skip "postgres migrations" .postgres
  let cfg := LanesTests.PostgresLive.config host port "lanes_trust" none
  let .ok s ← (connect cfg).block | return [("postgres migrations: connects", false)]
  let run := fun (sql : String) => discard <| (s.exec (.statement { sql })).block
  for sql in ["DROP SCHEMA IF EXISTS lanes_mig CASCADE", "CREATE SCHEMA lanes_mig",
      "SET search_path TO lanes_mig",
      "CREATE TABLE lanes_migrations (name text COLLATE \"C\" NOT NULL PRIMARY KEY)",
      "CREATE TABLE lanes_mig_a (id bigint PRIMARY KEY)",
      "INSERT INTO lanes_migrations (name) VALUES ('0001_a.sql')"] do
    run sql
  let first ← (Typed.migrateOnce s [one, two]).block
  let afterFirst ← (recorded s).block
  let refused ← (Typed.migrateOnce s [edited, two, ("0003_c.sql", "CREATE TABLE lanes_mig_c (id bigint);\n")]).block
  let lockFree ← lockTaken cfg
  let again ← (Typed.migrateOnce s [edited]).block
  let madeC ← (made s "lanes_mig_c").block
  let same ← (Typed.migrateOnce s [one, two]).block
  let afterSame ← (recorded s).block
  for sql in ["GRANT USAGE, CREATE ON SCHEMA lanes_mig TO lanes_clear",
      "GRANT SELECT, INSERT, UPDATE ON lanes_migrations TO lanes_clear"] do
    run sql
  let notOwner ← notOwnerStarts (LanesTests.PostgresLive.config host port "lanes_clear" (some "clear-pw")
    (allowCleartext := true) (legacy := true))
  run "DROP SCHEMA lanes_mig CASCADE"
  (s.close).block
  let hashed := [[some one.1, some (Sha256.hexOf one.2)], [some two.1, some (Sha256.hexOf two.2)]]
  return [
    ("postgres migrations: a table from before the hash column gets its hashes at the first start, \
      and the new migration runs", first.isEmpty && afterFirst == hashed),
    ("postgres migrations: an edited migration refuses the start, naming it",
      refused == [Db.Migration.editedMessage one.1]),
    ("postgres migrations: a refused start leaves no transaction open", lockFree),
    ("postgres migrations: it refuses every start after, alike", again == [Db.Migration.editedMessage one.1]),
    ("postgres migrations: a refused start runs no migration", !madeC),
    ("postgres migrations: a role that does not own the table starts", notOwner.isEmpty),
    ("postgres migrations: the text that ran starts again, and nothing is recorded twice",
      same.isEmpty && afterSame == hashed) ]

end LanesTests.PostgresMigrations
