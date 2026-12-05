/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lanes
import Lanes.Services.Postgres
import LanesTests.Fixtures.Todo
import LanesTests.PostgresLive
import LanesTests.PostgresTls

/-!
The to-do list of `LanesTests/Fixtures/Todo.lean` on a real PostgreSQL, when `LANES_POSTGRES` names
one, its calls run by the store as an adapter (`Calls.handler`), signed in with SCRAM, and over
TLS with the certificate verified when `LANES_POSTGRES_TLS` names the same server. It drops
the table `todos` and the sequence `lanes_ids` and forgets its migrations (`Postgres.Typed.reset`),
then starts as an application does (`Db.Store.start`): the migrations of
`LanesTests/Fixtures/todos/postgres/` not yet run, under a lock, and a check that the tables and the
sequence are the ones declared. Its pool has one connection, so its ids are of one block, in
order, from 1; every call takes one, so the add that finds its title takes 3 and the next to-do
is 4.
-/

namespace LanesTests.PostgresTodo

open Lanes LanesTests.Fixtures.Todo Std.Async

/-- The sequence the to-dos' ids are drawn from, which the migration creates. -/
def ids : Postgres.Sql.Sequence := {}

def requests : List Request :=
  [.add 7 "milk", .add 7 "eggs", .add 7 "milk", .add 8 "milk", .complete 7 2, .list 7]

def expected : List (Nat × Answer) :=
  [(0, .added 1), (1, .added 2), (2, .existing 1), (3, .added 4), (4, .done),
   (5, .list [{ id := 2, owner := 7, title := "eggs", done := true }, { id := 1, owner := 7, title := "milk" }])]

def answersOf (calls : Db.Calls (program true)) : IO (List (Nat × Answer)) := do
  let mut answers := []
  for (r, n) in requests.zip (List.range requests.length) do
    if let .committed a ← (calls.call r).block then
      answers := answers ++ [(n, a)]
  return answers

def live : IO (List (String × Bool)) := do
  let some (host, port) ← LanesTests.PostgresLive.server
    | Lanes.Testing.skip "postgres to-dos" .postgres
  let cfg := match ← LanesTests.PostgresTls.server with
    | some (tlsPort, certs) =>
      { LanesTests.PostgresTls.connection tlsPort (.file s!"{certs}/ca.pem") (user := "lanes_scram")
          (password := "scram-pw") with host := "localhost" }
    | none => LanesTests.PostgresLive.config host port "lanes_scram" (some "scram-pw")
  let migrations ← Postgres.Typed.readMigrations "LanesTests/Fixtures/todos/postgres"
  let dropped ← (Postgres.Typed.reset cfg schema (migrations.map Prod.fst) [ids]).block
  unless dropped.isEmpty do return [(s!"postgres to-dos: the tables are dropped: {dropped}", false)]
  let database : Postgres.Database :=
    { pool := ← Postgres.Pool.new cfg { max := 1 }, migrations
      source := some (← Postgres.Typed.Source.new ids) }
  match ← (Db.Store.start database (program true)).block with
  | .error problems => return [(s!"postgres to-dos: the program starts: {problems}", false)]
  | .ok calls =>
    let answers ← answersOf calls
    return [("postgres to-dos: adds, a title twice, a completion and a list, answered in order", answers == expected)]

end LanesTests.PostgresTodo
