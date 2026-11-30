/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lanes
import Lanes.Services.Postgres
import Tests.Fixtures.Todo
import Tests.PostgresLive
import Tests.PostgresTls

/-!
The to-do list of `Tests/Fixtures/Todo.lean` on a real PostgreSQL, when `LANES_POSTGRES` names
one, its calls run by the store as an adapter (`Calls.handler`), signed in with SCRAM, and over
TLS with the certificate verified when `LANES_POSTGRES_TLS` names the same server. It drops
the table `todos` and the sequence `lanes_ids` and forgets its migrations (`Postgres.Typed.reset`),
then starts as an application does (`Db.Store.start`): the migrations of
`Tests/Fixtures/todos/postgres/` not yet run, under a lock, and a check that the tables and the
sequence are the ones declared. Its pool has one connection, so its ids are of one block, in
order, from 1; every call takes one, so the add that finds its title takes 3 and the next to-do
is 4.
-/

namespace Tests.PostgresTodo

open Lanes Tests.Fixtures.Todo Std.Async

/-- The sequence the to-dos' ids are drawn from, which the migration creates. -/
def ids : Postgres.Sql.Sequence := {}

def requests : List Request :=
  [.add 7 "milk", .add 7 "eggs", .add 7 "milk", .add 8 "milk", .complete 7 2, .list 7]

def expected : List (Nat × Answer) :=
  [(0, .added 1), (1, .added 2), (2, .existing 1), (3, .added 4), (4, .done),
   (5, .list [{ id := 2, owner := 7, title := "eggs", done := true }, { id := 1, owner := 7, title := "milk" }])]

def answersOf (calls : Db.Calls (program true)) : IO (List (Nat × Answer)) := do
  let answered : Array (IO.Promise (Option Answer)) ← requests.toArray.mapM fun _ => IO.Promise.new
  let run : Async (List (Nat × Answer)) := do
    let rt ← Cores.Runtime.startWith (system {}) {} fun input out => do
      match out with
      | .answered n a => if let some p := answered[n]? then p.resolve (some a)
      | .gaveUp n => if let some p := answered[n]? then p.resolve none
      | .call _ => calls.handler port input out
    -- One at a time, so that the answers are in order.
    let mut answers := []
    for (r, n) in requests.zip (List.range requests.length) do
      rt.input (.request n r)
      let some p := answered[n]? | break
      let got ← Async.race (await p) (do Std.Async.sleep 10000; return none)
      if let some a := got then answers := answers ++ [(n, a)]
    rt.stop
    return answers
  run.block

def live : IO (List (String × Bool)) := do
  let some (host, port) ← Tests.PostgresLive.server
    | Lanes.Testing.skip "postgres to-dos" .postgres
  let cfg := match ← Tests.PostgresTls.server with
    | some (tlsPort, certs) =>
      { Tests.PostgresTls.connection tlsPort (.file s!"{certs}/ca.pem") (user := "lanes_scram")
          (password := "scram-pw") with host := "localhost" }
    | none => Tests.PostgresLive.config host port "lanes_scram" (some "scram-pw")
  let migrations ← Postgres.Typed.readMigrations "Tests/Fixtures/todos/postgres"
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

end Tests.PostgresTodo
