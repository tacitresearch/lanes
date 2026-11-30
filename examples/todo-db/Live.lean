/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lanes
import Lanes.Services.Postgres
import TodoDb

/-!
The to-do list on a real PostgreSQL (`Postgres.Database`), its calls run by the store as an
adapter (`Calls.handler`), connected as libpq's variables say (`Postgres.Client.fromEnv`). For
a server set up by `scripts/postgres-test-server` on port 5433:

```bash
PGHOST=localhost PGPORT=5433 PGUSER=lanes_scram PGPASSWORD=scram-pw PGDATABASE=lanes_test \
  lake exe todoLive
```

It drops the table `todos` and the sequence `lanes_ids`, and forgets its migrations
(`Postgres.Typed.reset`), then starts the program as an application does
(`Db.Store.start`), which sets the database up: the migrations of `migrations/` not yet run, under a lock, and a
check that the tables are the ones `TodoDb.schema` declares and the sequence the one `ids`
declares. It adds three to-dos, one of them twice, completes one and lists the user's, each
request sent once the one before is answered. Its pool has one connection, so its ids are of
one block, in order: the sequence's, from 1. Every call takes one whether it adds a to-do or
not: the add that finds its title takes 3, so the next to-do is 4. Without `PGHOST` it says so
and exits 1.
-/

open Lanes TodoDb Std.Async

/-- The sequence the to-dos' ids are drawn from, which the migration creates. -/
def ids : Postgres.Sql.Sequence := {}

def main : IO UInt32 := do
  if (← IO.getEnv "PGHOST").isNone then
    IO.println "PGHOST is not set: no server to run against"; return 1
  let cfg ← Postgres.Client.fromEnv
  let migrations ← Postgres.Typed.readMigrations "migrations"
  let dropped ← (Postgres.Typed.reset cfg schema (migrations.map Prod.fst) [ids]).block
  unless dropped.isEmpty do IO.println s!"{dropped}"; return 1
  let database : Postgres.Database :=
    { pool := ← Postgres.Pool.new cfg { max := 1 }, migrations
      source := some (← Postgres.Typed.Source.new ids) }
  let calls ← match ← (Db.Store.start database (program true)).block with
    | .ok calls => pure calls
    | .error problems => IO.println s!"{problems}"; return 1
  let requests := [Request.add 7 "milk", .add 7 "eggs", .add 7 "milk", .add 8 "milk", .complete 7 2, .list 7]
  -- What each request was answered, `none` if it was given up.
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
  let answers ← run.block
  for (n, a) in answers do IO.println s!"{n}: {repr a}"
  let expected : List (Nat × Answer) :=
    [(0, .added 1), (1, .added 2), (2, .existing 1), (3, .added 4), (4, .done),
     (5, .list [{ id := 2, owner := 7, title := "eggs", done := true }, { id := 1, owner := 7, title := "milk" }])]
  return if answers == expected then 0 else 1
