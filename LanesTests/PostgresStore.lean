/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lanes
import Lanes.Services.Postgres
import LanesTests.PostgresLive

/-!
The typed store's driver (`Lanes/Services/Postgres/IO/Db.lean`) on a real PostgreSQL, when
`LANES_POSTGRES` names one. At `SERIALIZABLE` a call that conflicts with a transaction that
is committing is rolled back, and the driver waits (`Retry.backoff_ms`) before it tries again,
so that the other has committed. Tried again at once, every attempt meets it still committing,
and the call spends its attempts in a few milliseconds and fails: a request answered `503` while
nothing was wrong.

The other transaction here read one row and wrote another, and is prepared (`PREPARE
TRANSACTION`, which `scripts/postgres-test-server` allows), so PostgreSQL can no longer cancel
it: the call, which reads the row it wrote and writes the row it read, is the one rolled back.

The driver's counts (`Db.Counts`) are read after two calls at once that both read one row
before either writes it, so that one commits and a serialization failure rolls the other back:
once with attempts to spare, and once with one attempt each.

A transaction with no operation is answered without a connection: the store's pool here names
a port where nothing listens, and stays empty.

A call whose first statement the server refuses, sent with `BEGIN`, fails with the server's
SQLSTATE, and the next call on the pool commits.

A store whose `queries` names a request runs it in a read-only transaction. `modes` is a view of
one row that holds the server's `transaction_read_only`, so a `get` of it answers the access mode
of the transaction that asks: `on` for a request that is a query, `off` for the same read as a
request that is not. A write sent in a transaction begun as a query's is refused by the server
(`25006`); it is sent on a session, since no query holds one.

A call whose second statement passes `message_max` is not sent it: the call fails with `54000`
after one attempt, which is rolled back, and the next call on the pool's one connection commits.
A call whose reply passes `replyBytes_max` fails the same way.

An update is run in a `SERIALIZABLE` transaction and `pg_locks` read before it ends: `marks` has
two unique indexes, and the update holds a predicate lock on one only when it changes that
index's value.

A store on a pool of two connections holds what is left of two blocks of ids. Its calls, one
after another, take from the two in turn, each id once (`Ids.Supply`).
-/

namespace LanesTests.PostgresStore

open Lanes Lanes.Db Lanes.Postgres Std.Async

lanes_data structure Tally where
  name : String
  count : Int64
  deriving DecidableEq, Repr
  table tallies key name

/-- `a` set to one more than `b`. -/
def follow : Handler Unit Int64 where
  txn _ := do
    let b := ((← tallies.get [.text "b"]).map (·.count)).getD 0
    let _ ← tallies.upsert { name := "a", count := b + 1 }
    return b + 1

def exec (s : Session) (sql : String) : Async Reply :=
  s.exec (.statement { sql })

/-- How long the other transaction stays prepared: less than the driver's first waits together. -/
def held_ms : Nat := 30

/-- `follow` while a transaction that read `a` and wrote `b` is prepared, as a transaction is
while its `COMMIT` is written to disk, and committed `held_ms` later: the call's result, and
whether the other committed; `none` if the server allows no prepared transactions. -/
def againstCommitting (cfg : Client.Config) (store : Typed.Driver Unit Int64) :
    Async (Option (Result Int64 × Bool)) := do
  let .ok other ← connect cfg | return some (.failed .unavailable, false)
  discard <| other.exec (.begin .serializable)
  discard <| exec other "SELECT count FROM tallies WHERE name = 'a'"
  discard <| exec other "UPDATE tallies SET count = 7 WHERE name = 'b'"
  unless (← exec other "PREPARE TRANSACTION 'lanes_store_test'") matches .rows _ do
    other.close
    return none
  let call ← async (store.call ())
  Std.Async.sleep (.ofNat held_ms)
  let committed := (← exec other "COMMIT PREPARED 'lanes_store_test'") matches .rows _
  other.close
  return some (← await call, committed)

/-- One more in `a`, which `follow` left at 8: it reads the row, then writes it. -/
def add : Handler Unit Int64 where
  txn _ := do
    let a := ((← tallies.get [.text "a"]).map (·.count)).getD 0
    let _ ← tallies.upsert { name := "a", count := a + 1 }
    return a + 1

/-- Two calls of `store` at once, each of which has read `a` before either writes it: another
session holds the row until both wait for it, then lets go. The first to write commits, and the
other's write is a serialization failure. -/
def together (cfg : Client.Config) (store : Typed.Driver Unit Int64) :
    Async (List (Result Int64)) := do
  let .ok other ← connect cfg | return []
  discard <| other.exec (.begin .readCommitted)
  discard <| exec other "SELECT count FROM tallies WHERE name = 'a' FOR UPDATE"
  let calls ← [(), ()].mapM fun () => async (store.call ())
  for _ in [0:500] do
    if let .rows waiting ← exec other "SELECT count(*) >= 2 FROM pg_locks WHERE NOT granted" then
      if waiting.rows == [[some "t"]] then break
    Std.Async.sleep 10
  discard <| other.exec .rollback
  other.close
  calls.mapM (await ·)

lanes_data structure Mode where
  name : String
  readOnly : String
  deriving DecidableEq, Repr
  table modes key name

inductive Ask where
  | add
  | count
  | mode
  | modeOfTransaction
  deriving DecidableEq

def count : Query String := do
  return s!"{((← tallies.query.get [.text "a"]).map (·.count)).getD 0}"

def mode : Query String := do
  return ((← modes.query.get [.text "now"]).map (·.readOnly)).getD ""

def asked : Handler Ask String where
  txn
    | .add => do return s!"{← add.txn ()}"
    | .count => count.txn
    | .mode => mode.txn
    | .modeOfTransaction => mode.txn

def queries : Queries asked
  | .count => some ⟨count, fun _ => rfl⟩
  | .mode => some ⟨mode, fun _ => rfl⟩
  | .add | .modeOfTransaction => none

/-- The SQLSTATE the server answers a write with, in a transaction begun as a query's. -/
def writeInQuery (cfg : Client.Config) : Async (Option String) := do
  let .ok s ← connect cfg | return none
  discard <| s.exec (.begin (Sql.isolation true))
  let reply ← s.exec (.statement (Sql.statement (.upsert tallies.table (tallies.toRow ⟨"a", 0⟩))))
  discard <| s.exec .rollback
  s.close
  match reply with
  | .error fields => return some (Sql.sqlstate fields)
  | _ => return none

/-- Calls of transactions that have no operation, on a pool that can open no connection: the
results, and whether the pool stayed empty. -/
def unsent : Async (List (String × Bool)) := do
  let pool ← Pool.new { host := "127.0.0.1", port := 1, sslmode := .disable, timeout_ms := 500
                        conn := { user := "lanes", database := "lanes_test" } }
  let handler : Handler Bool Int64 := { txn := fun commits => if commits then pure 5 else .abort "no" }
  let counts ← Lanes.Db.Counts.new
  let store : Typed.Driver Bool Int64 := { pool, handler, counts := some counts, checkout_ms := 500 }
  let results ← [true, false].mapM store.call
  let empty := (← pool.state.get).size == 0
  return [("postgres store: a transaction with no operation is answered without a connection, and counted",
    results == [.committed 5, .failed (.aborted "no")] && empty
      && (← counts.read).get "all" == { calls := 2, attempts := 2, committed := 1, aborted := 1 })]

lanes_data structure Missing where
  name : String
  deriving DecidableEq, Repr
  table missingTallies key name

/-- A `get` of a table the database does not have, then `add`, on one pool. -/
def refusedFirst (pool : Pool) : Async (Result Bool × Result Int64) := do
  let missing : Typed.Driver Unit Bool :=
    { pool, handler := { txn := fun () => do return (← missingTallies.get [.text "a"]).isSome } }
  let refused ← missing.call ()
  let added ← ({ pool, handler := add } : Typed.Driver Unit Int64).call ()
  return (refused, added)

lanes_data structure Blob where
  name : String
  body : ByteArray
  deriving DecidableEq
  table blobs key name

/-- Read `a`, then insert a body of `size` bytes under its size: whether the name was free. -/
def keep : Handler Nat Bool where
  txn size := do
    let _ ← tallies.get [.text "a"]
    blobs.insert { name := s!"{size}", body := ⟨Array.replicate size 0⟩ }

/-- Calls of `keep` one after another on a pool of one connection whose replies hold at most
`replyBytes_max` bytes, and their counts. -/
def kept (cfg : Client.Config) (replyBytes_max : Nat) (sizes : List Nat) :
    Async (List (Result Bool) × Lanes.Db.Tally) := do
  let counts ← Lanes.Db.Counts.new
  let pool ← Pool.new { cfg with conn := { cfg.conn with replyBytes_max } } { max := 1 }
  let store : Typed.Driver Nat Bool := { pool, handler := keep, counts := some counts }
  let results ← sizes.mapM store.call
  return (results, (← counts.read).get "all")

def ids : Sql.Sequence := { name := "lanes_store_test_ids", block := 4 }

/-- The call's two ids. Its transaction has no operation, so the call takes no connection. -/
def given : Handler Unit (List Int64) where
  ids := 2
  txnAt c _ := .pure [c.id 0, c.id 1]

/-- What eight calls, one after another, are given on a pool of two connections. -/
def inTurn (cfg : Client.Config) : Async (List (Result (List Int64))) := do
  let db : Database := { pool := ← Pool.new cfg { max := 2 }, source := some (← Typed.Source.new ids) }
  let .ok calls ← Db.Store.start db ({ schema := [], handler := given } : Db.Program _ _)
    | return []
  (List.range 8).mapM fun _ => calls.call ()

lanes_data structure Mark where
  id : Int64
  name : String
  code : String
  note : String
  deriving DecidableEq, Repr
  table marks key id
    unique index byName on name
    unique index byCode on code

/-- An update of mark 1 to `name`, `code` and a new note, in a transaction of its own that is
rolled back: whether it wrote, and the predicate locks it then held on each unique index. -/
def updateLocks (s : Session) (name code : String) : Async (Option (Bool × String × String)) := do
  let locks (index : Nat) :=
    let name := Sql.quote (marks.table.name ++ "_" ++ ((marks.table.indexes[index]?.map (·.name)).getD ""))
    s!"SELECT count(*) FROM pg_locks WHERE pid = pg_backend_pid() AND mode = 'SIReadLock' AND relation = '{name}'::regclass"
  discard <| s.exec (.begin .serializable)
  let update ← s.exec (.statement (Sql.statement
    (.update marks.table [.int 1, .text name, .text code, .text "noted"])))
  let byName ← exec s (locks 0)
  let byCode ← exec s (locks 1)
  discard <| s.exec .rollback
  match update, byName, byCode with
  | .rows u, .rows n, .rows c =>
    match n.rows, c.rows with
    | [[some n]], [[some c]] => return some (u.rows.length == 1, n, c)
    | _, _ => return none
  | _, _, _ => return none

/-- Mark 1 is `("a", "x")` and mark 2 `("b", "y")`: an update of mark 1 that keeps both unique
values, one that changes its name, and one that takes mark 2's code. -/
def uniqueLocks (cfg : Client.Config) : Async (List (Option (Bool × String × String))) := do
  let .ok s ← connect cfg | return []
  discard <| exec s "INSERT INTO marks (id, name, code, note) VALUES (1, 'a', 'x', ''), (2, 'b', 'y', '')"
  let answers ← [("a", "x"), ("c", "x"), ("a", "y")].mapM fun (name, code) => updateLocks s name code
  s.close
  return answers

def reset (cfg : Client.Config) : Async (List String) := do
  match ← connect cfg with
  | .error _ => return ["cannot connect"]
  | .ok s =>
    discard <| exec s "ROLLBACK PREPARED 'lanes_store_test'"
    discard <| exec s "DROP TABLE IF EXISTS tallies"
    discard <| exec s "DROP TABLE IF EXISTS blobs"
    discard <| exec s "DROP TABLE IF EXISTS marks"
    discard <| exec s "DROP VIEW IF EXISTS modes"
    discard <| exec s s!"DROP SEQUENCE IF EXISTS {Sql.quote ids.name}"
    discard <| exec s "CREATE VIEW modes AS SELECT 'now'::text AS name, current_setting('transaction_read_only') AS read_only"
    let errors ← Typed.create s [tallies.table, blobs.table, marks.table] [ids]
    discard <| exec s "INSERT INTO tallies (name, count) VALUES ('a', 0), ('b', 0)"
    s.close
    return errors

def live : IO (List (String × Bool)) := do
  let unsent ← unsent.block
  let some (host, port) ← LanesTests.PostgresLive.server
    | return unsent ++ (← Lanes.Testing.skip "postgres store" .postgres)
  let cfg := LanesTests.PostgresLive.config host port "lanes_trust" none
  let errors ← (reset cfg).block
  unless errors.isEmpty do return [(s!"postgres store: the table is created: {errors}", false)]
  let pool ← Pool.new cfg
  let some (followed, otherCommitted) ← (againstCommitting cfg { pool, handler := follow }).block
    | return unsent ++ (← Lanes.Testing.skip "postgres store" .postgresPrepared)
  let counts ← Lanes.Db.Counts.new
  let retried ← (together cfg { pool, handler := add, kind := fun _ => "add", counts := some counts }).block
  let once ← (together cfg
    { pool, handler := add, kind := fun _ => "once", counts := some counts, attempts_max := 1 }).block
  let store : Typed.Driver Ask String :=
    { pool, handler := asked, queries, kind := fun q => if q matches .count then "count" else "asked", counts := some counts }
  let answers ← ([Ask.add, .count, .mode, .modeOfTransaction].mapM store.call).block
  let refused ← (writeInQuery cfg).block
  let (refusedFirst, addedAfter) ← (refusedFirst pool).block
  let inTurn ← (inTurn cfg).block
  let (large, largeCounted) ←
    (kept { cfg with conn := { cfg.conn with message_max := 2048 } } cfg.conn.replyBytes_max [1500, 16, 16]).block
  let (overRow, overRowCounted) ← (kept cfg cfg.conn.replyBytes_max [600000, 17]).block
  let (long, longCounted) ← (kept cfg 8 [32, 32]).block
  let uniqueLocks ← (uniqueLocks cfg).block
  let counted ← counts.read
  let page := Metrics.render (← counts.metrics)
  return unsent ++ [
    ("postgres store: a first statement the server refuses, sent with BEGIN, fails the call with its SQLSTATE, and the next call commits",
      refusedFirst == .failed (.error "42P01") && addedAfter == .committed 13),
    ("postgres store: a call that conflicts with a transaction that is committing waits, \
      and commits after it, reading what it wrote", otherCommitted && followed == .committed 8),
    ("postgres store: of two calls that conflict on a row, one is rolled back once and both commit",
      retried.contains (.committed 9) && retried.contains (.committed 10)),
    ("postgres store: the counts show both calls, their three attempts, the conflict and both commits",
      counted.get "add" == { calls := 2, attempts := 3, conflicts := 1, committed := 2 }),
    ("postgres store: with one attempt each, one commits and the other fails at the bound",
      once.contains (.committed 11) && once.contains (.failed .conflict)),
    ("postgres store: the counts show its conflict and both outcomes, under its own kind",
      counted.get "once" == { calls := 2, attempts := 2, conflicts := 1, committed := 1, conflicted := 1 }),
    ("postgres store: a query reads what a transaction wrote",
      answers.take 2 == [.committed "12", .committed "12"]),
    ("postgres store: a query's call runs in a read-only transaction, and a transaction's does not",
      answers.drop 2 == [.committed "on", .committed "off"]),
    ("postgres store: a query's call and its attempt are counted under its kind",
      counted.get "count" == { calls := 1, attempts := 1, committed := 1 }),
    ("postgres store: the server refuses a write in a transaction begun as a query's",
      refused == some "25006"),
    ("postgres store: calls one after another take ids of two blocks in turn, a block fetched when one is used up",
      inTurn == [[1, 2], [5, 6], [3, 4], [7, 8], [9, 10], [13, 14], [11, 12], [15, 16]].map .committed),
    ("postgres store: a statement past message_max fails its call with 54000 after one attempt, and the next call on the connection commits",
      large == [.failed (.error "54000"), .committed true, .committed false]
        && largeCounted == { calls := 3, attempts := 3, committed := 2, errors := 1 }),
    ("postgres store: a row past Table.rowBytes_max aborts before sending, and the next call commits",
      (overRow matches [.failed (.aborted _), .committed true])
        && overRowCounted == { calls := 2, attempts := 2, committed := 1, aborted := 1 }),
    ("postgres store: a reply past replyBytes_max fails its call with 54000 after one attempt, and the connection answers the next",
      long == [.failed (.error "54000"), .failed (.error "54000")]
        && longCounted == { calls := 2, attempts := 2, errors := 2 }),
    ("postgres store: an update that keeps its row's unique values writes and holds no predicate "
        ++ "lock on a unique index; one that changes a value holds one on that index alone",
      uniqueLocks.take 2 == [some (true, "0", "0"), some (true, "1", "0")]),
    ("postgres store: an update to a unique value another row has does not write",
      (uniqueLocks.drop 2).map (·.map (·.1)) == [some false]),
    ("postgres store: the counts are metrics for the server's page",
      page.contains "lanes_store_conflicts_total{kind=\"add\"} 1\n"
        && page.contains "lanes_store_calls_ended_total{kind=\"once\",outcome=\"conflict\"} 1\n") ]

end LanesTests.PostgresStore
