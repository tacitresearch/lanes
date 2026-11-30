/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Services.Sqlite.Store
public import Lanes.Services.Sqlite.IO.Session
public import Lanes.Db.Ids
public import Lanes.Db.MigrationText
public import Lanes.Web.IO.Memory

/-!
SQLite as the store `main` chooses (`Http.WebStore`): `Sqlite.Database`, on a file or on a
database in memory (`:memory:`). It decides nothing (rule 3.9): what is sent is
`Lanes/Services/Sqlite/Store.lean`'s and `Lanes/Services/Sqlite/Attempt.lean`'s, whether to try
again is `Retry.next`'s, and which ids a call has is `Ids.Supply`'s.

- **Threads.** SQLite's calls block, so an attempt takes a free connection, which no other
  attempt holds until it is given back, and runs on a thread of its own. A call waits for a
  connection without holding a thread, and is answered `unavailable` when `waiting_max` attempts
  wait already. A database in memory has one connection: each connection to `:memory:` is a
  database of its own.
- **`start`** runs, in one `BEGIN IMMEDIATE` transaction, the migrations not yet run, each
  recorded with the hash of its text, and for a database in memory the program's tables not
  there. A migration that ran and has changed refuses the start, and nothing is run
  (`Store.migrationSteps`). Then it compares the program's tables with
  the file's (`Store.tablesDiff`), and refuses a program on any difference, or whose calls take
  more ids than a block.
- **Calls** run as PostgreSQL's driver runs them: one context, attempts tried again as
  `Retry.next` says after `Retry.backoff_ms`. `loops` refuses, so they run on tasks.
- **Ids** come from `lanes_ids`, a block at a time, in a transaction of their own (`Store.take`),
  so a file gives no id twice in any of its lives. A database in memory begins at random below
  `Memory.begin_max` blocks of `Memory.block`, as the store in memory does.
-/

public section

namespace Lanes.Sqlite

open Std.Async Lanes.Db

/-- Every limit and wait of a database (rule 2.5, rule 2.6). -/
structure Config where
  /-- Connections to a file. `:memory:` has one. -/
  connections : Nat := 4
  /-- Attempts waiting for a connection, past which a call is answered `unavailable`. -/
  waiting_max : Nat := 1024
  /-- How long a statement waits for a lock another connection holds. -/
  busy_ms : UInt32 := 5000
  /-- Attempts of one call, the first included. -/
  attempts_max : Nat := 5
  /-- The longest wait before the second attempt, doubled for each later one up to
  `backoffMax_ms` (`Retry.backoff_ms`). -/
  backoff_ms : Nat := 10
  backoffMax_ms : Nat := 200
  /-- The ids `lanes_ids` gives at a time; no call may take more. -/
  block : Nat := 1024
  statements_max : Nat := 256

/-- SQLite as an application's store. Every program started on it shares its connections, its
source of ids and its counts. -/
structure Database where
  private mk ::
  path : String
  cfg : Config
  migrations : List (String × String)
  counts : Option Counts
  /-- The connections no attempt holds. -/
  private free : Std.CloseableChannel Session
  private waiting : IO.Ref Nat
  private supply : IO.Ref Ids.Supply
  /-- Where `lanes_ids` begins, if it holds no row. -/
  private first : Nat

namespace Database

def memory (path : String) : Bool := path == ":memory:"

/-- A connection made ready: the pragmas of a file, each answered. -/
def connect (path : String) (cfg : Config) : IO Session := do
  let s ← Session.open path cfg.busy_ms cfg.statements_max
  for (sql, want) in Store.pragmas (memory path) do
    match ← s.exec (.statement { sql }), want with
    | .error message _, _ => throw (IO.userError s!"sqlite: {sql}: {message}")
    | .rows got, some want =>
      unless got == want do throw (IO.userError s!"sqlite: {sql}: answered {repr got.toList}")
    | .rows _, none => pure ()
  return s

/-- The database at `path`, or one in memory for `:memory:`, its connections opened. It throws
on an empty path, which SQLite takes as a temporary database of each connection's own, and when the file cannot be opened. `begin` is where a database in memory
begins its ids, drawn at random unless given. -/
def «open» (path : String) (migrations : List (String × String) := []) (counts : Option Counts := none)
    (cfg : Config := {}) (begin : Option (Fin Memory.begin_max) := none) : IO Database := do
  if path.isEmpty then throw (IO.userError "sqlite: no path: give a file, or :memory:")
  let free ← Std.CloseableChannel.new
  for _ in List.range (if memory path then 1 else max 1 cfg.connections) do
    discard <| free.trySend (← connect path cfg)
  let first ← if memory path then
      pure (1 + (← match begin with | some b => pure b | none => Memory.Database.drawBegin).val * Memory.block)
    else pure 1
  return { path, cfg, migrations, counts, free, waiting := ← IO.mkRef 0, supply := ← IO.mkRef {}, first }

/-- Run `job` on a free connection, on a thread of its own; `none` if `waiting_max` jobs wait
already, or it threw. A job that threw may leave a transaction open: its connection is rolled
back and given back if that ends it. Otherwise a file's connection is replaced by a new one, if
one can be opened, so the database never runs out of connections; a database in memory keeps
its one connection, which is the database, and its later calls fail. -/
def onConnection {α : Type} (db : Database) (job : Session → IO α) : Async (Option α) := do
  let admitted ← db.waiting.modifyGet fun n => if n < db.cfg.waiting_max then (true, n + 1) else (false, n)
  if !admitted then return none
  let taken ← await (← db.free.recv)
  db.waiting.modify (· - 1)
  let some s := taken | return none
  let result ← await (← IO.asTask (prio := .dedicated) (job s))
  -- Given back only once the job has ended, so that no two attempts share a connection.
  match result with
  | .ok a =>
    discard <| db.free.trySend s
    return some a
  | .error _ =>
    discard <| (s.exec .rollback).toBaseIO
    let ended ← (s.conn.autocommit).toBaseIO
    match ended, memory db.path with
    | .ok true, _ | .ok false, true | .error _, true => discard <| db.free.trySend s
    | .ok false, false | .error _, false =>
      match ← (connect db.path db.cfg).toBaseIO with
      | .ok fresh => discard <| db.free.trySend fresh
      | .error _ => discard <| db.free.trySend s
    return none

def count {Q : Type} (db : Database) (kind : Q → String) (q : Q) (f : Tally → Tally) : BaseIO Unit := do
  if let some c := db.counts then c.count (kind q) f

/-- One attempt of `t`: a transaction with no operation takes no connection. -/
def attempt {A : Type} (db : Database) (query : Bool) (t : Txn A) : Async (Attempt A) := do
  match Stage.begin query t with
  | .done a => return a
  | .send request stage =>
    match ← db.onConnection (fun s => s.attempt (.send request stage)) with
    | some a => return a
    | none => return .dropped

/-- The attempts of a transaction, each counted by `counted`, tried again as `Retry.next` says. -/
def attempts {A : Type} (db : Database) (query : Bool) (t : Txn A)
    (counted : Attempt A → BaseIO Unit := fun _ => pure ()) : Async (Result A) := do
  for n in [0:db.cfg.attempts_max] do
    let a ← db.attempt query t
    counted a
    if let some r := Retry.next db.cfg.attempts_max n a then return r
    -- Not `IO.rand`: calls that conflicted draw at once, and its generator is not drawn atomically.
    let jitter := (← IO.getRandomBytes 4).foldl (fun j b => 256 * j + b.toNat) 0
    Std.Async.sleep (.ofNat (Retry.backoff_ms db.cfg.backoff_ms db.cfg.backoffMax_ms n jitter))
  return .failed .unavailable

/-- The first of `n` ids no other call is given; `none` if no block could be taken. -/
def draw (db : Database) (n : Nat) : Async (Option Nat) := do
  if n = 0 then return some 0
  if let some first ← db.supply.modifyGet (·.take 1 n) then return some first
  match ← db.attempts false (Store.take db.cfg.block) with
  | .committed first =>
    db.supply.modify (·.refill 1 first db.cfg.block n)
    return some first
  | .failed _ | .unknown => return none

/-- A call's context; `none` if no ids could be drawn, or 8 random bytes could not be read. -/
def context (db : Database) (ids : Nat) : Async (Option (Handler.Ctx ids)) := do
  let some first ← db.draw ids | return none
  match ← (IO.getRandomBytes 8).toBaseIO with
  | .ok bytes =>
    let seed := bytes.foldl (fun (s : UInt64) b => s <<< 8 ||| b.toUInt64) 0
    return some (Ids.context { now_ms := ← Log.wallMs, seed } first ids)
  | .error _ => return none

def call {Q A : Type} (db : Database) (p : Program Q A) (q : Q) : Async (Result A) := do
  db.count p.kind q (·.called)
  let counted := fun (a : Attempt A) => db.count p.kind q (·.attempted a)
  let result ← match ← db.context p.handler.ids with
    | some c => db.attempts (p.queries q).isSome (p.handler.txnAt c q) counted
    | none => pure (.failed .unavailable)
  db.count p.kind q (·.ended result)
  return result

/-- Each statement of `sqls`, stopping at the first error. -/
def execAll (s : Session) (what : String) (sqls : List (String × Array Value)) : IO (List String) := do
  for (sql, params) in sqls do
    if let .error message code ← s.exec (.statement { sql, params }) then
      return [s!"{what}: {sql}: {message} ({code})"]
  return []

/-- In one `BEGIN IMMEDIATE` transaction: the table of migrations, the steps `Store.migrationSteps`
gives (the start refused if a migration that ran has changed), the table of ids, and for a database in memory the program's tables not there.
The errors, if any; a transaction with an error is rolled back. -/
def prepareTables (db : Database) (s : Session) (schema : Schema) : IO (List String) := do
  if let .error message _ ← s.exec (.begin false) then return [s!"BEGIN: {message}"]
  let steps ← match ← s.exec (.statement { sql := Store.migrationsCreate }), ← s.exec (.statement { sql := Store.hashColumnQuery }) with
    | .rows _, .rows answer =>
      match Store.hashColumn answer with
      | some column =>
        match ← s.exec (.statement { sql := Store.migrationsRead column }) with
        | .rows rows => pure (Store.migrationSteps column rows db.migrations)
        | .error message _ => pure (.error [s!"the migrations run: {message}"])
      | none => pure (.error ["the table of migrations: an answer not of its shape"])
    | .rows _, .error message _ | .error message _, .rows _ | .error message _, .error .. =>
      pure (.error [s!"the table of migrations: {message}"])
  let mut errors := match steps with
    | .ok _ => []
    | .error why => why
  if let .ok todo := steps then
    for (what, sql, params) in todo do
      if errors.isEmpty then errors ← execAll s what [(sql, params)]
  if errors.isEmpty then
    let made := (Sql.create Store.idsTable (ifAbsent := true))
      ++ (if memory db.path then schema.flatMap (Sql.create · (ifAbsent := true)) else [])
    errors ← execAll s "the store's tables" (made.map (·, #[]))
  if errors.isEmpty then
    if let .error message _ ← s.exec .commit then errors := [s!"COMMIT: {message}"]
  unless errors.isEmpty do discard <| s.exec .rollback
  return errors

/-- How the tables `schema` declares differ from the file's. -/
def checkTables (s : Session) (schema : Schema) : IO (List String) := do
  match ← s.exec (.statement { sql := Store.catalogQuery }) with
  | .rows rows =>
    match Store.readCatalog rows with
    | some held =>
      match ← s.exec (.statement { sql := Store.collationsQuery }) with
      | .rows colls => return Store.tablesDiff schema held ++ Store.collationsDiff schema colls
      | .error message _ => return [s!"the catalog's collations: {message}"]
    | none => return ["the catalog: an answer not of its shape"]
  | .error message _ => return [s!"the catalog: {message}"]

def tooManyIds {Q A : Type} (db : Database) (p : Program Q A) : String :=
  s!"a call takes {p.handler.ids} ids, more than a block of the store gives: {db.cfg.block}"

def start (db : Database) {Q A : Type} (p : Program Q A) : Async (Except (List String) (Calls p)) := do
  unless p.handler.ids ≤ db.cfg.block do return .error [db.tooManyIds p]
  let prepared ← db.onConnection fun s => do
    let errors ← db.prepareTables s p.schema
    if !errors.isEmpty then return errors
    return (← checkTables s p.schema)
  let problems := prepared.getD ["no connection was free to prepare the tables"]
  unless problems.isEmpty do return .error problems
  match ← db.attempts false (Store.seed db.first) with
  | .committed () => return .ok { call := db.call p }
  | .failed _ | .unknown => return .error ["the source of ids could not be made"]

end Database

instance : Http.WebStore Database where
  lifetime db := if Database.memory db.path then .process else .durable
  start db p := db.start p
  loops _ _ := .error "SQLite's calls block a thread: they run on tasks, each attempt on a thread of its own"
  metrics db := match db.counts with
    | some c => c.metrics
    | none => pure []

end Lanes.Sqlite
