/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Services.Postgres.IO.Pool
public import Lanes.Services.Postgres.Attempt
public import Lanes.Services.Postgres.Live
public import Lanes.Db.Model
public import Lanes.Db.Ids
public import Lanes.Db.ReadOnly
public import Lanes.Web.IO.Store

/-!
The typed store's driver on tasks, on PostgreSQL (`Driver`): a call runs its handler's transaction in attempts, each
`BEGIN ISOLATION LEVEL SERIALIZABLE`, one statement per operation, `COMMIT`, on a connection of
the pool. `BEGIN` goes with the first operation's statement in one request
(`Request.beginThen`), so an attempt of `n` operations is `n + 1` round trips, and an attempt of
a transaction with no operation sends nothing and takes no connection. An operation's statement
is one its connection keeps parsed (`Statement.prepare`), so the server parses and plans each
text once a connection. It decides nothing here:
the SQL of an operation and what a reply means are
`Lanes/Services/Postgres/Sql.lean`'s, what an attempt sends after each reply is `Stage.next`'s
(`Lanes/Services/Postgres/Attempt.lean`), whether an operation may be sent is `Op.valid`, and whether to
try again, and how long to wait first, are `Retry.next`'s and `Retry.backoff_ms`'s
(`Lanes/Db/Retry.lean`). An attempt that did not commit on a
connection still open is rolled back before the connection goes back to the pool.

A call's context is made once, before its first attempt, and every attempt runs the same
transaction: the wall clock, 8 random bytes, and the ids `Ids.Supply` gives, which
`Lanes/Db/Ids.lean` decides. A block of ids is one `nextval`, outside any transaction. The ids
come from the store's one `Source`, which every driver on the store shares. Its supply holds
what is left of at most as many blocks as the pool has connections (`Pool.Config.max`). The ids
are drawn before the transaction is known, so a call whose transaction has no operation draws
them too.

An attempt of a request the store's `queries` names is read only:

- It begins `BEGIN ISOLATION LEVEL SERIALIZABLE READ ONLY` (`Sql.isolation`).
- The request's transaction is a query's (`Lanes/Db/ReadOnly.lean`), by the type of `queries`,
  so it sends no write.
- Its `COMMIT` is sent, and a conflict is tried again. PostgreSQL may roll a read-only
  serializable transaction back, and what it read is valid only once it has committed.
- It is not `DEFERRABLE`. Such a transaction may block when it takes its snapshot, which suits a
  report and not a request.

A driver given `Counts` counts its calls there, by the kind its `kind` gives each request. What
is counted is `Lanes/Db/Counts.lean`'s: the driver applies `Tally.called`, `Tally.attempted` and
`Tally.ended` to a reference, and `Counts.metrics` reads it for the server's metrics page
(`OpsConfig.metrics`).

`Postgres.Database` (`Lanes/Services/Postgres/IO/Database.lean`) makes a driver for each program
started on it.
-/

public section

namespace Lanes.Postgres.Typed

open Std Std.Async Lanes.Db

/-- A store's one source of ids, which every program started on it draws from: a sequence, and
what is held of the blocks it gave. -/
structure Source where
  sequence : Sql.Sequence
  private held : IO.Ref Ids.Supply

def Source.new (sequence : Sql.Sequence := {}) : BaseIO Source :=
  return { sequence, held := ← IO.mkRef {} }

/-- The most ids a call may take of a source, if there is one. -/
def Source.block : Option Source → Nat
  | none => 0
  | some src => src.sequence.block

/-- The first of `n` ids no other call is given; `none` if no block could be fetched. A call
that takes no id draws nothing, and nor does one with no source but a `fresh` call, which takes a
block fetched for it and has none without a source. -/
def Source.draw (source : Option Source) (n : Nat) (pool : Pool) (checkout_ms : Nat) (fresh : Bool := false) :
    Async (Option Nat) := do
  let some src := source | return if fresh then none else some 0
  if n = 0 && !fresh then return some 0
  if !fresh then
    if let some first ← src.held.modifyGet (·.take pool.policy.max n) then return some first
  match ← pool.withSession checkout_ms fun s => s.exec (.statement src.sequence.next) with
  | .ok reply =>
    let some first := (Sql.rowsOf reply).bind Sql.Sequence.fetched | return none
    let used := if fresh then max 1 n else n
    src.held.modify (·.refill pool.policy.max first src.sequence.block used)
    return some first
  | .error _ => return none

/-- A handler's calls on PostgreSQL, on tasks: what `Postgres.Database` makes of a program. -/
structure Driver (Q A : Type) where
  pool : Pool
  handler : Handler Q A
  /-- Where the ids come from: a handler that asks for ids needs a source. -/
  source : Option Source := none
  /-- No call takes more ids than a block (`Ids.Fits`), so that blocks never overlap. -/
  fits : handler.ids ≤ Source.block source := by decide
  /-- The requests that are queries: an attempt of one begins read only (`Sql.isolation`). -/
  queries : Queries handler := fun _ => none
  /-- The kind of a request, which its call is counted under: a name the application gives, one
  of a few, never the request's data. -/
  kind : Q → String := fun _ => "all"
  /-- The tables whose changes a write announces (`Program.liveTables`). -/
  liveTables : List String := []
  /-- The requests that are live routes' queries (`Program.live`). -/
  live : Q → Bool := fun _ => false
  ordered : Q → Bool := fun _ => false
  /-- Where the calls are counted, if anywhere. Drivers given the same counts are counted
  together, each kind once. -/
  counts : Option Counts := none
  /-- Attempts of one call, the first included. -/
  attempts_max : Nat := 5
  /-- How long a call waits for a connection of the pool. -/
  checkout_ms : Nat := 10000
  /-- The longest wait before the second attempt, doubled for each later one up to `backoffMax_ms`
  (`Retry.backoff_ms`). -/
  backoff_ms : Nat := 10
  backoffMax_ms : Nat := 200
  /-- Maximum rows retained in `lanes_announced` by periodic pruning when no listener runs. -/
  announced_max : Nat := Live.announced_max
  /-- Committed live-table writes counted for periodic `Live.pruneExcess` pruning. -/
  announcedWrites : Option (IO.Ref Nat) := none

/-- Classify an IO error during an attempt by its stage: once `COMMIT` has been sent, the outcome
is `unknown` so the retry loop never re-executes a committed transaction. -/
def attemptError {α : Type} : Stage α → Attempt α
  | .commit _ => .unknown
  | .rollback ended => ended
  | .op .. | .text .. | .announce _ => .dropped

/-- Run an attempt on the session to its end, from what it does first: each reply is told to
its stage, which says what to send next (`Stage.next`). -/
partial def attempt {α : Type} (s : Session) : Stage.Next α → Async (Attempt α)
  | .done a => pure a
  | .send request stage => do
    match ← observing (s.exec request) with
    | .ok reply => attempt s (stage.next reply)
    | .error _ => return attemptError stage

/-- An attempt from how it begins, on a session of the pool. -/
def Driver.attemptFrom {Q A B : Type} (st : Driver Q A) (start : Stage.Next B) : Async (Attempt B) := do
  match start with
  | .done a => return a
  | .send request stage =>
    let ran ← IO.mkRef (none : Option (Attempt B))
    match ← observing (st.pool.withSession st.checkout_ms fun s => do
        let a ← attempt s (.send request stage)
        ran.set (some a)
        return a) with
    | .ok (.ok a) => return a
    | .ok (.error _) => return .dropped
    | .error _ => return (← ran.get).getD .dropped

/-- Build the transaction context from wall time, random seed, and the first drawn id. -/
def Driver.buildContext {Q A : Type} (st : Driver Q A) (q : Q) (now_ms : Nat) (seed : UInt64)
    (first : Nat) : Handler.Ctx st.handler.ids :=
  let ctx := Ids.context { now_ms, seed } first st.handler.ids
  if st.ordered q then { ctx with order := first } else ctx

def Driver.context {Q A : Type} (st : Driver Q A) (q : Q) : Async (Option (Handler.Ctx st.handler.ids)) := do
  let some first ← Source.draw st.source st.handler.ids st.pool st.checkout_ms (st.ordered q) | return none
  let seed ← Random.randomUInt64
  return some (st.buildContext q (← Clock.wallMs) seed first)

def Driver.count {Q A : Type} (st : Driver Q A) (q : Q) (f : Tally → Tally) : BaseIO Unit := do
  if let some c := st.counts then c.count (st.kind q) f

/-- How an attempt of `t` begins: a write announces its changes to live tables. -/
def Driver.begin {Q A B : Type} (st : Driver Q A) (q : Q) (t : Txn B) : Stage.Next B :=
  match st.queries q with
  | some _ => Stage.begin (Sql.isolation true) t
  | none => Stage.begin (Sql.isolation false) t (Live.announcement st.liveTables)

/-- How a live query attempt begins, reading its snapshot alongside `BEGIN`. -/
def Driver.liveBegin {B : Type} (t : String → Txn B) : Stage.Next B :=
  Stage.beginWith (Sql.isolation true) Live.snapshot t

/-- The attempts of a call, each begun as `start` says, every one at the call's one context. -/
def Driver.attemptsFrom {Q A B : Type} (st : Driver Q A) (q : Q) (start : Unit → Stage.Next B) :
    Async (Result B) := do
  for n in [0:st.attempts_max] do
    let a ← st.attemptFrom (start ())
    st.count q (·.attempted a)
    if let some r := Retry.next st.attempts_max n a then return r
    -- Not `IO.rand`: calls that conflicted draw at once, and its generator is not drawn atomically.
    let jitter := match ← (Random.randomNat 4).toBaseIO with
      | .ok j => j
      | .error _ => 0
    Std.Async.sleep (.ofNat (Retry.backoff_ms st.backoff_ms st.backoffMax_ms n jitter))
  return .failed .unavailable

/-- Run a call to its result, trying again as `Retry.next` says, after `Retry.backoff_ms`. A call
whose context could not be made fails with no attempt, and did not take effect. -/
def Driver.call {Q A : Type} (st : Driver Q A) (q : Q) : Async (Result A) := do
  st.count q (·.called)
  let ctx ← match ← observing (st.context q) with
    | .ok c => pure c
    | .error _ => pure none
  let result ← match ctx with
    | some c => st.attemptsFrom q fun () => st.begin q (st.handler.txnAt c q)
    | none => pure (.failed .unavailable)
  st.count q (·.ended result)
  if !st.liveTables.isEmpty && (st.queries q).isNone then
    if result matches .committed _ then
      if let some writes := st.announcedWrites then
        let n ← writes.modifyGet fun k => (k + 1, k + 1)
        if Live.shouldPrune n then
          discard <| observing (st.pool.withSession st.checkout_ms fun s =>
            s.exec (.statement (Live.pruneExcess st.announced_max)))
  return result

/-- A live query's transaction, from the snapshot its attempt reads with `BEGIN`; or why `q` is
not one. -/
def Driver.watchTxn {Q A : Type} (st : Driver Q A) (q : Q) :
    Except String (String → Txn (A × Version × List Span)) :=
  match st.queries q with
  | none => .error "a live route's request is not a query"
  | some r =>
    if !st.live q then .error "the program does not name this query live"
    else .ok fun snapshot => match Http.Live.version? snapshot with
      | some v => (fun (a, spans) => (a, v, spans)) <$> r.val.withReads.txn
      | none => .abort s!"the snapshot {snapshot} does not read"

/-- A live query's answer, with the snapshot it read at and the spans it read. -/
def Driver.watch {Q A : Type} (st : Driver Q A) (q : Q) : Async (Result (A × Version × List Span)) := do
  st.count q (·.called)
  let result ← match st.watchTxn q with
    | .error why => pure (.failed (.aborted why))
    | .ok t => st.attemptsFrom q fun () => Driver.liveBegin t
  let result := liveChecked st.liveTables result
  st.count q (·.ended result)
  return result

/-- Create the schema's tables and indexes, and the sequences, each statement on its own; the
errors, if any. -/
def create (s : Session) (schema : Schema) (sequences : List Sql.Sequence := []) :
    Async (List String) := do
  let mut errors := []
  for stmt in schema.flatMap Sql.create ++ sequences.map (·.create) do
    let reply ← s.exec (.statement stmt)
    if (Sql.rowsOf reply).isNone then errors := errors ++ [s!"{stmt.sql}: {repr reply}"]
  return errors

/-- Run migrations, each the text of a file, in order, statement by statement
(`Db.MigrationText.statements`); the errors, stopping at the first. -/
def migrate (s : Session) (files : List String) : Async (List String) := do
  for file in files do
    for sql in MigrationText.statements file do
      let reply ← s.exec (.statement { sql })
      if (Sql.rowsOf reply).isNone then return [s!"{sql}: {repr reply}"]
  return []

/-- The key of the advisory lock `migrateOnce` takes: any number, the same in every instance. -/
def migrationsLock : Nat := 7406223

/-- Run the migrations that `lanes_migrations` does not record, or refuse, as `Sql.plan` says,
under a session-level advisory lock released in `finally`. Regular migrations run atomically inside
a transaction (`BEGIN ... COMMIT`); migrations carrying `-- lanes: no-transaction` (such as
`CREATE INDEX CONCURRENTLY`) run outside any transaction while still serialized by the advisory
lock. The errors, if any. -/
def migrateOnce (s : Session) (files : List (String × String)) : Async (List String) := do
  let exec := fun (sql : String) (params : List (Option String)) => s.exec (.statement { sql, params })
  let locked ← exec s!"SELECT pg_advisory_lock({migrationsLock})" []
  if (Sql.rowsOf locked).isNone then
    return [s!"SELECT pg_advisory_lock({migrationsLock}): {repr locked}"]
  try
    let created ← exec Sql.migrationsCreate []
    if (Sql.rowsOf created).isNone then return [s!"{Sql.migrationsCreate}: {repr created}"]
    let recorded ← exec Sql.migrationsRecorded []
    let some r := Sql.rowsOf recorded | return [s!"the migrations run: {repr recorded}"]
    match Sql.plan r.columns r.rows files with
    | .refused why => return why
    | .run hashColumn fill pending =>
      for unit in Sql.Plan.units hashColumn fill pending do
        match unit with
        | .transactional steps =>
          let begun ← s.exec (.begin .readCommitted)
          if (Sql.rowsOf begun).isNone then return [s!"BEGIN: {repr begun}"]
          for (what, sql, params) in steps do
            let reply ← exec sql params
            if (Sql.rowsOf reply).isNone then
              discard <| s.exec .rollback
              return [s!"{what}: {repr reply}"]
          let ended ← s.exec .commit
          if ended != .committed then return [s!"COMMIT: {repr ended}"]
        | .nonTransactional _ stmts (recWhat, recSql, recParams) =>
          for (what, sql) in stmts do
            let reply ← exec sql []
            if (Sql.rowsOf reply).isNone then return [s!"{what}: {repr reply}"]
          let recReply ← exec recSql recParams
          if (Sql.rowsOf recReply).isNone then return [s!"{recWhat}: {repr recReply}"]
      return []
  finally
    discard <| exec s!"SELECT pg_advisory_unlock({migrationsLock})" []

/-- The migrations of a directory: each `.sql` file's name and text. -/
def readMigrations (dir : System.FilePath) : IO (List (String × String)) := do
  let files := (← dir.readDir).toList.filter (·.fileName.endsWith ".sql")
  files.mapM fun e => return (e.fileName, ← IO.FS.readFile e.path)

/-- How the tables of the session's current schema differ from `schema`
(`Postgres.Sql.catalogDiff`), including declared secondary and unique indexes; empty when they
agree. -/
def checkSchema (s : Session) (schema : Schema) (allowExtraColumns : Bool := false) :
    Async (List String) := do
  let a ← s.exec (.statement Sql.columnsQuery)
  let b ← s.exec (.statement Sql.keysQuery)
  let c ← s.exec (.statement Sql.indexesQuery)
  let some columns := Sql.rowsOf a | return [s!"the catalog columns: {repr a}"]
  let some keys := Sql.rowsOf b | return [s!"the catalog keys: {repr b}"]
  let some indexes := Sql.rowsOf c | return [s!"the catalog indexes: {repr c}"]
  return Sql.catalogDiff schema columns.rows keys.rows (some indexes.rows) allowExtraColumns

/-- How the tables `schema` names differ from the database's (`Postgres.Sql.tablesDiff`),
including declared secondary and unique indexes. -/
def checkTables (s : Session) (schema : Schema) (allowExtraColumns : Bool := false) :
    Async (List String) := do
  let a ← s.exec (.statement Sql.columnsQuery)
  let b ← s.exec (.statement Sql.keysQuery)
  let c ← s.exec (.statement Sql.indexesQuery)
  let some columns := Sql.rowsOf a | return [s!"the catalog columns: {repr a}"]
  let some keys := Sql.rowsOf b | return [s!"the catalog keys: {repr b}"]
  let some indexes := Sql.rowsOf c | return [s!"the catalog indexes: {repr c}"]
  return Sql.tablesDiff schema columns.rows keys.rows (some indexes.rows) allowExtraColumns

def checkSequences (s : Session) (sequences : List Sql.Sequence) : Async (List String) := do
  if sequences.isEmpty then return []
  let reply ← s.exec (.statement Sql.sequencesQuery)
  match Sql.rowsOf reply with
  | some r => return Sql.sequencesDiff sequences r.rows
  | none => return [s!"the catalog: {repr reply}"]

def checkDeclared (s : Session) (schema : Schema) (sequences : List Sql.Sequence)
    (allowExtraColumns : Bool := false) : Async (List String) := do
  return (← checkTables s schema allowExtraColumns) ++ (← checkSequences s sequences)

/-- What an application does before it serves: run the migrations not yet run
(`migrateOnce`), then compare the tables `schema` declares, and the sequences its ids come
from, with the database's (`checkDeclared`). The problems, if any. An
application refuses to start on any, rather than run its transactions on tables they were not
written for, or draw ids from a sequence of another increment. Set `allowExtraColumns := true`
only during rolling deploys where a newer schema has added nullable or defaulted columns. -/
def prepare (cfg : Client.Config) (schema : Schema) (files : List (String × String))
    (sequences : List Sql.Sequence := []) (allowExtraColumns : Bool := false) : Async (List String) := do
  match ← connect cfg with
  | .error _ => return [s!"cannot connect to PostgreSQL at {cfg.host}:{cfg.port}"]
  | .ok s =>
    let errors ← migrateOnce s files
    let diff ← if errors.isEmpty then checkDeclared s schema sequences allowExtraColumns else pure []
    s.close
    return errors ++ diff

/-- For tests: drop the schema's tables and the sequences, and forget the migrations named, so
that `prepare` runs them again on tables that hold nothing. -/
def reset (cfg : Client.Config) (schema : Schema) (names : List String)
    (sequences : List Sql.Sequence := []) : Async (List String) := do
  match ← connect cfg with
  | .error _ => return [s!"cannot connect to PostgreSQL at {cfg.host}:{cfg.port}"]
  | .ok s =>
    let drops := (schema.map fun t => (s!"DROP TABLE IF EXISTS {Sql.quote t.name} CASCADE", []))
      ++ sequences.map fun q => (s!"DROP SEQUENCE IF EXISTS {Sql.quote q.name}", [])
    let forget := names.map fun n => (s!"DELETE FROM {Sql.migrationsTable} WHERE name = $1", [some n])
    let mut errors := []
    for (sql, params) in drops ++ [(Sql.migrationsCreate, [])] ++ forget do
      let reply ← s.exec (.statement { sql, params })
      if (Sql.rowsOf reply).isNone then errors := errors ++ [s!"{sql}: {repr reply}"]
    s.close
    return errors

end Lanes.Postgres.Typed
