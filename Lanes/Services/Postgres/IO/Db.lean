/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Services.Postgres.IO.Pool
public import Lanes.Services.Postgres.Counts
public import Lanes.Services.Postgres.Attempt
public import Lanes.Db.Model
public import Lanes.Db.Ids
public import Lanes.Db.ReadOnly

/-!
The IO of the typed store on PostgreSQL: a call runs its handler's transaction in attempts, each
`BEGIN ISOLATION LEVEL SERIALIZABLE`, one statement per operation, `COMMIT`, on a connection of
the pool. `BEGIN` goes with the first operation's statement in one request
(`Request.beginThen`), so an attempt of `n` operations is `n + 1` round trips, and an attempt of
a transaction with no operation sends nothing and takes no connection. An operation's statement
is one its connection keeps parsed (`Statement.prepare`), so the server parses and plans each
text once a connection. It decides nothing
(rule 3.9): the SQL of an operation and what a reply means are
`Lanes/Services/Postgres/Sql.lean`'s, what an attempt sends after each reply is `Stage.next`'s
(`Lanes/Services/Postgres/Attempt.lean`), whether an operation may be sent is `Op.valid`, and whether to
try again, and how long to wait first, are `Retry.next`'s and `Retry.backoff_ms`'s
(`Lanes/Db/Retry.lean`). An attempt that did not commit on a
connection still open is rolled back before the connection goes back to the pool.

A call's context is made once, before its first attempt, and every attempt runs the same
transaction: the wall clock, 8 random bytes, and the ids `Ids.Supply` gives, which
`Lanes/Db/Ids.lean` decides. A block of ids is one `nextval`, outside any transaction. The
supply holds what is left of at most as many blocks as the pool has connections
(`Pool.Config.max`). The ids are drawn before the transaction is known, so a call whose
transaction has no operation draws them too.

An attempt of a request the store's `queries` names is read only:

- It begins `BEGIN ISOLATION LEVEL SERIALIZABLE READ ONLY` (`Sql.isolation`).
- The request's transaction is a query's (`Lanes/Db/ReadOnly.lean`), by the type of `queries`,
  so it sends no write.
- Its `COMMIT` is sent, and a conflict is tried again. PostgreSQL may roll a read-only
  serializable transaction back, and what it read is valid only once it has committed.
- It is not `DEFERRABLE`. Such a transaction may block when it takes its snapshot, which suits a
  report and not a request.

A store given `Counts` counts its calls there, by the kind its `kind` gives each request. What is
counted is `Lanes/Services/Postgres/Counts.lean`'s: the driver applies `Tally.called`,
`Tally.attempted` and `Tally.ended` to a reference, and `Counts.metrics` reads it for the
server's metrics page (`OpsConfig.metrics`).

`Db.handler` runs calls for a system, as the adapter of `Lanes/Db/Model.lean`'s port: each call
on a task of its own, its result handed back as an input.
-/

public section

namespace Lanes.Postgres.Typed

open Std Std.Async Lanes.Db

/-- Where a store's ids come from, for a handler given `n` a call. -/
inductive Source : Nat → Type where
  | nowhere : Source 0
  | sequence {n : Nat} (sequence : Sql.Sequence) (held : IO.Ref Ids.Supply)
      (fits : n ≤ sequence.block) : Source n

def Source.new {n : Nat} (sequence : Sql.Sequence := {})
    (fits : n ≤ sequence.block := by exact Nat.le_of_ble_eq_true rfl) : BaseIO (Source n) :=
  return .sequence sequence (← IO.mkRef {}) fits

/-- The sequence the ids come from, if they come from one. -/
def Source.sequence? {n : Nat} : Source n → Option Sql.Sequence
  | .nowhere => none
  | .sequence q _ _ => some q

/-- The first of `n` ids no other call is given; `none` if no block could be fetched. -/
def Source.draw {n : Nat} (pool : Pool) (checkout_ms : Nat) : Source n → Async (Option Nat)
  | .nowhere => pure (some 0)
  | .sequence q held _ => do
    if let some first ← held.modifyGet (·.take pool.policy.max n) then return some first
    match ← pool.withSession checkout_ms fun s => s.exec (.statement q.next) with
    | .ok (.rows r) =>
      let some first := Sql.Sequence.fetched r | return none
      held.modify (·.refill pool.policy.max first q.block n)
      return some first
    | _ => return none

/-- The counts of the stores it is given to, by kind of request: at most `kinds_max` kinds, and
`other` for the calls of every kind past them (`Tallies`, rule 2.6). -/
structure Counts where
  private mk ::
  kinds_max : Nat
  private tallies : IO.Ref (Tallies kinds_max)
  /-- The tallies of each core of a server on loops (`part`). -/
  private parts : IO.Ref (Array (IO.Ref (Tallies kinds_max)))

def Counts.new (kinds_max : Nat := 32) : BaseIO Counts :=
  return { kinds_max, tallies := ← IO.mkRef {}, parts := ← IO.mkRef #[] }

/-- What one core counts in: tallies of its own, which only its thread writes. `read` adds the
tallies of every core. -/
def Counts.part (c : Counts) : BaseIO Counts := do
  let tallies ← IO.mkRef {}
  c.parts.modify (·.push tallies)
  return { c with tallies }

def Counts.count (c : Counts) (kind : String) (f : Tally → Tally) : BaseIO Unit :=
  c.tallies.modify (·.count kind f)

def Counts.read (c : Counts) : BaseIO (Tallies c.kinds_max) := do
  (← c.parts.get).foldlM (fun sum part => return sum.merge (← part.get)) (← c.tallies.get)

/-- The counts as metrics, for `OpsConfig.metrics`. -/
def Counts.metrics (c : Counts) : BaseIO (List Metrics.Family) :=
  return (← c.read).families

structure Store (Q A : Type) where
  pool : Pool
  handler : Handler Q A
  /-- A handler that asks for ids needs a sequence (`Source.new`). -/
  ids : Source handler.ids := by exact Lanes.Postgres.Typed.Source.nowhere
  /-- The requests that are queries: an attempt of one begins read only (`Sql.isolation`). -/
  queries : Queries handler := fun _ => none
  /-- The kind of a request, which its call is counted under: a name the application gives, one
  of a few, never the request's data. -/
  kind : Q → String := fun _ => "all"
  /-- Where the calls are counted, if anywhere. Stores given the same counts are counted
  together, each kind once. -/
  counts : Option Counts := none
  /-- Attempts of one call, the first included (rule 2.6). -/
  attempts_max : Nat := 5
  /-- How long a call waits for a connection of the pool. -/
  checkout_ms : Nat := 10000
  /-- The longest wait before the second attempt, doubled for each later one up to `backoffMax_ms`
  (`Retry.backoff_ms`). -/
  backoff_ms : Nat := 10
  backoffMax_ms : Nat := 200

/-- Run an attempt on the session to its end, from what it does first: each reply is told to
its stage, which says what to send next (`Stage.next`). -/
partial def attempt {α : Type} (s : Session) : Stage.Next α → Async (Attempt α)
  | .done a => pure a
  | .send request stage => do attempt s (stage.next (← s.exec request))

def Store.attemptOnPool {Q A : Type} (st : Store Q A) (q : Q) (t : Txn A) : Async (Attempt A) := do
  match Stage.begin (Sql.isolation (st.queries q).isSome) t with
  | .done a => return a
  | first =>
    match ← st.pool.withSession st.checkout_ms (fun s => attempt s first) with
    | .ok a => return a
    | .error _ => return .dropped

def Store.context {Q A : Type} (st : Store Q A) : Async (Option (Handler.Ctx st.handler.ids)) := do
  let some first ← st.ids.draw st.pool st.checkout_ms | return none
  let seed := (← IO.getRandomBytes 8).foldl (fun (s : UInt64) b => s <<< 8 ||| b.toUInt64) 0
  return some (Ids.context { now_ms := ← Log.wallMs, seed } first st.handler.ids)

def Store.count {Q A : Type} (st : Store Q A) (q : Q) (f : Tally → Tally) : BaseIO Unit := do
  if let some c := st.counts then c.count (st.kind q) f

/-- The attempts of a call whose transaction is `t`, every one at the call's one context. -/
def Store.attempts {Q A : Type} (st : Store Q A) (q : Q) (t : Txn A) : Async (Result A) := do
  for n in [0:st.attempts_max] do
    let a ← try st.attemptOnPool q t catch _ => pure .dropped
    st.count q (·.attempted a)
    if let some r := Retry.next st.attempts_max n a then return r
    -- Not `IO.rand`: calls that conflicted draw at once, and its generator is not drawn atomically.
    let jitter := (← IO.getRandomBytes 4).foldl (fun j b => 256 * j + b.toNat) 0
    Std.Async.sleep (.ofNat (Retry.backoff_ms st.backoff_ms st.backoffMax_ms n jitter))
  return .failed .unavailable

/-- Run a call to its result, trying again as `Retry.next` says, after `Retry.backoff_ms`. A call
whose context could not be made fails with no attempt, and did not take effect. -/
def Store.call {Q A : Type} (st : Store Q A) (q : Q) : Async (Result A) := do
  st.count q (·.called)
  let result ← match ← (try st.context catch _ => pure none) with
    | some c => st.attempts q (st.handler.txnAt c q)
    | none => pure (.failed .unavailable)
  st.count q (·.ended result)
  return result

/-- Create the schema's tables and indexes, and the sequences, each statement on its own; the
errors, if any. -/
def create (s : Session) (schema : Schema) (sequences : List Sql.Sequence := []) :
    Async (List String) := do
  let mut errors := []
  for stmt in schema.flatMap Sql.create ++ sequences.map (·.create) do
    match ← s.exec (.statement stmt) with
    | .rows _ => pure ()
    | other => errors := errors ++ [s!"{stmt.sql}: {repr other}"]
  return errors

/-- Run migrations, each the text of a file, in order, statement by statement
(`Postgres.Sql.statements`); the errors, stopping at the first. -/
def migrate (s : Session) (files : List String) : Async (List String) := do
  for file in files do
    for sql in Sql.statements file do
      match ← s.exec (.statement { sql }) with
      | .rows _ => pure ()
      | other => return [s!"{sql}: {repr other}"]
  return []

/-- The key of the advisory lock `migrateOnce` takes: any number, the same in every instance. -/
def migrationsLock : Nat := 7406223

/-- Run the migrations that `lanes_migrations` does not record, each a file's name and text, in
the order of their names, and record them. It is one transaction under an advisory lock, so that
instances started at once run each migration once, and a migration that fails leaves nothing of
the run. The errors, if any. -/
def migrateOnce (s : Session) (files : List (String × String)) : Async (List String) := do
  let exec := fun (sql : String) (params : List (Option String)) => s.exec (.statement { sql, params })
  let fail := fun (what : String) (r : Reply) => do
    discard <| s.exec .rollback
    return [s!"{what}: {repr r}"]
  match ← s.exec (.begin .readCommitted) with
  | .rows _ => pure ()
  | r => return [s!"BEGIN: {repr r}"]
  for sql in [s!"SELECT pg_advisory_xact_lock({migrationsLock})", Sql.migrationsCreate] do
    match ← exec sql [] with
    | .rows _ => pure ()
    | r => return (← fail sql r)
  let applied ← match ← exec s!"SELECT name FROM {Sql.migrationsTable}" [] with
    | .rows r => pure (r.rows.filterMap fun row => row.head?.join)
    | r => return (← fail "the migrations run" r)
  for (name, text) in Sql.pending applied files do
    for sql in Sql.statements text do
      match ← exec sql [] with
      | .rows _ => pure ()
      | r => return (← fail s!"{name}: {sql}" r)
    match ← exec s!"INSERT INTO {Sql.migrationsTable} (name) VALUES ($1)" [some name] with
    | .rows _ => pure ()
    | r => return (← fail name r)
  match ← s.exec .commit with
  | .committed => return []
  | r => return [s!"COMMIT: {repr r}"]

/-- The migrations of a directory: each `.sql` file's name and text. -/
def readMigrations (dir : System.FilePath) : IO (List (String × String)) := do
  let files := (← dir.readDir).toList.filter (·.fileName.endsWith ".sql")
  files.mapM fun e => return (e.fileName, ← IO.FS.readFile e.path)

/-- How the tables of the session's current schema differ from `schema`
(`Postgres.Sql.catalogDiff`); empty when they agree. -/
def checkSchema (s : Session) (schema : Schema) : Async (List String) := do
  match ← s.exec (.statement Sql.columnsQuery), ← s.exec (.statement Sql.keysQuery) with
  | .rows columns, .rows keys => return Sql.catalogDiff schema columns.rows keys.rows
  | a, b => return [s!"the catalog: {repr a}, {repr b}"]

/-- How the tables `schema` names differ from the database's (`Postgres.Sql.tablesDiff`). -/
def checkTables (s : Session) (schema : Schema) : Async (List String) := do
  match ← s.exec (.statement Sql.columnsQuery), ← s.exec (.statement Sql.keysQuery) with
  | .rows columns, .rows keys => return Sql.tablesDiff schema columns.rows keys.rows
  | a, b => return [s!"the catalog: {repr a}, {repr b}"]

def checkSequences (s : Session) (sequences : List Sql.Sequence) : Async (List String) := do
  if sequences.isEmpty then return []
  match ← s.exec (.statement Sql.sequencesQuery) with
  | .rows r => return Sql.sequencesDiff sequences r.rows
  | r => return [s!"the catalog: {repr r}"]

def checkDeclared (s : Session) (schema : Schema) (sequences : List Sql.Sequence) :
    Async (List String) := do
  return (← checkTables s schema) ++ (← checkSequences s sequences)

/-- What an application does before it serves: run the migrations not yet run
(`migrateOnce`), then compare the tables `schema` declares, and the sequences its ids come
from, with the database's (`checkDeclared`). The problems, if any. An
application refuses to start on any, rather than run its transactions on tables they were not
written for, or draw ids from a sequence of another increment. -/
def prepare (cfg : Client.Config) (schema : Schema) (files : List (String × String))
    (sequences : List Sql.Sequence := []) : Async (List String) := do
  match ← connect cfg with
  | .error _ => return [s!"cannot connect to PostgreSQL at {cfg.host}:{cfg.port}"]
  | .ok s =>
    let errors ← migrateOnce s files
    let diff ← if errors.isEmpty then checkDeclared s schema sequences else pure []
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
      match ← s.exec (.statement { sql, params }) with
      | .rows _ => pure ()
      | r => errors := errors ++ [s!"{sql}: {repr r}"]
    s.close
    return errors

/-- The store as an adapter: each call on a task of its own, its result handed back as an input.
A result that finds the inbox full is dropped, which the model allows as a lost answer. -/
def handler {σ : Signature} {sys : System σ} [Hashable σ.Id] {Q A : Type}
    (port : Db.Port σ Q A) (st : Store Q A) (rt : Runtime sys) (out : σ.Out) : Async Unit := do
  if let some c := port.call out then
    background do
      let result ← try st.call c.request catch _ => pure .unknown
      discard <| rt.tryInput (port.reply { id := c.id, result })

end Lanes.Postgres.Typed
