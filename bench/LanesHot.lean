/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import HotCount
import Lanes.Services.Postgres

/-! Prototypes for hot rows (issue #533): `benchHot [port] impl=… [batch=N] [merge=1]
[attempts=N] [backoff=N] [backoffmax=N] [pool=N] [waiting=N] [cores=N]`, PostgreSQL at
`LANES_POSTGRES=host:port`. `GET /hot/<k>` adds one to key `k`'s counter and answers its new
value. Every transaction is `SERIALIZABLE`.

- `impl=loops`: the handler on loops (`Http.App.store` on `Postgres.Database`), a `get` and an
  `upsert`.
- `impl=offload`: the same handler on loops, each call on an offload thread
  (`Http.Cores.offloaded`, `Driver.call`).
- `impl=lane`: so too, a lane a key: same-key requests of the process run one call at a time.
  With `batch=N` the call runs up to `N` queued same-key requests in one transaction: each
  request's transaction in turn, or with `merge=1` one `get` and one `upsert` for them all.
- `impl=inc`: one statement, `UPDATE … SET value = value + n … RETURNING`, in a transaction of
  its own, which `default_transaction_isolation` makes `SERIALIZABLE`; each reply also says the
  transaction's isolation, and a reply that is not `serializable` fails the request. With
  `lane=1` it runs in a lane, and with `batch=N` one statement adds the batch's count.
- `impl=hot`: the library's hot rows (`Http.startHot` on `Postgres.Database`), on loops: a
  key's calls one at a time on the core that owns the key, up to `batch=N` queued calls in one
  transaction, each in turn or with `merge=1` by `HotCount.merge`, `hotwaiting=N` queued at most.

The key's row is row `rowSpacing * k` of `bench/HotCount.lean`'s table. -/

open Lanes Lanes.Db Std.Async

/-- Requests of one key in one `get` and one `upsert`. -/
def mergedRequests : List Request → Txn (List Int64)
  | [] => return []
  | q :: rest => do
    let n := rest.length + 1
    let last ← add q.key n
    return (List.range n).map fun i => last - Int64.ofNat (n - 1 - i)

/-- A batch in one transaction: each request's transaction in turn, or `mergedRequests`. -/
def batchHandler (merge : Bool) : Handler (List Request) (List Int64) where
  txn qs := if merge then mergedRequests qs else qs.mapM handler.txn

def hotRoute : Http.Route Nat := .get ("hot" /> .nat)

def bridge : Http.Bridge (Relay.sig Request Int64) where
  decode id request :=
    (Http.dispatch [hotRoute.handle fun key _ => .ok (.request id { key })] request).getD
      (.error (.text "not found\n" 404))
  encode
    | .answered id value => some (id, .text s!"{value}\n")
    | .failed id => some (id, .text "failed\n" 503)
    | .unknown id => some (id, .text "unknown\n" 504)
    | .call _ => none

def option (args : List String) (key : String) : Option Nat :=
  args.findSome? fun a => (a.dropPrefix? (key ++ "=")).bind (·.toString.toNat?)

def stringOption (args : List String) (key : String) : Option String :=
  args.findSome? fun a => (a.dropPrefix? (key ++ "=")).map (·.toString)

def postgres : IO Postgres.Client.Config := do
  let conn : Postgres.Conn.Config := { user := "lanes_trust", database := "lanes_test" }
  let some spec ← IO.getEnv "LANES_POSTGRES" | throw (IO.userError "benchHot: set LANES_POSTGRES")
  match spec.splitOn ":" with
  | [host, port] =>
    let some port := port.toNat? | throw (IO.userError s!"benchHot: LANES_POSTGRES={spec}")
    return { host, port := port.toUInt16, sslmode := .disable, conn }
  | _ => throw (IO.userError "benchHot: LANES_POSTGRES is host:port")

/-! ## A lane a key -/

abbrev Queued (A : Type) := Request × IO.Promise (Result A)

/-- The requests queued behind the call running for each key. A key with a running call has an
entry; its queue holds at most `waiting_max`. -/
structure Lane (A : Type) where
  queues : IO.Ref (Std.HashMap Nat (Array (Queued A)))
  batch_max : Nat
  waiting_max : Nat

def awaitPromise {α : Type} (p : IO.Promise α) : Async (Option α) := do
  if ← p.isResolved then return p.result?.get
  Async.ofAsyncTask (p.result?.map (sync := true) .ok)

/-- Run calls for key `k`, a batch at a time, until its queue is empty. -/
def Lane.drive {A : Type} (l : Lane A) (run : List Request → Async (List (Result A))) (k : Nat)
    (first : Array (Queued A)) : Async Unit := do
  let mut batch := first
  repeat
    let results ← try run (batch.toList.map (·.1))
      catch _ => pure (batch.toList.map fun _ => Result.unknown)
    for h : i in [0:batch.size] do
      batch[i].2.resolve (results[i]?.getD .unknown)
    let next ← l.queues.modifyGet fun m =>
      match m[k]? with
      | some queue =>
        if queue.isEmpty then (#[], m.erase k)
        else (queue.extract 0 l.batch_max, m.insert k (queue.extract l.batch_max queue.size))
      | none => (#[], m)
    if next.isEmpty then break
    batch := next

/-- A request's call: run now if no call of its key runs, else queued behind it. -/
def Lane.call {A : Type} (l : Lane A) (run : List Request → Async (List (Result A)))
    (q : Request) : Async (Result A) := do
  have : Nonempty (Result A) := ⟨.unknown⟩
  let p ← IO.Promise.new
  let role ← l.queues.modifyGet fun m =>
    match m[q.key]? with
    | some queue =>
      if queue.size < l.waiting_max then (some false, m.insert q.key (queue.push (q, p)))
      else (none, m)
    | none => (some true, m.insert q.key #[])
  match role with
  | none => return .failed .unavailable
  | some true => background (l.drive run q.key #[(q, p)])
  | some false => pure ()
  return (← awaitPromise p).getD .unknown

def spread {A : Type} (n : Nat) : Result (List A) → List (Result A)
  | .committed as => as.map .committed
  | .failed why => List.replicate n (.failed why)
  | .unknown => List.replicate n .unknown

/-! ## One statement -/

def incStatement (key n : Nat) : Postgres.Statement :=
  { sql := "UPDATE bench_counts SET value = value + $2 WHERE id = $1 RETURNING value, current_setting('transaction_isolation')"
    params := [some (toString (rowOf key)), some (toString n)], prepare := true }

def incAttempt (pool : Postgres.Pool) (checkout_ms key n : Nat) : Async (Attempt Int64) := do
  let reply ← try pool.withSession checkout_ms (fun s => s.exec (.statement (incStatement key n)))
    catch _ => return .unknown
  match reply with
  | .error _ => return .dropped
  | .ok (.rows r) =>
    match r.rows with
    | [[some v, some "serializable"]] =>
      match v.toInt? with
      | some v => return .committed (Int64.ofInt v)
      | none => return .aborted s!"value {v}"
    | [[_, iso]] => return .aborted s!"isolation {iso}"
    | _ => return .aborted "no row"
  | .ok (.error fields) =>
    let code := Postgres.Sql.sqlstate fields
    if Postgres.Sql.retryable code then return .conflict
    else if Postgres.Sql.unavailable code then return .dropped
    else return .error code
  | .ok _ => return .dropped

def incCall (st : Postgres.Typed.Driver Request Int64) (key n : Nat) : Async (Result Int64) := do
  for i in [0:st.attempts_max] do
    let a ← incAttempt st.pool st.checkout_ms key n
    if let some r := Retry.next st.attempts_max i a then return r
    let jitter := (← IO.getRandomBytes 4).foldl (fun j b => 256 * j + b.toNat) 0
    Std.Async.sleep (.ofNat (Retry.backoff_ms st.backoff_ms st.backoffMax_ms i jitter))
  return .failed .unavailable

/-- The answers of `n` increments by one, from the value after all of them. -/
def incBatch (st : Postgres.Typed.Driver Request Int64) : List Request → Async (List (Result Int64))
  | [] => return []
  | q :: rest => do
    let n := rest.length + 1
    match ← incCall st q.key n with
    | .committed last => return (List.range n).map fun i => .committed (last - Int64.ofNat (n - 1 - i))
    | .failed why => return List.replicate n (.failed why)
    | .unknown => return List.replicate n .unknown

def setSerializableDefault (cfg : Postgres.Client.Config) : IO Unit := do
  let s ← match ← (Postgres.connect cfg).block with
    | .ok s => pure s
    | .error _ => throw (IO.userError "benchHot: cannot connect")
  let r ← (s.exec (.statement
    { sql := "ALTER ROLE lanes_trust SET default_transaction_isolation TO 'serializable'" })).block
  (s.close).block
  match r with
  | .rows _ => pure ()
  | other => throw (IO.userError s!"benchHot: {repr other}")

def main (args : List String) : IO UInt32 := do
  let positional := args.filter (!·.contains '=')
  let listen := (positional.head? >>= String.toNat?).getD 8096
  let impl := (stringOption args "impl").getD "loops"
  let config : Http.ServerConfig :=
    { port := listen.toUInt16, cores := (option args "cores").getD 0, connections_max := 65536
      gate := { maxPending := 65536 } }
  let cfg ← postgres
  let problems ← (Postgres.Typed.prepare cfg [benchCounts.table] migrations).block
  unless problems.isEmpty do
    IO.eprintln s!"benchHot: the database is not ready: {problems}"
    return 1
  if impl == "inc" then setSerializableDefault cfg
  let waiting := (option args "waiting").getD 100
  let pool ← Postgres.Pool.new cfg { max := (option args "pool").getD 64, waiting_max := waiting }
  let retry (st : Postgres.Typed.Driver Request Int64) : Postgres.Typed.Driver Request Int64 :=
    { st with attempts_max := (option args "attempts").getD st.attempts_max
              backoff_ms := (option args "backoff").getD st.backoff_ms
              backoffMax_ms := (option args "backoffmax").getD st.backoffMax_ms }
  let store := retry { pool, handler }
  let batch_max := max 1 ((option args "batch").getD 1)
  let lane : Lane Int64 := { queues := ← IO.mkRef {}, batch_max, waiting_max := waiting }
  let batchStore : Postgres.Typed.Driver (List Request) (List Int64) :=
    { pool, handler := batchHandler (args.contains "merge=1"), fits := Nat.zero_le _
      attempts_max := store.attempts_max, backoff_ms := store.backoff_ms
      backoffMax_ms := store.backoffMax_ms }
  let laneRun : List Request → Async (List (Result Int64))
    | [q] => return [← store.call q]
    | qs => return spread qs.length (← batchStore.call qs)
  let onOffload (call : Request → Async (Result Int64)) : IO Http.Running :=
    Http.Cores.serveRelay bridge (Http.Cores.offloaded call) (Http.Cores.offloadedConfig config)
  let server ← match impl with
    | "loops" =>
      let db : Postgres.Database :=
        { pool, attempts_max := store.attempts_max, backoff_ms := store.backoff_ms
          backoffMax_ms := store.backoffMax_ms }
      let program : Program Request Int64 := { schema := [benchCounts.table], handler }
      let calls : Calls program := { call := store.call }
      let started : Http.Started program :=
        { calls, metrics := pure [], serve := Http.Cores.serveCalls calls (db.loops program) }
      Http.serve (.store started bridge) config
    | "offload" => onOffload store.call
    | "lane" => onOffload (lane.call laneRun)
    | "inc" =>
      if args.contains "lane=1" || batch_max > 1 then onOffload (lane.call (incBatch store))
      else onOffload fun q => incCall store q.key 1
    | "hot" =>
      let db : Postgres.Database :=
        { pool, attempts_max := store.attempts_max, backoff_ms := store.backoff_ms
          backoffMax_ms := store.backoffMax_ms }
      let program : Program Request Int64 := { schema := [benchCounts.table], handler }
      let hot : HotRows.Config Nat program :=
        { key := fun q => some q.key
          merge := if args.contains "merge=1" then merge else {}
          bounds := { batch_max, batch_pos := Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_max_left _ _)
                      waiting_max := (option args "hotwaiting").getD 8192 } }
      match ← (Http.startHot db program hot).block with
      | .ok started => Http.serve (.store started bridge) config
      | .error problems => throw (IO.userError s!"benchHot: {problems}")
    | other => throw (IO.userError s!"benchHot: impl={other}")
  IO.println s!"listening on {server.port.getD 0}"
  (← IO.getStdout).flush
  Lanes.block server.wait
  return 0
