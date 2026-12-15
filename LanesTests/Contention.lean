/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lanes
import Lanes.Services.Postgres
import LanesTests.PostgresLive
import LanesTests.Standalone

/-! Job-claim contention: claimers and enqueuers on one jobs table over `SERIALIZABLE`, on the store in memory and on PostgreSQL, and the attempts conflicts rolled back for each job claimed. -/

namespace LanesTests.Contention

open Lanes Lanes.Db Lanes.Db.Jobs Lanes.Postgres

abbrev CDb := LanesTests.Standalone.JobsDb "lanes_contention_jobs"
def queue : Queue CDb String := { ref := LanesTests.Standalone.jobsRef "lanes_contention_jobs", payload := .text }
def ids : Sql.Sequence := { name := "lanes_contention_ids" }

structure Run where
  claimers : Nat
  enqueuers : Nat
  jobs_per_enqueuer : Nat
  /-- The jobs one claim takes at most: 1 is a claim of one job. -/
  batch_max : Nat := 1
  deadline_ms : Nat := 120000
  /-- When `true`, claim through `Store.claimDue` (`FOR UPDATE SKIP LOCKED` on PostgreSQL);
  when `false`, claim through `store.txn` (`SERIALIZABLE` `Lease.claimDue`). -/
  skipLocked : Bool := false

structure Measured where
  run : Run
  /-- Jobs finished, each once. -/
  done : Nat
  claim : Tally
  finish : Tally
  enqueue : Tally
  ms : Nat

def Measured.conflicts (m : Measured) : Nat := m.claim.conflicts + m.finish.conflicts

/-- Hundredths of `a / b`. -/
def per (a b : Nat) : String :=
  let h := a * 100 / max 1 b
  s!"{h / 100}.{if h % 100 < 10 then "0" else ""}{h % 100}"

def Measured.line (store : String) (m : Measured) : String :=
  let mode := if m.run.skipLocked then "skip-locked" else "serializable"
  s!"contention: {store} ({mode}): {m.run.claimers} claimers, {m.run.enqueuers} enqueuers, batch {m.run.batch_max}: " ++
  s!"{m.done} jobs in {m.ms} ms; per job claimed: {per m.conflicts m.done} conflicts " ++
  s!"(claims {per m.claim.conflicts m.done}, finishes {per m.finish.conflicts m.done}), " ++
  s!"{per (m.claim.attempts - m.claim.committed) m.done} claim attempts rolled back, " ++
  s!"{per m.claim.calls m.done} claim calls; enqueue conflicts {m.enqueue.conflicts}; " ++
  s!"calls failed at attempts_max: {m.claim.conflicted + m.finish.conflicted + m.enqueue.conflicted}"

def quiet (_ : Ending String) : TxnM CDb String Unit := pure ()

/-- Runs `r` on `store`, an empty jobs table: the enqueuers add their jobs while the claimers claim
and finish them, until every job is finished or the deadline passes. A call that fails is made
again, so every job is enqueued and finished once. -/
def measure (store : Store CDb String) (counts : Counts) (r : Run) : IO Measured := do
  let total := r.enqueuers * r.jobs_per_enqueuer
  let cfg : Jobs.Config := { batch_max := r.batch_max, lease_ms := 600000 }
  let done ← IO.mkRef 0
  let t0 ← IO.monoMsNow
  let late : IO Bool := return (← IO.monoMsNow) - t0 > r.deadline_ms
  let enqueue (e : Nat) : IO Unit := do
    for i in [0:r.jobs_per_enqueuer] do
      repeat
        if ← late then break
        match ← (store.txn "enqueue" (← Moment.read) (queue.enqueue s!"e{e}-{i}" "work" 0 (onErr := reprStr))).block with
        | .ok _ => break
        | .aborted _ | .failed _ | .unknown _ => pure ()
  let finish (j : Job String) : IO Unit := do
    repeat
      if ← late then break
      match ← (store.txn "finish" (← Moment.read) (Lease.finish (A := Unit) queue cfg quiet j .ok)).block with
      | .ok true => done.modify (· + 1); break
      | .ok false => break
      | .aborted _ | .failed _ | .unknown _ => pure ()
  let claim : IO Unit := do
    repeat
      if (← done.get) ≥ total then break
      if ← late then break
      let res ← if r.skipLocked then
        (store.claimDue "claim" (← Moment.read) queue cfg quiet r.batch_max).block
      else
        (store.txn "claim" (← Moment.read) (Lease.claimDue queue cfg quiet r.batch_max)).block
      match res with
      | .ok [] => IO.sleep 1
      | .ok jobs => for j in jobs do finish j
      | .aborted _ | .failed _ | .unknown _ => pure ()
  let tasks ← ((List.range r.enqueuers).map enqueue ++ List.replicate r.claimers claim).mapM
    (IO.asTask · (prio := .dedicated))
  for t in tasks do discard <| IO.wait t
  let ms := (← IO.monoMsNow) - t0
  let tallies ← counts.read
  let done ← done.get
  return { run := r, done, ms, claim := tallies.get "claim", finish := tallies.get "finish"
           enqueue := tallies.get "enqueue" }

def onMemory (r : Run) : IO Measured := do
  let counts ← Counts.new
  let mem ← Db.Memory.Database.new (counts := some counts)
  let .ok () ← mem.declareSchema [queue.table] | throw (IO.userError "contention: declares schema")
  measure (mem.store CDb String) counts r

/-- `r` on a fresh table of the server `LANES_POSTGRES` names, if it names one. -/
def onPostgres (r : Run) : IO (Option Measured) := do
  let some base ← LanesTests.PostgresLive.server | return none
  let cfg := base
  let errors ← (Postgres.Database.once cfg do
    for sql in [s!"DROP TABLE IF EXISTS {Sql.quote queue.name}", s!"DROP SEQUENCE IF EXISTS {Sql.quote ids.name}"] do
      discard <| Script.statement { sql }
    Postgres.create [queue.table] [ids]).block
  unless errors.isEmpty do throw (IO.userError s!"contention: creates the table: {errors}")
  let counts ← Counts.new
  let db ← Postgres.Database.open
    { pool := ← Pool.new cfg { max := r.claimers + r.enqueuers + 2 }, source := some ⟨ids⟩,
      counts := some counts }
  let m ← measure (db.store CDb String) counts r
  db.close.block
  return some m

/-- Live PostgreSQL verification that `Store.claimDue` (`FOR UPDATE SKIP LOCKED`) falls back to
`SERIALIZABLE` `Queue.claim` for spent jobs and unreadable poison-pill rows, running `onEnd` and
marking both rows `.failed`. -/
def postgresSkipLockedEdgeCases : IO (Option (List (String × Bool))) := do
  let some cfg ← LanesTests.PostgresLive.server | return none
  let errors ← (Postgres.Database.once cfg do
    for sql in [s!"DROP TABLE IF EXISTS {Sql.quote queue.name}", s!"DROP SEQUENCE IF EXISTS {Sql.quote ids.name}"] do
      discard <| Script.statement { sql }
    Postgres.create [queue.table] [ids]).block
  unless errors.isEmpty do throw (IO.userError s!"contention: edge cases create: {errors}")
  let db ← Postgres.Database.open
    { pool := ← Pool.new cfg { max := 4 }, source := some ⟨ids⟩ }
  let store := db.store CDb String
  let intQueue : Queue CDb Int64 :=
    { ref := LanesTests.Standalone.jobsRef "lanes_contention_jobs", payload := .int64 }
  let jobCfg : Jobs.Config := { batch_max := 4, attempts_max := 1, lease_ms := 1000 }
  -- 1. Spent job: enqueue, claim once (attempts -> 1), then claim after lease expiry -> failed + onEnd!
  let _ ← (store.txn "enq" { now_ms := 100 } (queue.enqueue "spent-1" "work" 0 (onErr := reprStr))).block
  let firstClaim ← (store.claimDue "claim" { now_ms := 100 } queue jobCfg quiet 1).block
  let gotFirst := match firstClaim with | .ok [j] => j.key == "spent-1" && j.attempts == 1 | _ => false
  -- Claim again after lease expired (now_ms = 2000 >= 1100): row is spent, must fail & run onEnd.
  let _ ← (store.claimDue "claim" { now_ms := 2000 } queue jobCfg
    (fun e => do
      -- Verify spent hook runs inside SERIALIZABLE by enqueuing a witness job inside onEnd.
      match e with
      | .failed j =>
        discard <| queue.enqueue s!"ended-{j.key}" "witness" 999999 (onErr := reprStr)
      | _ => pure ())
    1).block
  let spentAfter ← (store.query "find" { now_ms := 2000 } (queue.find "spent-1")).block
  let witnessAfter ← (store.query "find" { now_ms := 2000 } (queue.find "ended-spent-1")).block
  let spentOk := match spentAfter, witnessAfter with
    | .ok (some j), .ok (some w) => j.status == .failed && w.work == "witness"
    | _, _ => false
  -- 2. Poison-pill row: enqueue non-integer text via `queue`, claim via `intQueue` (Int64 payload).
  let _ ← (store.txn "enq" { now_ms := 3000 } (queue.enqueue "poison-1" "not-an-int" 0 (onErr := reprStr))).block
  let poisonClaim ← (store.claimDue "claim" { now_ms := 3000 } intQueue jobCfg
    (fun e => do
      match e with
      | .unreadable raw =>
        discard <| queue.enqueue s!"poisoned-{raw.key}" "dl" 999999 (onErr := reprStr)
      | _ => pure ())
    1).block
  let poisonClaimEmpty := match poisonClaim with | .ok [] => true | _ => false
  let poisonAfter ← (store.query "find" { now_ms := 3000 } (queue.find "poison-1")).block
  let poisonWitness ← (store.query "find" { now_ms := 3000 } (queue.find "poisoned-poison-1")).block
  let poisonOk := poisonClaimEmpty && match poisonAfter, poisonWitness with
    | .ok (some j), .ok (some w) => j.status == .failed && w.work == "dl"
    | _, _ => false
  -- 3. Max-lease row (`lease = Int64.maxValue`) alongside a normal due row:
  --    - Neither overflows PostgreSQL `bigint` (`22003`) nor starves the normal sibling row.
  --    - The max-lease row routes to `SERIALIZABLE` `Lease.claimEach`, wraps via Lean `Int64`,
  --      and is appended to the returned claimed batch (not dropped).
  let _ ← (store.txn "enq" { now_ms := 4000 } (queue.enqueue "maxlease-1" "w-max" 10 (onErr := reprStr))).block
  let _ ← (store.txn "enq" { now_ms := 4000 } (queue.enqueue "normal-after-max" "w-norm" 20 (onErr := reprStr))).block
  let _ ← (db.exec { sql := s!"UPDATE {Sql.quote queue.name} SET \"lease\" = 9223372036854775807 WHERE \"key\" = 'maxlease-1'" }).block
  let batchClaim ← (store.claimDue "claim" { now_ms := 4000 } queue jobCfg quiet 4).block
  let maxLeaseOk := match batchClaim with
    | .ok jobs =>
      jobs.any (fun j => j.key == "maxlease-1" && j.lease == Int64.minValue && j.attempts == 1) &&
      jobs.any (fun j => j.key == "normal-after-max" && j.lease == 1 && j.attempts == 1)
    | .aborted _ | .failed _ | .unknown _ => false
  db.close.block
  return some [
    ("contention: postgres skip-locked: first claim leases unspent job", gotFirst),
    ("contention: postgres skip-locked: spent job falls back to SERIALIZABLE and runs onEnd", spentOk),
    ("contention: postgres skip-locked: poison-pill row dead-letters and runs onEnd", poisonOk),
    ("contention: postgres skip-locked: lease = Int64.maxValue falls back without 22003 overflow and returns claimed job", maxLeaseOk)
  ]

/-- Each job enqueued is finished once, and every call ended. -/
def Measured.ok (m : Measured) : Bool :=
  m.done == m.run.enqueuers * m.run.jobs_per_enqueuer && m.finish.committed ≥ m.done

/-- The small run of `lake test`: the store in memory, plus live PostgreSQL `FOR UPDATE SKIP LOCKED`
contention (4 and 8 claimers) and spent/poison fallback tests when `LANES_POSTGRES` is set. -/
def small : IO (List (String × Bool)) := do
  let m ← onMemory { claimers := 2, enqueuers := 2, jobs_per_enqueuer := 20 }
  let mut results := [
    ("contention: two claimers and two enqueuers on the store in memory finish every job once, with no conflict",
      m.ok && m.conflicts == 0)
  ]
  if let some p4 ← onPostgres { claimers := 4, enqueuers := 2, jobs_per_enqueuer := 50, skipLocked := true } then
    IO.eprintln (p4.line "postgres")
    results := results ++ [
      ("contention: postgres skip-locked, 4 claimers: every job finished once with zero claim conflicts",
        p4.ok && p4.claim.conflicts == 0)
    ]
  if let some p8 ← onPostgres { claimers := 8, enqueuers := 2, jobs_per_enqueuer := 50, skipLocked := true } then
    IO.eprintln (p8.line "postgres")
    results := results ++ [
      ("contention: postgres skip-locked, 8 claimers: every job finished once with zero claim conflicts",
        p8.ok && p8.claim.conflicts == 0)
    ]
  if let some edge ← postgresSkipLockedEdgeCases then
    results := results ++ edge
  return results

/-- The measurement of `lake exe lanesCheck --large`: 1, 2, 4 and 8 claimers beside 2 enqueuers,
each claim of one job, then 8 claimers each claiming up to 4, on the store in memory and on
PostgreSQL (both `SERIALIZABLE` and `FOR UPDATE SKIP LOCKED`). -/
def large : IO (List (String × Bool)) := do
  let mut results := []
  for (claimers, batch_max) in [(1, 1), (2, 1), (4, 1), (8, 1), (8, 4)] do
    let r : Run := { claimers, enqueuers := 2, jobs_per_enqueuer := 200, batch_max }
    let m ← onMemory r
    IO.eprintln (m.line "memory")
    results := results ++ [(s!"contention: memory, {claimers} claimers of {batch_max}: every job finished once", m.ok)]
    if let some p ← onPostgres r then
      IO.eprintln (p.line "postgres")
      results := results ++ [(s!"contention: postgres, {claimers} claimers of {batch_max}: every job finished once", p.ok)]
    if let some ps ← onPostgres { r with skipLocked := true } then
      IO.eprintln (ps.line "postgres")
      results := results ++ [(s!"contention: postgres skip-locked, {claimers} claimers of {batch_max}: every job finished once with zero claim conflicts",
        ps.ok && ps.claim.conflicts == 0)]
  return results

end LanesTests.Contention
