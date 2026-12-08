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
  s!"contention: {store}: {m.run.claimers} claimers, {m.run.enqueuers} enqueuers, batch {m.run.batch_max}: " ++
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
        match ← (store.txn "enqueue" (queue.enqueueM s!"e{e}-{i}" "work" 0)).block with
        | .ok _ => break
        | .aborted _ | .failed _ | .unknown _ => pure ()
  let finish (j : Job String) : IO Unit := do
    repeat
      if ← late then break
      match ← (store.txn "finish" (Lease.finishM queue cfg quiet j.id j.lease .ok)).block with
      | .ok true => done.modify (· + 1); break
      | .ok false => break
      | .aborted _ | .failed _ | .unknown _ => pure ()
  let claim : IO Unit := do
    repeat
      if (← done.get) ≥ total || (← late) then break
      match ← (store.txn "claim" (Lease.claimDueM queue cfg quiet r.batch_max)).block with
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
  let some (host, port) ← LanesTests.PostgresLive.server | return none
  let cfg := LanesTests.PostgresLive.config host port "lanes_trust" none
  let .ok s ← (connect cfg).block | throw (IO.userError "contention: connects")
  for sql in [s!"DROP TABLE IF EXISTS {Sql.quote queue.name}", s!"DROP SEQUENCE IF EXISTS {Sql.quote ids.name}"] do
    discard <| (s.exec (.statement { sql })).block
  let errors ← (Typed.create s [queue.table] [ids]).block
  (s.close).block
  unless errors.isEmpty do throw (IO.userError s!"contention: creates the table: {errors}")
  let counts ← Counts.new
  let pool ← Pool.new cfg { max := r.claimers + r.enqueuers + 2 }
  let db : Postgres.Database := { pool, source := some (← Typed.Source.new ids), counts := some counts }
  let m ← measure (db.store CDb String) counts r
  db.close.block
  return some m

/-- Each job enqueued is finished once, and every call ended. -/
def Measured.ok (m : Measured) : Bool :=
  m.done == m.run.enqueuers * m.run.jobs_per_enqueuer && m.finish.committed ≥ m.done

/-- The small run of `lake test`: the store in memory, which runs one transaction at a time, so
no claim conflicts. -/
def small : IO (List (String × Bool)) := do
  let m ← onMemory { claimers := 2, enqueuers := 2, jobs_per_enqueuer := 20 }
  return [("contention: two claimers and two enqueuers on the store in memory finish every job once, with no conflict",
    m.ok && m.conflicts == 0)]

/-- The measurement of `lake exe lanesCheck --large`: 1, 2, 4 and 8 claimers beside 2 enqueuers,
each claim of one job, then 8 claimers each claiming up to 4, on the store in memory and on
PostgreSQL. -/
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
  return results

end LanesTests.Contention
