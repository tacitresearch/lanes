/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LanesTests.Oracle.Service.Db
import Lanes.Services.Sqlite.IO.Database

/-!
The typed store on SQLite (`Sqlite.Database`) against the SQLite it links (`oracles/sqlite`):
`LanesTests/Oracle/Service/Db.lean`'s transactions, over its two tables, run through the store on a
file with four connections.

- **One call at a time**, every answer is compared with the Lean meaning (`DbM.run`) on the
  database the earlier calls left, a last call reads every row, and the model allows the run.
- **Three calls at once**, on the same few keys, and the run is checked against the model
  (`Check.Service.model`, by `StoreTrace.allows`).

Each run is kept in `oracles/sqlite/sqlite.jsonl`, one run a line, and `lake test` checks the record
against the model again, and makes a smaller run of its own.
-/

namespace LanesTests.Oracle.Service.SqliteStore

open scoped Lanes.Testing.VacuousDb

open Lanes Lanes.Db Lanes.Db.Sql
open LanesTests.Oracle.Service.Typed

def openDb : IO Sqlite.Database := do
  let path := (← IO.FS.createTempDir) / "oracle.db"
  let migration := String.intercalate ";\n" (schema.flatMap Sqlite.Sql.create) ++ ";\n"
  let db ← Sqlite.Database.open path.toString [("0001_tables.sql", migration)] (cfg := { attempts_max := 20 })
  match ← (db.prepareSchema schema).block with
  | [] => return db
  | e => throw (IO.userError s!"sqlite oracle: the schema starts: {e}")

/-- One call at a time, each answer compared with the meaning; the run, and the calls whose
answers differ. -/
def sequential (seed calls : Nat) : IO (List Event × List String) := do
  let dbStore ← openDb
  let g : Gen := { gen := ← IO.mkRef (mkStdGen seed) }
  let mut db := Sql.State.empty schema
  let mut events : List Event := []
  let mut wrong : List String := []
  for id in [0:calls + 1] do
    let steps ← if id == calls then pure everything else g.call
    let outcome ← ((dbStore.store _ _).txn "oracle" (← Moment.read) (stepsTxn steps)).block
    events := events ++ [.inl { id, request := steps }, .inr { id, outcome }]
    match (stepsTxn steps).run {} (fun i => Int64.ofNat i) 0 db, outcome with
    | .ok (outs, db', _), .ok outs' =>
      if outs == outs' then db := db' else wrong := wrong ++ [s!"{repr steps}: {repr outs'}, not {repr outs}"]
    | .error _, .aborted _ => pure ()
    | expected, _ => wrong := wrong ++ [s!"{repr steps}: {repr outcome}, not {repr (expected.map (·.1))}"]
  return (events, wrong)

/-- Rounds of three calls at once on the same few keys. -/
def concurrent (seed rounds : Nat) : IO (List Event) := do
  let dbStore ← openDb
  let g : Gen := { gen := ← IO.mkRef (mkStdGen seed) }
  let events ← IO.mkRef ([] : List Event)
  for round in [0:rounds] do
    let tasks ← (List.range 3).mapM fun k => do
      let id := round * 3 + k
      let steps ← g.call
      events.modify (· ++ [.inl { id, request := steps }])
      IO.asTask do
        let outcome ← ((dbStore.store _ _).txn "oracle" (← Moment.read) (stepsTxn steps)).block
        events.modify (· ++ [.inr { id, outcome }])
    for t in tasks do discard <| IO.wait t
  events.get

def runs (sequentialSeeds concurrentSeeds : Nat) : IO (List (String × Bool) × List Json) := do
  let mut checks := []
  let mut lines := []
  for seed in [0:sequentialSeeds] do
    let (events, wrong) ← sequential seed 25
    for w in wrong.take 3 do IO.println s!"  differs: {w}"
    checks := checks ++ [(s!"typed store on sqlite, one call at a time, seed {seed}: every answer is the meaning's, and the model allows the run",
      wrong.isEmpty && allows events)]
    lines := lines ++ [runJson s!"one at a time, seed {seed}" events]
  for seed in [0:concurrentSeeds] do
    let events ← concurrent seed 8
    let ok := allows events
    unless ok do IO.println s!"  not allowed: {(runJson "" events).compress}"
    let committed := events.countP fun | .inr { outcome := .ok _, .. } => true | _ => false
    let ended := events.countP fun
      | .inr { outcome := .ok _, .. } | .inr { outcome := .aborted _, .. } => true
      | _ => false
    checks := checks ++ [(s!"typed store on sqlite, three at once, seed {seed}: {committed} of 24 committed, the rest aborted, and the model allows the run",
      ok && ended == 24)]
    lines := lines ++ [runJson s!"three at once, seed {seed}" events]
  return (checks, lines)

def replay (lines : List Json) : List (String × Bool) :=
  let read := lines.filterMap readRun
  [ (s!"typed store on sqlite, recorded: {read.length} runs read", read.length == lines.length && !lines.isEmpty),
    ("typed store on sqlite, recorded: every run is one the model allows", read.all fun (_, events) => allows events) ]

def oracle : Oracle where
  name := "sqlite"
  reference := "sqlite"
  envVar := ""
  live _ _ := runs 20 10
  replay := replay

/-- For `lake test`: a run of its own, smaller than the recorded one. -/
def live : IO (List (String × Bool)) := return (← runs 3 2).1

end LanesTests.Oracle.Service.SqliteStore
