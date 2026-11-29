/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Tests.Oracle.Service.Pg

/-!
Transactions open at once on a real PostgreSQL, in an interleaving the oracle chooses
(`oracles/postgres`, the oracle `histories`). Two or three clients each have a connection. One
thread advances them a round trip at a time (`Client.advance`), in the order `picks` gives, and
goes on to another client when one waits for a lock. Each call is recorded when it begins and
when its result is known, with every answer, and the run is checked against the model
(`State.run`): some order of the calls, each inside its own span, one at a time, gives every
answer and the rows read at the end.

- **Histories at random.** A first call fills the tables, then each client runs one or two calls
  on the same few keys: operations, read-then-write steps, the outbox's transactions, and calls
  that only read, half of them `READ ONLY`. A call that enqueues may first draw its job's id
  from a sequence.
- **Shapes.** The interleavings known to be delicate, each run several times (`shapes`).
- **Tables of several pages.** Each shape, and a quarter of the histories, run again on tables
  that hold `fillerRows` rows between the keys used, so that PostgreSQL's predicate locks are on
  rows and on different pages, where on a small table one page holds everything.
- **Sequences.** Blocks drawn on several connections at once are disjoint, a sequence that is
  not the one declared is found, and an id a row already holds is not given as free.

The first runs are kept in `oracles/postgres/histories.jsonl`, and `lake test` checks them
against the model again.
-/

namespace Tests.Oracle.Service.Histories

open Lanes.Db Tests.Oracle.Service.Pg
open Lanes (Json)
open Tests.Oracle.Service.Typed (Out Gen)

structure Planned where
  client : Nat
  steps : List Step
  readOnly : Bool := false

structure Plan where
  /-- A first call, alone. -/
  setup : List Step
  calls : List Planned
  /-- The client to advance, turn by turn; after the last, each in turn. -/
  picks : List Nat := []
  attempts_max : Nat := 2

def ids : Lanes.Postgres.Sql.Sequence := { name := "pg_ids", block := 8 }

/-- The steps with each job enqueued under an id of a block drawn from the sequence now. -/
def drawn (w : Wire) (steps : List Step) : IO (List Step) := do
  unless steps.any (· matches .job (.enqueue ..)) do return steps
  let some first := Lanes.Postgres.Sql.Sequence.fetched { rows := ← w.rows ids.next.sql } | return steps
  return (steps.zipIdx.map fun (s, i) =>
    match s with
    | .job (.enqueue _ key due_ms) => .job (.enqueue (Int64.ofNat (first + i % ids.block)) key due_ms)
    | s => s)

/-- What one call met: its result and the SQLSTATE of each error on the way. -/
def met (r : Running) : String :=
  let result := match r.result with
    | some (.committed _) => "committed"
    | some (.failed why) => s!"failed ({repr why})"
    | some .unknown => "unknown"
    | none => "unfinished"
  if r.met.isEmpty then result else s!"{result} after {", ".intercalate r.met}"

/-- Run a plan: the events, and what each call met; an error if it does not end. -/
def play (clients : Array Client) (plan : Plan) (draw : Bool := false) (filled : Bool := false)
    (wait_ms : Nat := 2) : IO (List Event × List String) := do
  let some first := clients[0]? | throw (IO.userError "no client")
  empty (← first.connection)
  if filled then fill (← first.connection)
  let mut events : List Event := [.inl { id := 0, request := plan.setup }]
  events := events ++ [.inr { id := 0, result := ← first.call plan.setup }]
  let mut queues := plan.calls
  let mut current : Array (Option Nat) := clients.map fun _ => none
  let mut next := 1
  let mut picks := plan.picks
  let mut turn := 0
  let mut traces : List String := []
  for _ in [0:100000] do
    if queues.isEmpty && current.all (·.isNone) then break
    let i ← match picks with
      | p :: rest => picks := rest; pure (p % clients.size)
      | [] => turn := turn + 1; pure (turn % clients.size)
    let some c := clients[i]? | continue
    if (current[i]?).join.isNone then
      let some at_ := queues.findIdx? (·.client == i) | continue
      let some p := queues[at_]? | continue
      queues := queues.eraseIdx at_
      let steps ← if draw then drawn (← c.connection) p.steps else pure p.steps
      events := events ++ [.inl { id := next, request := steps }]
      current := current.set! i (some next)
      next := next + 1
      c.start steps p.readOnly plan.attempts_max
    c.advance wait_ms
    if let some result ← c.result then
      let some id := (current[i]?).join | continue
      events := events ++ [.inr { id, result }]
      traces := traces ++ [((← c.running.get).map met).getD ""]
      current := current.set! i none
      c.running.set none
  unless queues.isEmpty && current.all (·.isNone) do throw (IO.userError "a history did not end")
  events := events ++ [.inl { id := next, request := everything }]
  events := events ++ [.inr { id := next, result := ← first.call everything }]
  return (events, traces)

/-! ## Histories at random -/

def on : List Table := [ints, uniques]

def random (g : Gen) : IO Plan := do
  let clients := (← g.below 2) + 2
  let mut calls := []
  for client in [0:clients] do
    for _ in [0:(← g.below 2) + 1] do
      let steps ← call g on 3
      calls := calls ++ [{ client, steps, readOnly := steps.all (·.reads) && (← chance g 2) : Planned }]
  let picks ← (List.range 60).mapM fun _ => g.below clients
  return { setup := ← call g on 6 false, calls, picks }

/-! ## Shapes -/

def getInt (k : Int64) : Step := .op (.get ints [.int k])

def putInt (k a : Int64) : Step := .op (.upsert ints (intRow k a))

def unique (k : Int64) (u : String) : Row := [.int k, .text u, .bytes ⟨#[k.toInt.toNat.toUInt8]⟩, .bool true, .int 0]

def below (k : Int64) : Scan := { table := ints, upper := some { value := .int k }, limit := 100 }

def above (k : Int64) : Scan := { table := ints, lower := some { value := .int k }, limit := 100 }

def shapes : List (String × Plan) :=
  [ ("two inserts of one key",
      { setup := [], calls := [⟨0, [.op (.insert ints (intRow 1 1))], false⟩, ⟨1, [.op (.insert ints (intRow 1 2))], false⟩],
        picks := [0, 1, 0, 1] }),
    ("two transactions that each read the row the other writes",
      { setup := [putInt 1 0, putInt 2 0],
        calls := [⟨0, [getInt 1, putInt 2 10], false⟩, ⟨1, [getInt 2, putInt 1 20], false⟩],
        picks := [0, 1, 0, 1, 0, 1] }),
    ("a read of a key, then a write, while another inserts the key",
      { setup := [], calls := [⟨0, [getInt 3, .tally (below 5) 9], false⟩, ⟨1, [.op (.insert ints (intRow 3 1))], false⟩],
        picks := [0, 1, 1, 0, 0] }),
    ("two transactions that each insert a key they read was free",
      { setup := [], calls := [⟨0, [.incr 3], false⟩, ⟨1, [.incr 3], false⟩], picks := [0, 1, 0, 1, 0, 1] }),
    ("two increments of one row",
      { setup := [putInt 1 0], calls := [⟨0, [.incr 1], false⟩, ⟨1, [.incr 1], false⟩], picks := [0, 1, 0, 1, 0, 1] }),
    ("two scans, each beside an insert into the other's range",
      { setup := [putInt 1 0, putInt 10 0],
        calls := [⟨0, [.tally (below 5) 9], false⟩, ⟨1, [.tally (above 9) 2], false⟩], picks := [0, 1, 0, 1, 0, 1] }),
    ("a read-only query between two writers",
      { setup := [putInt 1 0, putInt 2 0],
        calls := [⟨0, [getInt 1, getInt 2, putInt 1 (-11)], false⟩, ⟨1, [putInt 2 20], false⟩,
          ⟨2, [getInt 1, getInt 2], true⟩],
        picks := [0, 0, 1, 1, 2, 2, 2, 0, 0] }),
    ("an insert that finds its key, beside a delete of its row",
      { setup := [putInt 1 0],
        calls := [⟨0, [.branch (.insert ints (intRow 1 5)) false (.upsert ints (intRow 7 0))], false⟩,
          ⟨1, [getInt 7, .op (.delete ints [.int 1])], false⟩],
        picks := [0, 0, 1, 1, 0, 1] }),
    ("an update that finds no row, beside an insert of it",
      { setup := [],
        calls := [⟨0, [.branch (.update ints (intRow 1 5)) false (.upsert ints (intRow 7 0))], false⟩,
          ⟨1, [getInt 7, .op (.insert ints (intRow 1 0))], false⟩],
        picks := [0, 0, 1, 1, 0, 1] }),
    ("a delete that finds no row, beside an insert of it",
      { setup := [],
        calls := [⟨0, [.branch (.delete ints [.int 1]) false (.upsert ints (intRow 7 0))], false⟩,
          ⟨1, [getInt 7, .op (.insert ints (intRow 1 0))], false⟩],
        picks := [0, 0, 1, 1, 0, 1] }),
    ("an upsert a unique index refuses, beside a delete of the row in its way",
      { setup := [.op (.insert uniques (unique 1 "a"))],
        calls := [⟨0, [.branch (.upsert uniques (unique 2 "a")) false (.upsert ints (intRow 7 0))], false⟩,
          ⟨1, [getInt 7, .op (.delete uniques [.int 1])], false⟩],
        picks := [0, 0, 1, 1, 0, 1] }),
    ("two inserts of one value of a unique index",
      { setup := [], calls := [⟨0, [.op (.insert uniques (unique 1 "a"))], false⟩, ⟨1, [.op (.insert uniques (unique 2 "a"))], false⟩],
        picks := [0, 1, 0, 1] }),
    ("two claims of one job",
      { setup := [.job (.enqueue 1 "x" 0)], calls := [⟨0, [.job (.claim 1 5)], false⟩, ⟨1, [.job (.claim 1 5)], false⟩],
        picks := [0, 1, 0, 1, 0, 1] }),
    ("two jobs enqueued under one key",
      { setup := [], calls := [⟨0, [.job (.enqueue 1 "x" 0)], false⟩, ⟨1, [.job (.enqueue 2 "x" 0)], false⟩],
        picks := [0, 1, 0, 1, 0, 1] }),
    ("a finish beside a claim of the same job",
      { setup := [.job (.enqueue 1 "x" 0), .job (.claim 1 5)],
        calls := [⟨0, [.job (.finish 1 1 6 false)], false⟩, ⟨1, [.job (.claim 1 100000)], false⟩],
        picks := [0, 1, 0, 1, 0, 1] }) ]

/-! ## Sequences -/

def sequenceRows (w : Wire) : IO (List (List (Option String))) := w.rows Lanes.Postgres.Sql.sequencesQuery.sql

/-- The blocks `tasks` connections draw at once, `each` a connection. -/
def blocks (host : String) (port : UInt16) (tasks each : Nat) : IO (List Nat) := do
  let drawing ← (List.range tasks).mapM fun _ => IO.asTask (prio := .dedicated) do
    let w ← Wire.connect host port
    let mut got := []
    for _ in [0:each] do
      if let some first := Lanes.Postgres.Sql.Sequence.fetched { rows := ← w.rows ids.next.sql } then got := first :: got
    w.close
    return got
  return (← drawing.mapM fun t => IO.ofExcept t.get).flatten

def sequences (host : String) (port : UInt16) (w : Wire) : IO (List (String × Bool)) := do
  let diff := fun (declared : Lanes.Postgres.Sql.Sequence) => do
    return Lanes.Postgres.Sql.sequencesDiff [declared] (← sequenceRows w)
  let other : Lanes.Postgres.Sql.Sequence := { name := "pg_other", block := 8 }
  let made := fun (suffix : String) => do
    discard <| w.rows "DROP SEQUENCE IF EXISTS pg_other"
    discard <| w.rows s!"CREATE SEQUENCE pg_other {suffix}"
    diff other
  let cycles ← made "INCREMENT BY 8 MINVALUE 1 MAXVALUE 100 CYCLE"
  let down ← made "INCREMENT BY -8"
  let one ← made ""
  let got ← blocks host port 8 250
  let sorted := got.mergeSort (· ≤ ·)
  let apart := (sorted.zip (sorted.drop 1)).all fun (a, b) => a + ids.block ≤ b
  let next := (got.foldl max 0) + 3 * ids.block
  let c ← Client.new host port
  empty w
  let taken ← c.call [.op (.insert ints (intRow (Int64.ofNat next) 0))]
  let mut clash := none
  for _ in [0:8] do
    let some first := Lanes.Postgres.Sql.Sequence.fetched { rows := ← w.rows ids.next.sql } | break
    if first == next then clash := some (← c.call [.op (.insert ints (intRow (Int64.ofNat first) 1))])
  c.close
  discard <| w.rows s!"ALTER SEQUENCE pg_ids RESTART WITH {2 ^ 63 - 4}"
  let last := Lanes.Postgres.Sql.Sequence.fetched { rows := ← w.rows ids.next.sql }
  let past ← w.sql ids.next.sql
  let wrapped := (List.range ids.block).map fun i => (Int64.ofNat (2 ^ 63 - 4 + i)).toInt
  return [("sequences: the sequence created is the one declared", (← diff ids).isEmpty),
    ("sequences: a sequence of another increment is found", (← diff { ids with block := 4 }).length == 1),
    ("sequences: a sequence that is not there is found", (← diff { ids with name := "pg_none" }).length == 1),
    ("sequences: a sequence that cycles is found", cycles.length == 1),
    ("sequences: a sequence that counts down is found", down.length == 1),
    ("sequences: a sequence of increment 1 is found", one.length == 1),
    (s!"sequences: {got.length} blocks drawn on 8 connections at once are disjoint", got.length == 2000 && apart),
    ("sequences: an id that a row already holds is given all the same, and the insert under it answers false",
      taken == .committed [.flag true] && clash == some (.committed [.flag false])),
    ("sequences, known: the last block passes the largest integer, its ids wrap to negative ones and none repeats",
      last == some (2 ^ 63 - 4) && wrapped.eraseDups.length == ids.block && wrapped.any (· < 0)),
    ("sequences: a sequence at its end gives no block", !(past matches .rows _))]

/-! ## The oracle -/

def recorded : Nat := 40

def run (host : String) (port : UInt16) : IO (List (String × Bool) × List Json) := do
  let clients ← (List.range 3).toArray.mapM fun _ => Client.new host port
  let some first := clients[0]? | return ([], [])
  let w ← first.connection
  let errors ← create w
  unless errors.isEmpty do return ([(s!"histories: the schema is created: {errors}", false)], [])
  discard <| w.rows "DROP SEQUENCE IF EXISTS pg_ids"
  discard <| w.rows ids.create.sql
  let version ← serverVersion w
  let mut checks := []
  let mut lines := []
  for (name, plan) in shapes do
    for filled in [false, true] do
      let mut ok := true
      let mut profiles : List String := []
      for round in [0:10] do
        let (events, traces) ← play clients plan (filled := filled)
        unless allowsFrom (if filled then filler else Db.empty schema) events do
          ok := false
          IO.println s!"  not allowed: {(runJson name events).compress.take 20000}"
        profiles := profiles ++ ["; ".intercalate traces]
        if round == 0 && !filled then lines := lines ++ [runJson name events]
      let size := if filled then s!"tables of {fillerRows} rows" else "small tables"
      for p in profiles.eraseDups do IO.println s!"  {name}, {size}: {p} ({profiles.count p} of 10)"
      checks := checks ++ [(s!"histories on PostgreSQL {version}, {name}, {size}: the model allows each of 10 runs", ok)]
  let histories ← cases 300
  let start ← IO.monoMsNow
  let mut refused := 0
  let mut calls := 0
  let mut committed := 0
  let mut states : List (String × Nat) := []
  for seed in [0:histories] do
    let g : Gen := { gen := ← IO.mkRef (mkStdGen seed) }
    let filled := seed % 4 == 3
    let (events, traces) ← play clients (← random g) (draw := seed % 2 == 0) (filled := filled)
    unless allowsFrom (if filled then filler else Db.empty schema) events do
      refused := refused + 1
      IO.println s!"  not allowed, seed {seed}: {(runJson "" events).compress.take 20000}"
    calls := calls + traces.length
    committed := committed + (traces.filter (·.startsWith "committed")).length
    for t in traces do
      for code in ((t.splitOn " after ").drop 1).flatMap (·.splitOn ", ") do
        states := match states.lookup code with
          | some n => (code, n + 1) :: states.filter (·.1 != code)
          | none => (code, 1) :: states
    if seed < recorded && !filled then lines := lines ++ [runJson s!"at random, seed {seed}" events]
  let took := (← IO.monoMsNow) - start
  let errors := ", ".intercalate ((states.mergeSort fun a b => decide (a.1 ≤ b.1)).map fun (code, n) => s!"{n} of {code}")
  checks := checks ++ [(s!"histories on PostgreSQL {version}: {histories} at random, a quarter on tables of {fillerRows} rows, in {took} ms, {calls} calls open at once, {committed} committed, errors met: {errors}; the model allows every one ({refused} refused)",
    refused == 0)]
  checks := checks ++ (← sequences host port w)
  for c in clients do c.close
  return (checks, lines)

def replay (lines : List Json) : List (String × Bool) :=
  let read := lines.filterMap readRun
  [ (s!"histories, recorded: {read.length} runs read", read.length == lines.length && !lines.isEmpty),
    ("histories, recorded: every run is one the model allows", read.all fun (_, events) => allows events),
    ("histories, recorded: every shape is there", shapes.all fun (name, _) => read.any (·.1 == name)) ]

def oracle : Oracle where
  name := "histories"
  reference := "postgres"
  envVar := "LANES_POSTGRES"
  live := run
  replay := replay

end Tests.Oracle.Service.Histories
