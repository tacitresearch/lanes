/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LanesTests.Oracle.Service.Pg

/-!
Transactions open at once on a real PostgreSQL, in an interleaving the oracle chooses
(`oracles/postgres`, the oracle `histories`). Two or three clients each have a connection. One
thread advances them a round trip at a time (`Client.advance`), in the order `picks` gives, and
goes on to another client when the server says one waits for a lock (`pg_blocking_pids`, asked
on a connection of its own), so the interleaving is the one `picks` gives however slow a reply.
Each call is recorded when it begins and
when its result is known, with every answer, and the run is checked against the model
(`Pg.allows`): some order of the calls, each inside its own span, one at a time, gives every
answer and the rows read at the end.

- **Shapes.** The interleavings known to be delicate (`shapes`), which carry the check. All
  but one must meet a conflict, and a run that meets none fails.
- **Histories at random.** A first call fills the tables, then each client runs one or two
  calls: mostly a read of one of two shared rows and a write of the other, else operations,
  read-then-write steps and the outbox's transactions. Calls that only read are `READ ONLY`
  half the time. A call that enqueues may first draw its job's id from a sequence.
- **What fails a run.** The model refusing it; a call that fails for anything but a conflict or
  an abort its steps allow (`Seen.honest`); no call committing.
- **The test of the test.** The shapes and the histories run again at `REPEATABLE READ`, and
  the model must refuse at least half the shapes and one history.
- **Tables of several pages.** Each shape, and a quarter of the histories, run again on tables
  that hold `fillerRows` rows between the keys used, so that PostgreSQL's predicate locks are on
  rows and on different pages, where on a small table one page holds everything.
- **Sequences.** Blocks drawn on several connections at once are disjoint, a sequence that is
  not the one declared is found, and an id a row already holds is not given as free.

The first runs are kept in `oracles/postgres/histories.jsonl`, and `lake test` checks them
against the model again.
-/

namespace LanesTests.Oracle.Service.Histories

open Lanes.Db LanesTests.Oracle.Service.Pg
open Lanes.Db.Sql hiding Op Scan State
open Lanes (Json)
open LanesTests.Oracle.Service.Typed (Out Gen)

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
  /-- Whether a serializable server must roll an attempt back: no order of the calls gives what
  their first attempts read. -/
  conflicts : Bool := true

def ids : Lanes.Postgres.Sql.Sequence := { name := "pg_ids", block := 8 }

/-- The steps with each job enqueued under an id of a block drawn from the sequence now. -/
def drawn (w : Wire) (steps : List Step) : IO (List Step) := do
  unless steps.any (· matches .job (.enqueue ..)) do return steps
  let some first := Lanes.Postgres.Sql.Sequence.fetched { rows := ← w.rows ids.next.sql } | return steps
  return (steps.zipIdx.map fun (s, i) =>
    match s with
    | .job (.enqueue _ key due_ms) => .job (.enqueue (Int64.ofNat (first + i % ids.block)) key due_ms)
    | s => s)

/-- A call as it ended: its steps, its result, and the SQLSTATE of each error on the way. -/
structure Seen where
  steps : List Step
  result : Outcome String (List Out)
  met : List String

namespace Seen

/-- Whether the call ended as a serializable server may end it: committed, or failed because
every attempt was rolled back for a conflict, or aborted by a step that may abort it; and every
error on the way was a conflict. Any other failure is the server refusing what the model
answers. -/
def honest (s : Seen) : Bool :=
  s.met.all Lanes.Postgres.Sql.retryable && match s.result with
    | .ok _ => true
    | .failed .conflict => !s.met.isEmpty
    | .aborted _ | .failed (.refused _) => s.steps.any aborts
    | .failed .unavailable | .failed (.error _) | .unknown _ => false

def text (s : Seen) : String :=
  let result := match s.result with
    | .ok _ => "committed"
    | .aborted why => s!"aborted ({why})"
    | .failed why => s!"failed ({repr why})"
    | .unknown _ => "unknown"
  if s.met.isEmpty then result else s!"{result} after {", ".intercalate s.met}"

end Seen

/-- Run a plan: the events, and what each call met; an error if it does not end. -/
def play (control : Wire) (clients : Array Client) (plan : Plan) (draw : Bool := false)
    (filled : Bool := false) : IO (List Event × List Seen) := do
  let some first := clients[0]? | throw (IO.userError "no client")
  empty (← first.connection)
  if filled then fill (← first.connection)
  let mut events : List Event := [.inl { id := 0, request := plan.setup }]
  events := events ++ [.inr { id := 0, outcome := ← first.call plan.setup }]
  let mut queues := plan.calls
  let mut current : Array (Option Nat) := clients.map fun _ => none
  let mut next := 1
  let mut picks := plan.picks
  let mut turn := 0
  let mut traces : List Seen := []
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
    c.advance control
    -- A reply may have released another client's lock: its request runs on before the next turn.
    for other in clients do other.settle control
    if let some result ← c.result then
      let some id := (current[i]?).join | continue
      events := events ++ [.inr { id, outcome := result }]
      let steps := (events.findSome? fun | .inl call => if call.id == id then some call.request else none | .inr _ => none).getD []
      traces := traces ++ [{ steps, result, met := ((← c.running.get).map (·.met)).getD [] }]
      current := current.set! i none
      c.running.set none
  unless queues.isEmpty && current.all (·.isNone) do throw (IO.userError "a history did not end")
  events := events ++ [.inl { id := next, request := everything }]
  events := events ++ [.inr { id := next, outcome := ← first.call everything }]
  return (events, traces)

/-! ## Histories at random -/

/-- A call that reads one of two rows of a table and then writes the other: a row or a scan,
by the key or an index, then an upsert, an insert or a delete. The calls of one history share
the two rows, so each reads what another writes. -/
def linked (g : Gen) (t : Table) (a b : Row) : IO (List Step) := do
  let (a, b) := if ← chance g 2 then (a, b) else (b, a)
  let other := t.keyOf b ++ (← row g t 1000).drop t.key
  let write := match ← g.below 3 with
    | 0 => Op.upsert t other
    | 1 => .insert t other
    | _ => .delete t (t.keyOf b)
  match ← g.below 4 with
  | 0 => return [.op (.get t (t.keyOf a)), .op write]
  | 1 => return [.op (.scan (← scan g t)), .op write]
  | 2 => return [.branch (.insert t a) (← chance g 2) write]
  | _ => return [.tally (← scan g t) (← smallInt g), .op write]

def random (g : Gen) : IO Plan := do
  let clients := (← g.below 2) + 2
  let t ← g.pick tables
  let a ← row g t 1000
  let b ← row g t 1000
  let mut calls := []
  for client in [0:clients] do
    for _ in [0:(← g.below 2) + 1] do
      let steps ← if ← chance g 4 then call g tables 3 else linked g t a b
      let reads ← chance g 2
      calls := calls ++ [{ client, steps, readOnly := steps.all (·.reads) && reads : Planned }]
  let picks ← (List.range 60).mapM fun _ => g.below clients
  let rows ← (List.range 6).mapM fun _ => do return Step.op (.upsert t (← row g t 1000))
  return { setup := rows ++ (← call g tables 4 false), calls, picks, conflicts := false }

/-! ## Shapes -/

def getInt (k : Int64) : Step := .op (.get ints [.int k])

def putInt (k a : Int64) : Step := .op (.upsert ints (intRow k a))

def unique (k : Int64) (u : String) : Row := [.int k, .text u, .bytes ⟨#[k.toInt.toNat.toUInt8]⟩, .bool true, .int 0]

def below (k : Int64) : Scan := { table := ints, upper := some { value := .int k }, limit := 100 }

def above (k : Int64) : Scan := { table := ints, lower := some { value := .int k }, limit := 100 }

def byA (a : Int64) : Scan := { table := ints, index := ints.indexes.head?, eq := [.int a], limit := 100 }

def textRow (k s : String) : Row := [.text k, .text s, .null]

def byS : Scan :=
  { table := texts, index := texts.indexes.head?, lower := some { value := .text "l" },
    upper := some { value := .text "p" }, limit := 100 }

def blobRow (k : UInt8) : Row := [.bytes ⟨#[k]⟩, .bytes ⟨#[0xff, k]⟩, .bool true]

def byF : Scan := { table := blobs, index := blobs.indexes[1]?, eq := [.bool true], limit := 100 }

def mixedRow (d : Int64) : Row := [.text "é", .bytes ⟨#[0, 0xff]⟩, .bool false, .int d]

/-- The shapes run on small tables and on tables of several pages; `ints` and `uniques` alone
are filled, so a shape on another table runs twice on a small one. -/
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
        picks := [0, 1, 1, 0, 0], conflicts := false }),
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
        picks := [0, 1, 0, 1, 0, 1] }),
    ("two scans of one value of an index, each beside an insert of a row with it",
      { setup := [putInt 1 7],
        calls := [⟨0, [.op (.scan (byA 7)), putInt 20 7], false⟩, ⟨1, [.op (.scan (byA 7)), putInt 30 7], false⟩],
        picks := [0, 1, 0, 1, 0, 1] }),
    ("two scans of a range of a text index, each beside an insert into it",
      { setup := [.op (.upsert texts (textRow "k" "m"))],
        calls := [⟨0, [.op (.scan byS), .op (.upsert texts (textRow "a" "n"))], false⟩,
          ⟨1, [.op (.scan byS), .op (.upsert texts (textRow "b" "o"))], false⟩],
        picks := [0, 1, 0, 1, 0, 1] }),
    ("two scans of an index of a boolean and bytes, each beside an insert into it",
      { setup := [.op (.upsert blobs (blobRow 1))],
        calls := [⟨0, [.op (.scan byF), .op (.upsert blobs (blobRow 2))], false⟩,
          ⟨1, [.op (.scan byF), .op (.upsert blobs (blobRow 3))], false⟩],
        picks := [0, 1, 0, 1, 0, 1] }),
    ("two transactions that each read the key of four columns the other inserts",
      { setup := [],
        calls := [⟨0, [.op (.get mixed (mixedRow 1)), .op (.insert mixed (mixedRow 2))], false⟩,
          ⟨1, [.op (.get mixed (mixedRow 2)), .op (.insert mixed (mixedRow 1))], false⟩],
        picks := [0, 1, 0, 1, 0, 1] }),
    ("a transaction begun after another's commit that must come before a third, which must come before the first",
      { setup := [putInt 1 0, putInt 2 0],
        calls := [⟨0, [getInt 2, putInt 1 5], false⟩, ⟨1, [putInt 2 9], false⟩, ⟨1, [getInt 1, putInt 3 1], false⟩],
        picks := [0, 1, 1, 1, 0, 1, 1, 0] }) ]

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
      taken == .ok [.flag true] && clash == some (.ok [.flag false])),
    ("sequences, known: the last block passes the largest integer, its ids wrap to negative ones and none repeats",
      last == some (2 ^ 63 - 4) && wrapped.eraseDups.length == ids.block && wrapped.any (· < 0)),
    ("sequences: a sequence at its end gives no block", !(past matches .rows _))]

/-! ## The oracle -/

/-- A shape's record: its run, and what each call met. -/
def shapeJson (name : String) (seen : List Seen) (events : List Event) : Json :=
  Json.mkObj [("run", name), ("met", .arr (seen.map fun s => Json.str s.text).toArray),
    ("events", .arr (events.map eventJson).toArray)]

def recorded : Nat := 40

def run (host : String) (port : UInt16) : IO (List (String × Bool) × List Json) := do
  let clients ← (List.range 3).toArray.mapM fun _ => Client.new host port
  let some first := clients[0]? | return ([], [])
  let w ← first.connection
  let control ← Wire.connect host port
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
        let (events, seen) ← play control clients plan (filled := filled)
        let allowed := allowsFrom (if filled then filler else Sql.State.empty schema) events
        let witnessed := seen.all (·.honest) && seen.any (·.result matches .ok _)
          && (!plan.conflicts || seen.any (!·.met.isEmpty))
        unless allowed && witnessed do
          ok := false
          IO.println s!"  {if allowed then "no conflict, or a failure that is not one" else "not allowed"}: {seen.map (·.text)} {(runJson name events).compress.take 20000}"
        profiles := profiles ++ ["; ".intercalate (seen.map (·.text))]
        if round == 0 && !filled then lines := lines ++ [shapeJson name seen events]
      let size := if filled then s!"tables of {fillerRows} rows" else "small tables"
      for p in profiles.eraseDups do IO.println s!"  {name}, {size}: {p} ({profiles.count p} of 10)"
      checks := checks ++ [(s!"histories on PostgreSQL {version}, {name}, {size}: the model allows each of 10 runs, every failure is a conflict{if plan.conflicts then ", and each run met one" else ""}", ok)]
  let histories ← cases 300
  let start ← IO.monoMsNow
  let mut refused := 0
  let mut dishonest := 0
  let mut calls := 0
  let mut committed := 0
  let mut conflicted := 0
  let mut states : List (String × Nat) := []
  for seed in [0:histories] do
    let g : Gen := { gen := ← IO.mkRef (mkStdGen seed) }
    let filled := seed % 4 == 3
    let (events, seen) ← play control clients (← random g) (draw := seed % 2 == 0) (filled := filled)
    unless allowsFrom (if filled then filler else Sql.State.empty schema) events do
      refused := refused + 1
      IO.println s!"  not allowed, seed {seed}: {(runJson "" events).compress.take 20000}"
    for s in seen do
      unless s.honest do
        dishonest := dishonest + 1
        IO.println s!"  seed {seed}, a failure that is no conflict: {s.text}: {repr s.steps}"
    calls := calls + seen.length
    committed := committed + seen.countP (·.result matches .ok _)
    conflicted := conflicted + seen.countP (!·.met.isEmpty)
    for code in seen.flatMap (·.met) do
      states := match states.lookup code with
        | some n => (code, n + 1) :: states.filter (·.1 != code)
        | none => (code, 1) :: states
    if seed < recorded && !filled then lines := lines ++ [runJson s!"at random, seed {seed}" events]
  let took := (← IO.monoMsNow) - start
  let errors := ", ".intercalate ((states.mergeSort fun a b => decide (a.1 ≤ b.1)).map fun (code, n) => s!"{n} of {code}")
  checks := checks ++ [(s!"histories on PostgreSQL {version}: {histories} at random, a quarter on tables of {fillerRows} rows, in {took} ms, {calls} calls open at once, {committed} committed, {conflicted} met a conflict ({errors}); the model allows every one ({refused} refused), and every failure is a conflict or an abort ({dishonest} others)",
    refused == 0 && dishonest == 0 && 0 < committed && (histories < 100 || 0 < conflicted))]
  -- The same shapes and histories on a server that is not serializable: the checks must refuse.
  let weak ← (List.range 3).toArray.mapM fun _ => do
    return { (← Client.new host port) with weaker := some Lanes.Postgres.Isolation.repeatableRead }
  let mut caught : List String := []
  for (name, plan) in shapes do
    let (events, _) ← play control weak plan
    unless allows events do caught := caught ++ [name]
  let mut caughtRandom := 0
  for seed in [0:min histories 300] do
    let g : Gen := { gen := ← IO.mkRef (mkStdGen seed) }
    let (events, _) ← play control weak (← random g)
    unless allows events do caughtRandom := caughtRandom + 1
  for c in weak do c.close
  IO.println s!"  at REPEATABLE READ the model refuses: {caught}"
  checks := checks ++ [(s!"histories, the test of the test: at REPEATABLE READ the model refuses {caught.length} of the {shapes.length} shapes, and {caughtRandom} of {min histories 300} histories at random",
    shapes.length / 2 ≤ caught.length && (histories < 300 || 0 < caughtRandom))]
  checks := checks ++ (← sequences host port w)
  for c in clients do c.close
  control.close
  return (checks, lines)

/-- Whether a record is a run of the plan: its setup, its calls, two of them open at once, the
read of every row, and a conflict met if the plan must meet one. -/
def recordedAs (plan : Plan) (line : Json) (events : List Event) : Bool :=
  let requests := events.filterMap fun | .inl call => some call.request | .inr _ => none
  let middle := (requests.drop 1).dropLast
  let wanted := plan.calls.map (·.steps)
  let atOnce := (events.zip (events.drop 1)).any fun
    | (.inl a, .inl b) => 0 < a.id && 0 < b.id
    | _ => false
  let met := ((line.getObjVal? "met" >>= Json.getArr?).toOption.getD #[]).toList.filterMap (·.getStr?.toOption)
  requests.head? == some plan.setup && requests.getLast? == some everything
    && middle.length == wanted.length && wanted.all middle.contains && atOnce
    && (!plan.conflicts || met.any fun m => (m.splitOn " after ").length == 2)

def replay (lines : List Json) : List (String × Bool) :=
  let read := lines.filterMap fun line => (readRun line).map fun (name, events) => (name, line, events)
  [ (s!"histories, recorded: {read.length} runs read", read.length == lines.length && !lines.isEmpty),
    ("histories, recorded: every run is one the model allows", read.all fun (_, _, events) => allows events),
    ("histories, recorded: every shape is there with its calls, open at once, and the conflict it must meet",
      shapes.all fun (name, plan) => read.any fun (n, line, events) => n == name && recordedAs plan line events) ]

def oracle : Oracle where
  name := "histories"
  reference := "postgres"
  envVar := "LANES_POSTGRES"
  live spec := postgres spec fun cfg => run cfg.host cfg.port
  replay := replay

end LanesTests.Oracle.Service.Histories
