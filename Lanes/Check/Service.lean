/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Check.Dst
public import Lanes.Check.Lasso
public import Lanes.Db.AppWrites
public import Lanes.Db.Memory
public import Lanes.Db.Workflow
public import Lanes.Model.Mem
public import Lanes.Model.Rpc
public import Lanes.Web.LiveState
public import Lanes.Web.Application

/-! A service as a transition system: tasks of transactions and outside calls take their steps in any order, crash, and meet a store that fails (`Check.Service.ofApp`). -/

@[expose] public section

namespace Lanes.Check.Service

open Lanes.Db

/-- What a task's own process answers, stepped by `Check.Service.model`: a draw of random bytes,
streamed or branched over (`RandomMode`), or an operation of `L` on the memory of the task's
instance (`Setup.mem`), which answers at once and is never refused or `unknown`. -/
inductive LocalOp (L : Type → Type) : Type → Type 1 where
  | bytes (n : Nat) : LocalOp L { b : ByteArray // b.size = n }
  | mem {β : Type} (op : L β) : LocalOp L β

/-- A `Check.Service` task program that may draw random bytes and step its instance's memory
(`LocalOp`) in addition to queries, transactions, watches, and outside calls. Every `Workflow`
lifts via `Program.ofWorkflow`. -/
abbrev Program (S : Type) [DbState S] (E Q A R : Type) (L : Type → Type := Mem.None) :
    Type 1 :=
  Workflow.Of (QueryM S E) (TxnM S E) (LocalOp L) E Q A R

def Program.ofWorkflow {S : Type} [DbState S] {E Q A R : Type} {L : Type → Type} :
    Workflow S E Q A R → Program S E Q A R L
  | .done r => .done r
  | .query q k => .query q fun o => ofWorkflow (k o)
  | .txn c k => .txn c fun o => ofWorkflow (k o)
  | .watch q k => .watch q fun o => ofWorkflow (k o)
  | .call req dl k => .call req dl fun r => ofWorkflow (k r)
  | .offload op _ => nomatch op

/-- A program run alone on an instance that has just started, from memory `m`, with no random
draws: each draw answered with zeros, and each memory step on the memory as this program alone
leaves it. -/
def Program.alone {S : Type} [DbState S] {E Q A R : Type} {L : Type → Type} {M : Type}
    (mem : Mem L M) : M → Program S E Q A R L → Workflow S E Q A R
  | _, .done r => .done r
  | m, .query q k => .query q fun o => alone mem m (k o)
  | m, .txn c k => .txn c fun o => alone mem m (k o)
  | m, .watch q k => .watch q fun o => alone mem m (k o)
  | m, .call req dl k => .call req dl fun r => alone mem m (k r)
  | m, .offload (.bytes n) k => alone mem m (k (Http.OffloadOp.zeroBytes n))
  | m, .offload (.mem op) k => alone mem (mem.step m op).2 (k (mem.step m op).1)

/-- How `Check.Service.model` supplies `randomBytes` draws to tasks:
- `stream draws`: consume `draws x` in order per task (slicing or zero-padding each draw to `n`,
  zero-filling once exhausted).
- `branch alphabet`: branch nondeterministically over every candidate in `alphabet` at each
  `randomBytes n` step (each sliced or zero-padded to `n`; an empty alphabet falls back to a
  single all-zero draw). -/
inductive RandomMode (X : Type) where
  | stream (draws : X → List ByteArray := fun _ => [])
  | branch (alphabet : List ByteArray)

/-- What a task saw at one step: with its start, all of its memory. A query or transaction that
ran is kept as the database it ran on, and an operation on its instance's memory as the memory it
ran on; the answer of either is computed again from there. -/
inductive Seen (S A : Type) (M : Type := Unit) where
  | ran (db : S) (moment : Moment) (firstId : Int64)
  /-- A live query that ran at `version`; `spans` is none when the raw tables did not answer it. -/
  | watched (db : S) (moment : Moment) (version : Version) (spans : Option (List Span))
  | failed
  | unknown
  | replied (reply : Model.Rpc.Reply A)
  | drew (bytes : ByteArray)
  | stepped (m : M)
  deriving DecidableEq, Hashable

def ids (firstId : Int64) (n : Nat) : Int64 := firstId + Int64.ofNat n

def said {eff : Effect} {S E β : Type} [DbState S] (t : DbM eff S E β) (db : S) (moment : Moment)
    (firstId : Int64) : Outcome E β :=
  match t.run moment (ids firstId) 0 db with
  | .ok (a, _, _) => .ok a
  | .error e => .aborted e

/-- A live query's answer: the query's own, with the version and the spans the store read. -/
def watchSaid {S E β : Type} [DbState S] (q : QueryM S E β) (db : S) (moment : Moment)
    (version : Version) (spans : Option (List Span)) : Outcome E (β × Version × List Span) :=
  match said q db moment 0, spans with
  | .ok a, some spans => .ok (a, version, spans)
  | .ok _, none => .failed (.refused "the store's tables did not answer the live query")
  | .aborted e, _ => .aborted e
  | .failed why, _ => .failed why
  | .unknown why, _ => .unknown why

def rest {S E Q A R M : Type} [DbState S] : List (Seen S A M) → Workflow S E Q A R → Workflow S E Q A R
  | [], t => t
  | saw :: seen, t =>
    match t, saw with
    | .query q k, .ran db moment firstId => rest seen (k (said q db moment firstId))
    | .query _ k, .failed => rest seen (k (.failed .conflict))
    | .query _ k, .unknown => rest seen (k (.unknown Outcome.lostCommit))
    | .txn c k, .ran db moment firstId => rest seen (k (said c db moment firstId))
    | .txn _ k, .failed => rest seen (k (.failed .conflict))
    | .txn _ k, .unknown => rest seen (k (.unknown Outcome.lostCommit))
    | .watch q k, .watched db moment version spans =>
      rest seen (k (watchSaid q db moment version spans))
    | .watch _ k, .failed => rest seen (k (.failed .conflict))
    | .watch _ k, .unknown => rest seen (k (.unknown Outcome.lostCommit))
    | .call _ _ k, .replied reply => rest seen (k reply)
    | .done r, _ => .done r
    | .query q k, .replied _ | .query q k, .watched .. | .query q k, .drew _
    | .query q k, .stepped _ => .query q k
    | .txn c k, .replied _ | .txn c k, .watched .. | .txn c k, .drew _
    | .txn c k, .stepped _ => .txn c k
    | .watch q k, .replied _ | .watch q k, .ran .. | .watch q k, .drew _
    | .watch q k, .stepped _ => .watch q k
    | .call request deadline_ms k, .ran .. | .call request deadline_ms k, .failed
    | .call request deadline_ms k, .unknown | .call request deadline_ms k, .watched ..
    | .call request deadline_ms k, .drew _ | .call request deadline_ms k, .stepped _ =>
      .call request deadline_ms k

/-- What is left of a program after it saw `seen`; an operation on memory is answered again by
`mem.step` from the memory it ran on. -/
def restProgram {S E Q A R M : Type} [DbState S] {L : Type → Type} (mem : Mem L M) :
    List (Seen S A M) → Program S E Q A R L → Program S E Q A R L
  | [], t => t
  | saw :: seen, t =>
    match t, saw with
    | .query q k, .ran db moment firstId => restProgram mem seen (k (said q db moment firstId))
    | .query _ k, .failed => restProgram mem seen (k (.failed .conflict))
    | .query _ k, .unknown => restProgram mem seen (k (.unknown Outcome.lostCommit))
    | .txn c k, .ran db moment firstId => restProgram mem seen (k (said c db moment firstId))
    | .txn _ k, .failed => restProgram mem seen (k (.failed .conflict))
    | .txn _ k, .unknown => restProgram mem seen (k (.unknown Outcome.lostCommit))
    | .watch q k, .watched db moment version spans =>
      restProgram mem seen (k (watchSaid q db moment version spans))
    | .watch _ k, .failed => restProgram mem seen (k (.failed .conflict))
    | .watch _ k, .unknown => restProgram mem seen (k (.unknown Outcome.lostCommit))
    | .call _ _ k, .replied reply => restProgram mem seen (k reply)
    | .offload (.bytes n) k, .drew bytes =>
      restProgram mem seen (k (Http.OffloadOp.sliceOrPad bytes n))
    | .offload (.mem op) k, .stepped m => restProgram mem seen (k (mem.step m op).1)
    | .done r, _ => .done r
    | .query q k, .replied _ | .query q k, .watched .. | .query q k, .drew _
    | .query q k, .stepped _ => .query q k
    | .txn c k, .replied _ | .txn c k, .watched .. | .txn c k, .drew _
    | .txn c k, .stepped _ => .txn c k
    | .watch q k, .replied _ | .watch q k, .ran .. | .watch q k, .drew _
    | .watch q k, .stepped _ => .watch q k
    | .call request deadline_ms k, .ran .. | .call request deadline_ms k, .failed
    | .call request deadline_ms k, .unknown | .call request deadline_ms k, .watched ..
    | .call request deadline_ms k, .drew _ | .call request deadline_ms k, .stepped _ =>
      .call request deadline_ms k
    | .offload (.bytes n) k, .ran .. | .offload (.bytes n) k, .watched ..
    | .offload (.bytes n) k, .failed | .offload (.bytes n) k, .unknown
    | .offload (.bytes n) k, .replied _ | .offload (.bytes n) k, .stepped _ =>
      .offload (.bytes n) k
    | .offload (.mem op) k, .ran .. | .offload (.mem op) k, .watched ..
    | .offload (.mem op) k, .failed | .offload (.mem op) k, .unknown
    | .offload (.mem op) k, .replied _ | .offload (.mem op) k, .drew _ =>
      .offload (.mem op) k

/-- The least number not in `held`. -/
def leastFree (held : List Nat) : Nat :=
  ((List.range (held.length + 1)).find? (· ∉ held)).getD held.length

structure Running (X S A : Type) (M : Type := Unit) where
  start : X
  /-- Which of the tasks with its start it is while in flight (`launch`): with `start`, its
  identity, which names its steps, its crash and what fairness owes it, while its place among the
  tasks in flight moves as others finish. -/
  id : Nat
  started_ms : Nat := 0
  seen : List (Seen S A M) := []
  /-- The outside call it waits on. -/
  call : Option Nat := none
  /-- The instance it runs on, whose memory it steps and whose restart ends it. -/
  inst : Nat := 0
  deriving DecidableEq, Hashable

/-- The faults still to come: a run has finitely many. -/
structure Faults where
  crashes : Nat := 0
  restarts : Nat := 0
  dbCrashes : Nat := 0
  storeFails : Nat := 0
  storeUnknowns : Nat := 0
  callUnknowns : Nat := 0
  deriving DecidableEq, Hashable, Repr

def silent (Q A : Type) : Model.Rpc.Server Unit Q A Empty where
  init := ()
  receive _ _ := ()
  answer _ _ _ := none

/-- An application as the model runs it: the program of each start `X`, its database, the
outside it calls (with none named, an outside that answers nothing: `Closed`), and the memory
each of its instances keeps (with none named, none). -/
structure Setup (X S : Type) [DbState S] (E Q A R D OE : Type) (L : Type → Type := Mem.None)
    (M : Type := Unit) where
  task : X → Workflow S E Q A R
  /-- Optional clock-aware task builder receiving `s.now_ms` when the task starts and returning a
  `Program` that may issue `LocalOp.bytes` draws stepped according to `random`; defaults to
  ignoring the start timestamp and running `task`. -/
  taskAt : Option (Nat → X → Program S E Q A R L) := none
  /-- How `Service.model` answers `LocalOp.bytes` draws: a deterministic per-task stream or
  nondeterministic branching over a bounded alphabet. -/
  random : RandomMode X := .stream (fun _ => [])
  /-- The tasks a finished task starts. -/
  follow : X → R → List X := fun _ _ => []
  /-- Whether properties may read the result of a task. -/
  keep : X → Bool := fun _ => true
  db : S
  /-- The tables that store a database, which a live query's spans are read from; with none, a
  live query is answered with no spans. -/
  raw : Option (S → Lanes.Db.Sql.State) := none
  /-- The tables a live query may read (`Db.liveChecked`). -/
  liveTables : List String := []
  /-- Tasks started once each, in any order. -/
  todo : List X := []
  /-- Tasks that may start now, given the database, the time and the starts of those in flight. -/
  recur : S → Nat → List X → List X := fun _ _ _ => []
  tasks_max : Nat := 8
  outside : Model.Rpc.Server D Q A OE := by exact Lanes.Check.Service.silent _ _
  /-- The answers the outside may give to call `id` now. -/
  answers : D → Nat → List A := fun _ _ => []
  /-- The events the outside may have now, and the tasks each starts. -/
  events : D → List (OE × List X) := fun _ => []
  /-- The times the clock may move to; those not later than now are left out. -/
  clock : S → Nat → List Nat := fun _ _ => []
  /-- The memory each instance keeps (`Mem`): it starts at `mem.init` with its instance,
  only the `LocalOp.mem` steps of the instance's tasks change it, and it is lost when the instance
  restarts. -/
  mem : Mem L M := by exact Mem.none
  /-- How many instances serve: each task runs on one, and each instance keeps its own memory
  and restarts alone. Fewer than one is read as one. -/
  instances : Nat := 1
  now_ms : Nat := 0
  firstId : Int64 := 1
  seed : UInt64 := 0
  faults : Faults := {}

/-- An application that calls nothing outside and keeps no memory: its `outside` may be left out. -/
abbrev Closed (X S : Type) [DbState S] (E R : Type) := Setup X S E Unit Unit R Unit Empty Mem.None Unit

/-- Each start a task of one transaction whose outcome is its result: a handler under the
store's faults alone. -/
def transactions {S E Q A : Type} [DbState S] (exec : Q → TxnM S E A) (db : S) (todo : List Q)
    (faults : Faults := {}) : Closed Q S E (Outcome E A) where
  task q := .txn (exec q) .done
  db
  todo
  faults

structure State (X S A R D : Type) (M : Type := Unit) where
  db : S
  outside : D
  /-- The memory of each instance (`Setup.instanceIds`): `none` while it is as the instance
  started it (`Setup.mem.init`). It has no default: `Setup.init` gives each instance its own. -/
  mems : List (Option M)
  now_ms : Nat
  nextId : Int64
  nextCall : Nat := 0
  /-- The commits that changed the database or announced a change: a live query's version is
  their count. -/
  commits : Nat := 0
  todo : List X
  tasks : List (Running X S A M) := []
  /-- Tasks as they were when a transaction of theirs was answered `unknown`: it may commit yet.
  Each is kept under an identity of its own, which no task in flight and no other kept
  transaction holds (`State.held`, `State.lose`). -/
  lost : List (Running X S A M) := []
  results : List (X × R) := []
  faults : Faults
  deriving DecidableEq, Hashable

inductive How (A : Type) where
  | ran
  | failed
  | unknown
  | sent
  | replied (reply : Model.Rpc.Reply A)
  | drew (bytes : ByteArray)
  /-- An operation on the memory of its instance. -/
  | stepped
  deriving DecidableEq, Hashable, Repr

/-- Where a start comes from: one of the tasks to start once (`Setup.todo`), which it takes
off them, or one the application starts anew (`Setup.recur`). -/
inductive Origin where
  | todo
  | recur
  deriving DecidableEq, Hashable, Repr

/-- A task's identity: its start and its number. -/
def Running.key {X S A M : Type} (r : Running X S A M) : X × Nat := (r.start, r.id)

/-- The numbers `held` gives start `x`. -/
def idsOf {X : Type} [BEq X] (held : List (X × Nat)) (x : X) : List Nat :=
  held.filterMap fun (y, n) => if y == x then some n else none

/-- The identity a task with start `x` takes beside `held`: the least number no other with
start `x` holds. Tasks of distinct starts all take `0`, so a task's identity depends on the
history of its run only through the tasks with its start. -/
def fresh {X : Type} [BEq X] (held : List (X × Nat)) (x : X) : Nat :=
  leastFree (idsOf held x)

/-- Tasks `xs` started at `started_ms` on instance `inst`, each with the identity `fresh` gives
it beside `held` and the ones started before it. -/
def launch {X S A M : Type} [BEq X] (held : List (X × Nat)) (started_ms inst : Nat) :
    List X → List (Running X S A M)
  | [] => []
  | x :: xs =>
    { start := x, id := fresh held x, started_ms, inst }
      :: launch ((x, fresh held x) :: held) started_ms inst xs

namespace State

/-- The identities held, each a start and a number: by the tasks in flight and by the
transactions that may commit late. -/
def held {X S A R D M : Type} (s : State X S A R D M) : List (X × Nat) :=
  s.tasks.map (·.key) ++ s.lost.map (·.key)

/-- Task `r`'s transaction, answered `unknown`, is kept as `r` was when it sent it, under the
identity `fresh` gives it beside the tasks in flight and the other kept transactions: it may
commit late. -/
def lose {X S A R D M : Type} [BEq X] (r : Running X S A M) (s : State X S A R D M) :
    State X S A R D M :=
  { s with lost := s.lost ++ [{ r with id := fresh s.held r.start }] }

end State

/-- A step of the model. A task is named by its identity, its start `x` and its number
(`Running.id`); a transaction that may commit late by the identity it is kept under; and an
instance by its number. -/
inductive Label (X A OE : Type) where
  /-- `x` starts, from `origin`, on instance `inst`. -/
  | start (x : X) (origin : Origin) (inst : Nat)
  /-- The task `x` numbered `task` takes a step. -/
  | step (task : Nat) (x : X) (how : How A)
  | crash (task : Nat) (x : X)
  | restart (inst : Nat)
  | dbCrash
  | late (task : Nat) (x : X)
  /-- `e` reaches instance `inst`, where the tasks `starts` it starts run. -/
  | event (e : OE) (starts : List X) (inst : Nat)
  | tick (now_ms : Nat)
  deriving DecidableEq, Hashable, Repr

def Label.role {X A OE : Type} : Label X A OE → Dst.Role
  | .start .. | .event .. => .input
  | .step _ _ .ran | .step _ _ .sent | .step _ _ (.replied (.answer _)) | .step _ _ (.drew _)
  | .step _ _ .stepped => .progress
  | .step _ _ .failed | .step _ _ .unknown | .step _ _ (.replied .unknown) => .fault
  | .crash .. | .restart _ | .dbCrash | .late .. => .fault
  | .tick _ => .clock

def Label.kind {X A OE : Type} : Label X A OE → String
  | .start .. => "start"
  | .step _ _ .ran => "ran"
  | .step _ _ .failed => "failed"
  | .step _ _ .unknown => "unknown"
  | .step _ _ .sent => "sent"
  | .step _ _ (.replied (.answer _)) => "answered"
  | .step _ _ (.replied .unknown) => "unanswered"
  | .step _ _ (.drew _) => "drew"
  | .step _ _ .stepped => "stepped"
  | .crash .. => "crash"
  | .restart _ => "restart"
  | .dbCrash => "db_crash"
  | .late .. => "late"
  | .event .. => "event"
  | .tick _ => "tick"

/-- A compact trace label. Supply a safe task name, such as a route name. No reply,
random bytes, event payload or request is printed by the renderer. -/
def Label.describe {X A OE : Type} (name : X → String) (l : Label X A OE) : String :=
  match l with
  | .start x _ inst => s!"start {name x} on instance {inst}"
  | .step id x _ | .crash id x | .late id x => s!"{l.kind} {name x}#{id}"
  | .restart inst => s!"restart instance {inst}"
  | .event _ xs inst => s!"event on instance {inst}, starts {xs.length}"
  | .tick ms => s!"tick {ms} ms"
  | .dbCrash => l.kind

/-- A state summary for reports, without request, response, memory or database contents. -/
def State.summary {X S A R D M : Type} (s : State X S A R D M) : String :=
  s!"{s.now_ms} ms, {s.tasks.length} running, {s.lost.length} unresolved, {s.commits} commits"

section Model

/-- Whether the run of `t` reaches a write: one that does not leaves the database as it was
(`run_of_not_wrote`). -/
abbrev wrote {eff : Effect} {S E α : Type} [DbState S] :
    DbM eff S E α → Moment → (Nat → Int64) → Nat → S → Bool :=
  DbM.wrote

variable {X S E Q A R D OE : Type} [DbState S] [BEq X] {L : Type → Type} {M : Type}

namespace Setup

variable (app : Setup X S E Q A R D OE L M)

/-- The instances that serve, numbered from `0`: `instances` of them, and at least one. -/
def instanceIds : List Nat := List.range (max 1 app.instances)

def init : State X S A R D M where
  db := app.db
  outside := app.outside.init
  mems := app.instanceIds.map fun _ => none
  now_ms := app.now_ms
  nextId := app.firstId
  todo := app.todo
  faults := app.faults

/-- The memory of instance `k`. -/
def memOf (s : State X S A R D M) (k : Nat) : M := (s.mems.getD k none).getD app.mem.init

def moment (s : State X S A R D M) : Moment := { now_ms := s.now_ms, seed := app.seed }

/-- What a commit of `c` on `s` announces: the changes the store's tracked run gives of the raw
tables, or every live table when they do not answer it. -/
def changes {β : Type} (c : TxnM S E β) (s : State X S A R D M) : List Change :=
  match app.raw with
  | none => []
  | some raw =>
    match Memory.runDbMTracked true (app.moment s) (ids s.nextId) c 0 (raw s.db) with
    | .ok (_, _, _, cs, _) => Memory.announced app.liveTables cs
    | .error _ => app.liveTables.map fun table => { table, cells := [] }

/-- The count after a commit of `c` on `s`: one more, unless its run wrote nothing and it
announces nothing. Such a commit is none to a live query, and the stores count only the commits
they announce (`Lanes/Db/IO/Memory.lean`, `runTxn`). -/
def counted {β : Type} (c : TxnM S E β) (s : State X S A R D M) : Nat :=
  if wrote c (app.moment s) (ids s.nextId) 0 s.db || !(app.changes c s).isEmpty then s.commits + 1
  else s.commits

def commit {β : Type} (c : TxnM S E β) (s : State X S A R D M) : State X S A R D M :=
  match c.run (app.moment s) (ids s.nextId) 0 s.db with
  | .ok (_, db, used) =>
    { s with db, nextId := s.nextId + Int64.ofNat used, commits := app.counted c s }
  | .error _ => s

/-- The spans a live query reads of `db` after `commits` commits: those of the store's own
attempt on the raw tables, none when they do not answer it. -/
def reads {β : Type} (q : QueryM S E β) (moment : Moment) (db : S) (commits : Nat) :
    Option (List Span) :=
  match app.raw with
  | none => some []
  | some raw =>
    match liveChecked app.liveTables (Retry.loop 1 0 [Memory.watched q moment (raw db) commits]) with
    | .ok (_, _, spans) => some spans
    | .aborted _ | .failed _ | .unknown _ => none

def watched {β : Type} (q : QueryM S E β) (s : State X S A R D M) : Seen S A M :=
  .watched s.db (app.moment s) (Version.ofCount s.commits) (app.reads q (app.moment s) s.db s.commits)

def runProgram (t : Nat) (x : X) : Program S E Q A R L :=
  match app.taskAt with
  | some f => f t x
  | none => Program.ofWorkflow (app.task x)

def left (r : Running X S A M) : Program S E Q A R L :=
  restProgram app.mem r.seen (app.runProgram r.started_ms r.start)

/-- Task `i`, `r`, finished with `result`: the tasks it starts run on its instance, and its
identity is free again. -/
def finish (s : State X S A R D M) (i : Nat) (r : Running X S A M) (result : R) :
    State X S A R D M :=
  let s₁ := { s with tasks := s.tasks.eraseIdx i }
  { s₁ with
    tasks := s₁.tasks ++ launch s₁.held s.now_ms r.inst (app.follow r.start result)
    results := if app.keep r.start then s.results ++ [(r.start, result)] else s.results }

def put (s : State X S A R D M) (i : Nat) (r : Running X S A M) : State X S A R D M :=
  { s with tasks := s.tasks.set i r }

def startable (s : State X S A R D M) : List X :=
  s.todo.eraseDups ++
    (if s.tasks.length < app.tasks_max then app.recur s.db s.now_ms (s.tasks.map (·.start)) else [])

/-- A task may start on any instance. -/
def startSteps (s : State X S A R D M) : List (Label X A OE × State X S A R D M) :=
  (s.todo.eraseDups.flatMap fun x => app.instanceIds.map fun k =>
      (.start x .todo k,
        { s with todo := s.todo.erase x
                 tasks := s.tasks ++ launch s.held s.now_ms k [x] }))
    ++ (if s.tasks.length < app.tasks_max then
      (app.recur s.db s.now_ms (s.tasks.map (·.start))).flatMap fun x => app.instanceIds.map fun k =>
        (.start x .recur k, { s with tasks := s.tasks ++ launch s.held s.now_ms k [x] })
    else [])

def storeFaults (s : State X S A R D M) (i : Nat) (r : Running X S A M)
    (lose : State X S A R D M → State X S A R D M) : List (Label X A OE × State X S A R D M) :=
  (if 0 < s.faults.storeFails then
      [(.step r.id r.start .failed,
        put { s with faults := { s.faults with storeFails := s.faults.storeFails - 1 } } i
          { r with seen := r.seen ++ [.failed] })]
    else [])
    ++ (if 0 < s.faults.storeUnknowns then
      [(.step r.id r.start .unknown,
        put
          (lose { s with faults := { s.faults with storeUnknowns := s.faults.storeUnknowns - 1 } }) i
          { r with seen := r.seen ++ [.unknown] })]
    else [])

def stepTask (s : State X S A R D M) (i : Nat) (r : Running X S A M) :
    List (Label X A OE × State X S A R D M) :=
  let ran : Seen S A M := .ran s.db (app.moment s) s.nextId
  match app.left r with
  | .done result => [(.step r.id r.start .ran, app.finish s i r result)]
  | .query _ _ =>
    (.step r.id r.start .ran, put s i { r with seen := r.seen ++ [ran] })
      :: storeFaults s i r id
  | .txn c _ =>
    (.step r.id r.start .ran, put (app.commit c s) i { r with seen := r.seen ++ [ran] })
      :: storeFaults s i r (State.lose r)
  | .watch q _ =>
    (.step r.id r.start .ran, put s i { r with seen := r.seen ++ [app.watched q s] })
      :: storeFaults s i r id
  | .call request deadline_ms _ =>
    match r.call with
    | none =>
      [(.step r.id r.start .sent,
        { s with
          outside := app.outside.receive s.outside ⟨s.nextCall, deadline_ms, request⟩
          nextCall := s.nextCall + 1
          tasks := s.tasks.set i { r with call := some s.nextCall } })]
    | some id =>
      ((app.answers s.outside id).filterMap fun a =>
        (app.outside.answer s.outside id a).map fun d =>
          (.step r.id r.start (.replied (.answer a)),
            put { s with outside := d } i
              { r with seen := r.seen ++ [.replied (.answer a)], call := none }))
      ++ (if 0 < s.faults.callUnknowns then
        [(.step r.id r.start (.replied .unknown),
          put { s with faults := { s.faults with callUnknowns := s.faults.callUnknowns - 1 } } i
            { r with seen := r.seen ++ [.replied .unknown], call := none })]
      else [])
  | .offload (.bytes n) _ =>
    let candidates : List ByteArray :=
      match app.random with
      | .stream draws =>
        let drawIdx := (r.seen.filter fun | .drew _ => true | _ => false).length
        [(draws r.start)[drawIdx]?.getD .empty]
      | .branch alphabet =>
        if alphabet.isEmpty then [.empty] else alphabet
    let draws := (candidates.map fun raw => (Http.OffloadOp.sliceOrPad raw n).val).eraseDups
    draws.map fun b =>
      (.step r.id r.start (.drew b), put s i { r with seen := r.seen ++ [.drew b] })
  | .offload (.mem op) _ =>
    let m := app.memOf s r.inst
    [(.step r.id r.start .stepped,
      put { s with mems := s.mems.set r.inst (some (app.mem.step m op).2) } i
        { r with seen := r.seen ++ [.stepped m] })]

def taskSteps (s : State X S A R D M) : List (Label X A OE × State X S A R D M) :=
  s.tasks.zipIdx.flatMap fun (r, i) => app.stepTask s i r

def crashSteps (s : State X S A R D M) : List (Label X A OE × State X S A R D M) :=
  if 0 < s.faults.crashes then
    s.tasks.zipIdx.map fun (r, i) =>
      (.crash r.id r.start,
        { s with tasks := s.tasks.eraseIdx i
                 faults := { s.faults with crashes := s.faults.crashes - 1 } })
  else []

/-- An instance restarts: its tasks in flight end and its memory starts again from `mem.init`;
the other instances, and the transactions it sent that may commit late, go on. An instance with
no task in flight whose memory is as it started is not restarted: nothing would change. -/
def restartSteps (s : State X S A R D M) : List (Label X A OE × State X S A R D M) :=
  if 0 < s.faults.restarts then
    app.instanceIds.filterMap fun k =>
      if s.tasks.any (·.inst == k) || (s.mems.getD k none).isSome then
        some (.restart k,
          { s with tasks := s.tasks.filter (·.inst != k)
                   mems := s.mems.set k none
                   faults := { s.faults with restarts := s.faults.restarts - 1 } })
      else none
  else []

def dbCrashSteps (s : State X S A R D M) : List (Label X A OE × State X S A R D M) :=
  if 0 < s.faults.dbCrashes then
    [(.dbCrash,
      { s with db := DbState.clearUnlogged s.db
               commits := s.commits + 1
               tasks := []
               lost := []
               faults := { s.faults with dbCrashes := s.faults.dbCrashes - 1 } })]
  else []

def lateSteps (s : State X S A R D M) : List (Label X A OE × State X S A R D M) :=
  s.lost.zipIdx.map fun (r, i) =>
    let s' := { s with lost := s.lost.eraseIdx i }
    match app.left r with
    | .txn c _ => (.late r.id r.start, app.commit c s')
    | .done _ | .query .. | .watch .. | .call .. | .offload .. => (.late r.id r.start, s')

/-- An outside event reaches one instance, where the tasks it starts run. -/
def eventSteps (s : State X S A R D M) : List (Label X A OE × State X S A R D M) :=
  (app.events s.outside).flatMap fun (e, xs) =>
    if s.tasks.length + xs.length ≤ app.tasks_max then
      match app.outside.event s.outside e with
      | some d =>
        app.instanceIds.map fun k =>
          (.event e xs k,
            { s with outside := d
                     tasks := s.tasks ++ launch s.held s.now_ms k xs })
      | none => []
    else []

def tickSteps (s : State X S A R D M) : List (Label X A OE × State X S A R D M) :=
  ((app.clock s.db s.now_ms).filter (s.now_ms < ·)).map fun t => (.tick t, { s with now_ms := t })

def next (s : State X S A R D M) : List (Label X A OE × State X S A R D M) :=
  app.startSteps s ++ app.taskSteps s ++ crashSteps s ++ app.lateSteps s ++ app.eventSteps s
    ++ app.tickSteps s ++ app.restartSteps s ++ dbCrashSteps s

end Setup

/-- The service as the checkers take it (`Check.search`, `Check.live`, `Check.dstWithRole` with
`Label.role`). -/
def model (app : Setup X S E Q A R D OE L M) : Machine (State X S A R D M) (Label X A OE) where
  init := [app.init]
  next := app.next

/-- What a fair run owes: a task that may start does, a task that can step does, and the clock
moves when it may. -/
inductive Due (X : Type) where
  | start (x : X)
  /-- The task in flight `x` numbered `task` (`Running.id`) takes a step. -/
  | run (x : X) (task : Nat)
  | tick
  deriving DecidableEq, Hashable, Repr

/-- Weak fairness of starts, of the steps of each task in flight and of the clock. Steps are owed
to each task by its identity (`Due.run`): of two tasks with one start value, on one instance or
on two, a run that keeps stepping one while the other can step and never does is not fair. A
start is owed to a start value, on any instance. The faults are not owed, and are finitely many
(`Faults`). -/
def fairness (app : Setup X S E Q A R D OE L M) : Fairness (State X S A R D M) (Label X A OE) (Due X) where
  due s :=
    (app.startable s).map .start
      ++ (s.tasks.zipIdx.filter fun (r, i) => !(app.stepTask s i r).isEmpty).map (fun (r, _) => .run r.start r.id)
      ++ (if (app.tickSteps s).isEmpty then [] else [.tick])
  takes
    | .start x .., .start y => x == y
    | .step j x _, .run y k => j == k && x == y
    | .tick _, .tick => true
    | .start .., .run .. | .start .., .tick | .step .., .start _ | .step .., .tick
    | .tick _, .start _ | .tick _, .run .. | .crash .., _ | .restart _, _ | .dbCrash, _
    | .late .., _ | .event .., _ => false

end Model

/-! ## Route handlers as tasks -/

section Routes

open Lanes.Http

universe v w

/-- Pop the next `n`-byte draw from `draws` (slicing or padding to exact size `n`, or zero-filling
when `draws` is exhausted). -/
def Routes.drawNext (n : Nat) : List ByteArray → { b : ByteArray // b.size = n } × List ByteArray
  | [] => (OffloadOp.zeroBytes n, [])
  | raw :: rest => (OffloadOp.sliceOrPad raw n, rest)

/-- How `Service.model` interprets a route program into a `Workflow S E OQ OA R`: maps commands `Cmd`
to `TxnM S E`, lifts modelled route calls `(C, A)` into the service's outside `(OQ, OA)`, evaluates
`compute` purely, mints live tokens, and draws `randomBytes` from `draws`. -/
structure Routes (S : Type) [DbState S] (E : Type) (Cmd : Type → Type v)
    (OQ : Type := Empty) (OA : Type := Empty) (C : Type := Empty) (A : Type := Empty) (L : Type → Type := Mem.None) where
  cmd : ∀ {β : Type}, Cmd β → TxnM S E β
  liftCall : C → OQ := by intro c; exact Empty.elim c
  projectReply : Model.Rpc.Reply OA → Model.Rpc.Reply A := fun _ => .unknown
  /-- Byte arrays consumed in order by `OffloadOp.randomBytes n` steps (zero-filled once empty). -/
  draws : List ByteArray := []
  streamChunks_max : Nat := 100000
  /-- Fallback timestamp stamped onto `request.arrived_ms` when `request.arrived_ms == 0`. -/
  now_ms : Nat := 0
  /-- The token a live query's route is given, as the server gives one with no live keys. -/
  mint : String → Version → List Span → LiveToken := RouteM.defaultMint
  /-- Client WebSocket frames stepped through `WsProgram.onMessage` whenever a route upgrades via
  `Endpoint.ws` inside `Check.Service`. -/
  wsMessages : List WebSocket.Message := []

/-- The routes as a server with live keys serves `request` at `now_s`: a live query's token is
the one the server mints (`Live.Shell.mint`) under `opts`, which for a router are the options the
server runs (`Http.Router.liveOptions`), its sessions included. -/
def Routes.serving {S : Type} [DbState S] {E : Type} {Cmd : Type → Type v} {OQ OA C A : Type} {L : Type → Type}
    (rt : Routes S E Cmd OQ OA C A L) (opts : Live.Options) (keys : Auth.Keys)
    (now_s : Nat) (request : Request) : Routes S E Cmd OQ OA C A L :=
  { rt with mint := Live.Shell.mint opts keys now_s request }

/-- Override the random-byte draws consumed by `Routes.task` / `Routes.decide` for a request. -/
def Routes.withDraws {S : Type} [DbState S] {E : Type} {Cmd : Type → Type v} {OQ OA C A : Type} {L : Type → Type}
    (rt : Routes S E Cmd OQ OA C A L) (draws : List ByteArray) :
    Routes S E Cmd OQ OA C A L :=
  { rt with draws }

/-- Fold a `Handler` into a `Workflow S E OQ OA R` via `Db.Workflow.Of.fold`, threading
remaining random `draws`. -/
def Routes.foldGo {S : Type} [DbState S] {E : Type} {Cmd : Type → Type v} {OQ OA C A R : Type}
    {α : Type w} (rt : Routes S E Cmd OQ OA C A)
    (finish : α → List ByteArray → Workflow S E OQ OA R)
    (p : RouteM.Of S E Cmd C A Mem.None α) : List ByteArray → Workflow S E OQ OA R :=
  p.fold finish fun ask go ds =>
    match ask with
    | .query q => .query q fun o => go o ds
    | .txn c => .txn (rt.cmd c) fun o => go o ds
    | .watch q => .watch q fun o => go o ds
    | .call req deadline_ms =>
      .call (rt.liftCall req) deadline_ms fun reply => go (rt.projectReply reply) ds
    | .offload op =>
      match op with
      | .liveToken route v spans => go (rt.mint route v spans) ds
      | .randomBytes n =>
        let (b, ds') := Routes.drawNext n ds
        go b ds'
      | .compute f => go (f ()) ds
      | .mem op => nomatch op

/-- Step a sequence of client WebSocket frames through `prog.onMessage` inside `Workflow`. -/
def Routes.runWs {S : Type} [DbState S] {E : Type} {Cmd : Type → Type v}
    {OQ OA C A R : Type} (rt : Routes S E Cmd OQ OA C A) (observe : Response → R)
    (prog : WsProgram S E Cmd C A) :
    List WebSocket.Message → prog.State → List ByteArray → Workflow S E OQ OA R
  | [], _, _ => .done (observe { status := 101 })
  | msg :: rest, st, ds =>
    rt.foldGo (fun step ds' =>
      match step with
      | .reply st' _ => rt.runWs observe prog rest st' ds'
      | .close _ _ _ => .done (observe { status := 101 }))
      (prog.onMessage st msg) ds

/-- Finish a terminal `RouteResult S E Cmd C A L` inside `Workflow S E OQ OA R` (draining pull
streams via `StreamSource.drainRouteM` and stepping `WsProgram.onMessage` across `rt.wsMessages`). -/
def Routes.finishResult {S : Type} [DbState S] {E : Type} {Cmd : Type → Type v}
    {OQ OA C A R : Type} (rt : Routes S E Cmd OQ OA C A) (observe : Response → R) :
    RouteResult S E Cmd C A → Workflow S E OQ OA R
  | .response resp => .done (observe resp)
  | .stream status headers chunks =>
    .done (observe { status, headers, body := chunks.foldl (· ++ ·) .empty })
  | .streamPull status headers src =>
    rt.foldGo (fun body _ => .done (observe { status, headers, body }))
      (src.drainRouteM (S := S) (E := E) (Cmd := Cmd) rt.streamChunks_max) []
  | .ws prog =>
    rt.runWs observe prog rt.wsMessages prog.init rt.draws

/-- A route's program as a task of `Service.model`. -/
def Routes.task {S : Type} [DbState S] {E : Type} {Cmd : Type → Type v} {OQ OA C A R : Type}
    (rt : Routes S E Cmd OQ OA C A) (observe : Response → R)
    (p : RouteM.Of S E Cmd C A Mem.None (RouteResult S E Cmd C A)) :
    Workflow S E OQ OA R :=
  rt.foldGo (fun res _ => rt.finishResult observe res) p rt.draws

def Routes.decide {S : Type} [DbState S] {E : Type} {Cmd : Type → Type v} {OQ OA C A R : Type}
    (rt : Routes S E Cmd OQ OA C A) (router : Router S E Cmd C A) (observe : Response → R)
    (request : Request) : Workflow S E OQ OA R :=
  let baseReq : Request := { request with
    arrived_ms := if request.arrived_ms == 0 then rt.now_ms else request.arrived_ms }
  let request := Router.prepareRequest baseReq
  rt.task observe (router.decide request)

/-- Use one request for both live token minting and the router decision. With no keys
this reduces to the ordinary task. -/
def Routes.decideLive {S E : Type} [DbState S] {Cmd : Type → Type v} {OQ OA C A R : Type}
    (rt : Routes S E Cmd OQ OA C A) (router : Router S E Cmd C A) (observe : Response → R)
    (request : Request) (keys : Option Auth.Keys) (now_s : Nat) : Workflow S E OQ OA R :=
  let active := match keys with
    | none => rt
    | some k => rt.serving (router.liveOptions {}) k now_s request
  active.decide router observe request

@[simp] theorem Routes.decideLive_eq {S E : Type} [DbState S] {Cmd : Type → Type v} {OQ OA C A R : Type}
    (rt : Routes S E Cmd OQ OA C A) (router : Router S E Cmd C A) (observe : Response → R)
    (request : Request) (keys : Option Auth.Keys) (now_s : Nat) :
    rt.decideLive router observe request keys now_s =
      (match keys with
      | none => rt
      | some k => rt.serving (router.liveOptions {}) k now_s request).decide router observe request := rfl

/-- Fold a `Handler` into a `Program S E OQ OA R L`, leaving `OffloadOp.randomBytes n` as a
`LocalOp.bytes n` step so `Service.model` can stream or nondeterministically branch over draws,
and `OffloadOp.mem op` as a `LocalOp.mem op` step on the memory of the task's instance. -/
def Routes.foldProgram {S : Type} [DbState S] {E : Type} {Cmd : Type → Type v} {OQ OA C A R : Type} {L : Type → Type}
    {α : Type w} (rt : Routes S E Cmd OQ OA C A L)
    (finish : α → Program S E OQ OA R L)
    (p : RouteM.Of S E Cmd C A L α) : Program S E OQ OA R L :=
  p.fold finish fun ask go =>
    match ask with
    | .query q => .query q go
    | .txn c => .txn (rt.cmd c) go
    | .watch q => .watch q go
    | .call req deadline_ms =>
      .call (rt.liftCall req) deadline_ms fun reply => go (rt.projectReply reply)
    | .offload op =>
      match op with
      | .liveToken route v spans => go (rt.mint route v spans)
      | .randomBytes n => .offload (.bytes n) go
      | .compute f => go (f ())
      | .mem op => .offload (.mem op) go

/-- Step a sequence of client WebSocket frames through `prog.onMessage` inside `Program`. -/
def Routes.runWsProgram {S : Type} [DbState S] {E : Type} {Cmd : Type → Type v}
    {OQ OA C A R : Type} {L : Type → Type} (rt : Routes S E Cmd OQ OA C A L) (observe : Response → R)
    (prog : WsProgram S E Cmd C A L) :
    List WebSocket.Message → prog.State → Program S E OQ OA R L
  | [], _ => .done (observe { status := 101 })
  | msg :: rest, st =>
    rt.foldProgram (fun step =>
      match step with
      | .reply st' _ => rt.runWsProgram observe prog rest st'
      | .close _ _ _ => .done (observe { status := 101 }))
      (prog.onMessage st msg)

/-- Finish a terminal `RouteResult S E Cmd C A L` inside `Program S E OQ OA R`. -/
def Routes.finishResultProgram {S : Type} [DbState S] {E : Type} {Cmd : Type → Type v}
    {OQ OA C A R : Type} {L : Type → Type} (rt : Routes S E Cmd OQ OA C A L) (observe : Response → R) :
    RouteResult S E Cmd C A L → Program S E OQ OA R L
  | .response resp => .done (observe resp)
  | .stream status headers chunks =>
    .done (observe { status, headers, body := chunks.foldl (· ++ ·) .empty })
  | .streamPull status headers src =>
    rt.foldProgram (fun body => .done (observe { status, headers, body }))
      (src.drainRouteM (S := S) (E := E) (Cmd := Cmd) rt.streamChunks_max)
  | .ws prog =>
    rt.runWsProgram observe prog rt.wsMessages prog.init

/-- A route's program as a `Service.Program` whose `randomBytes` draws are stepped by
`Service.model` according to `Setup.random`. -/
def Routes.program {S : Type} [DbState S] {E : Type} {Cmd : Type → Type v} {OQ OA C A R : Type} {L : Type → Type}
    (rt : Routes S E Cmd OQ OA C A L) (observe : Response → R)
    (p : RouteM.Of S E Cmd C A L (RouteResult S E Cmd C A L)) :
    Program S E OQ OA R L :=
  rt.foldProgram (rt.finishResultProgram observe) p

def Routes.decideProgram {S : Type} [DbState S] {E : Type} {Cmd : Type → Type v}
    {OQ OA C A R : Type} {L : Type → Type} (rt : Routes S E Cmd OQ OA C A L) (router : Router S E Cmd C A L)
    (observe : Response → R) (request : Request) : Program S E OQ OA R L :=
  let baseReq : Request := { request with
    arrived_ms := if request.arrived_ms == 0 then rt.now_ms else request.arrived_ms }
  let request := Router.prepareRequest baseReq
  rt.program observe (router.decide request)

/-- Task identifier of `Service.ofApp`: an HTTP request, a worker round/attempt on
`writes.workers[i]`, or a prune pass on `writes.prunes[i]` at `cutoff_ms`. -/
inductive AppTask {S E : Type} [DbState S] {Cmd : Type → Type} (writes : App.Writes S E Cmd) where
  | request (req : Request)
  | worker (i : Fin writes.workers.length) (workerIdx : Nat) (start : Lease.Start writes.workers[i].W)
  | prune (i : Fin writes.prunes.length) (cutoff_ms : Int64)

instance {S E : Type} [DbState S] {Cmd : Type → Type} {writes : App.Writes S E Cmd} :
    DecidableEq (AppTask writes) := fun a b => by
  cases a <;> cases b
  · rename_i r₁ r₂
    exact if h : r₁ = r₂ then isTrue (h ▸ rfl) else isFalse fun heq => by injection heq with hr; exact h hr
  · exact isFalse nofun
  · exact isFalse nofun
  · exact isFalse nofun
  · rename_i i₁ w₁ s₁ i₂ w₂ s₂
    by_cases hi : i₁ = i₂
    · subst hi
      by_cases hw : w₁ = w₂
      · subst hw
        exact if hs : s₁ = s₂ then isTrue (hs ▸ rfl)
          else isFalse fun heq => by injection heq with _ _ hs'; exact hs hs'
      · exact isFalse fun heq => by injection heq with _ hw'; exact hw hw'
    · exact isFalse fun heq => by injection heq with hi'; exact hi hi'
  · exact isFalse nofun
  · exact isFalse nofun
  · exact isFalse nofun
  · rename_i i₁ c₁ i₂ c₂
    exact if h : i₁ = i₂ ∧ c₁ = c₂ then isTrue (by rw [h.1, h.2])
      else isFalse fun heq => by injection heq with hi hc; exact h ⟨hi, hc⟩

instance {S E : Type} [DbState S] {Cmd : Type → Type} {writes : App.Writes S E Cmd} :
    Hashable (AppTask writes) where
  hash
    | .request req => mixHash 1 (hash req)
    | .worker i wid start => mixHash 2 (mixHash (hash i.val) (mixHash (hash wid) (hash start)))
    | .prune i cutoff => mixHash 3 (mixHash (hash i.val) (hash cutoff))

/-- Terminal task result of `Service.ofApp`. -/
inductive AppResult {S E : Type} [DbState S] {Cmd : Type → Type} (writes : App.Writes S E Cmd) (R : Type) where
  | response (r : R)
  | worker (i : Fin writes.workers.length) (res : Lease.Result writes.workers[i].W)
  | pruned (deleted : Nat)

instance {S E : Type} [DbState S] {Cmd : Type → Type} {writes : App.Writes S E Cmd} {R : Type}
    [DecidableEq R] : DecidableEq (AppResult writes R) := fun a b => by
  cases a <;> cases b
  · rename_i r₁ r₂
    exact if h : r₁ = r₂ then isTrue (h ▸ rfl) else isFalse fun heq => by injection heq with hr; exact h hr
  · exact isFalse nofun
  · exact isFalse nofun
  · exact isFalse nofun
  · rename_i i₁ res₁ i₂ res₂
    by_cases hi : i₁ = i₂
    · subst hi
      exact if hr : res₁ = res₂ then isTrue (hr ▸ rfl)
        else isFalse fun heq => by injection heq with _ hr'; exact hr hr'
    · exact isFalse fun heq => by injection heq with hi'; exact hi hi'
  · exact isFalse nofun
  · exact isFalse nofun
  · exact isFalse nofun
  · rename_i n₁ n₂
    exact if h : n₁ = n₂ then isTrue (h ▸ rfl) else isFalse fun heq => by injection heq with hn; exact h hn

instance {S E : Type} [DbState S] {Cmd : Type → Type} {writes : App.Writes S E Cmd} {R : Type}
    [Hashable R] : Hashable (AppResult writes R) where
  hash
    | .response r => mixHash 1 (hash r)
    | .worker i res => mixHash 2 (mixHash (hash i.val) (hash res))
    | .pruned n => mixHash 3 (hash n)

/-- Outside call of `Service.ofApp`: either a route-level call `C` or an attempt call from
`writes.workers[i]`. -/
inductive AppCall {S E : Type} [DbState S] {Cmd : Type → Type} (writes : App.Writes S E Cmd) (C : Type) where
  | route (req : C)
  | worker (i : Fin writes.workers.length) (call : Lease.Call writes.workers[i].W)

instance {S E : Type} [DbState S] {Cmd : Type → Type} {writes : App.Writes S E Cmd} {C : Type}
    [DecidableEq C] : DecidableEq (AppCall writes C) := fun a b => by
  cases a <;> cases b
  · rename_i c₁ c₂
    exact if h : c₁ = c₂ then isTrue (h ▸ rfl) else isFalse fun heq => by injection heq with hc; exact h hc
  · exact isFalse nofun
  · exact isFalse nofun
  · rename_i i₁ c₁ i₂ c₂
    by_cases hi : i₁ = i₂
    · subst hi
      exact if hc : c₁ = c₂ then isTrue (hc ▸ rfl)
        else isFalse fun heq => by injection heq with _ hc'; exact hc hc'
    · exact isFalse fun heq => by injection heq with hi'; exact hi hi'

instance {S E : Type} [DbState S] {Cmd : Type → Type} {writes : App.Writes S E Cmd} {C : Type}
    [Hashable C] : Hashable (AppCall writes C) where
  hash
    | .route c => mixHash 1 (hash c)
    | .worker i c => mixHash 2 (mixHash (hash i.val) (hash c))

/-- Outside reply of `Service.ofApp`: either a route-level reply `A` or an attempt answer for
`writes.workers[i]`. -/
inductive AppReply {S E : Type} [DbState S] {Cmd : Type → Type} (writes : App.Writes S E Cmd) (A : Type) where
  | route (ans : A)
  | worker (i : Fin writes.workers.length) (ans : writes.workers[i].A)

instance {S E : Type} [DbState S] {Cmd : Type → Type} {writes : App.Writes S E Cmd} {A : Type}
    [DecidableEq A] : DecidableEq (AppReply writes A) := fun a b => by
  cases a <;> cases b
  · rename_i a₁ a₂
    exact if h : a₁ = a₂ then isTrue (h ▸ rfl) else isFalse fun heq => by injection heq with ha; exact h ha
  · exact isFalse nofun
  · exact isFalse nofun
  · rename_i i₁ a₁ i₂ a₂
    by_cases hi : i₁ = i₂
    · subst hi
      exact if ha : a₁ = a₂ then isTrue (ha ▸ rfl)
        else isFalse fun heq => by injection heq with _ ha'; exact ha ha'
    · exact isFalse fun heq => by injection heq with hi'; exact hi hi'

instance {S E : Type} [DbState S] {Cmd : Type → Type} {writes : App.Writes S E Cmd} {A : Type}
    [Hashable A] : Hashable (AppReply writes A) where
  hash
    | .route a => mixHash 1 (hash a)
    | .worker i a => mixHash 2 (mixHash (hash i.val) (hash a))

/-- An outside service and the answers explored for its pending calls. -/
structure OutsideCalls (D Q A OE : Type) where
  server : Model.Rpc.Server D Q A OE
  answers : D → Nat → List A

section RouteOnly
variable {S E : Type} [DbState S] {Cmd : Type → Type} {D C A OE : Type}
    (writes : App.Writes S E Cmd) (server : Model.Rpc.Server D C A OE)
    (answers : D → Nat → List A) (empty : writes.workers = [])

/-- A worker-free app can use the same server as Loopback. Keep every offered
answer, including unsolicited replies, and preserve external events. -/
def routeOnly (h : writes.workers = [] := by rfl) :
    OutsideCalls D (AppCall writes C) (AppReply writes A) OE where
  server := {
    init := server.init
    receive d call := match call.request with
      | .route q => server.receive d ⟨call.id, call.deadline_ms, q⟩
      | .worker i _ => False.elim (by have := i.isLt; simp [h] at this)
    answer d id
      | .route a => server.answer d id a
      | .worker i _ => False.elim (by have := i.isLt; simp [h] at this)
    event := server.event }
  answers d id := (answers d id).map .route

@[simp] theorem routeOnly_init :
    (routeOnly writes server answers empty).server.init = server.init := rfl

@[simp] theorem routeOnly_receive (d : D) (id deadline : Nat) (q : C) :
    (routeOnly writes server answers empty).server.receive d ⟨id, deadline, .route q⟩ =
      server.receive d ⟨id, deadline, q⟩ := rfl

@[simp] theorem routeOnly_answer (d : D) (id : Nat) (a : A) :
    (routeOnly writes server answers empty).server.answer d id (.route a) =
      server.answer d id a := rfl

@[simp] theorem routeOnly_event (d : D) (e : OE) :
    (routeOnly writes server answers empty).server.event d e = server.event d e := rfl

@[simp] theorem routeOnly_answers (d : D) (id : Nat) :
    (routeOnly writes server answers empty).answers d id = (answers d id).map .route := rfl

end RouteOnly

def workerDue {S : Type} [DbState S] {W : Type} (q : Jobs.Queue S W) (db : S) (now_ms : Nat) : Bool :=
  ((q.ref.getMap db).rows.filterMap q.decodeJobRow).any fun j =>
    j.status == .pending && j.due_ms.toInt ≤ now_ms

def workerWake {S : Type} [DbState S] {W : Type} (q : Jobs.Queue S W) (db : S) (now_ms : Nat) : List Nat :=
  let jobs := (q.ref.getMap db).rows.filterMap q.decodeJobRow
  ((((jobs.filter (·.status == .pending)).map (·.due_ms.toInt.toNat)).filter (now_ms < ·)).min?).toList

/-- Execution scenario parameters for `Service.ofApp` and `Service.ofApp_invariant`. -/
structure Scenario (S : Type) where
  random : RandomMode Request := .stream (fun _ => [])
  faults : Faults := {}
  clock : S → Nat → List Nat := fun _ _ => []
  now_ms : Nat := 0
  workersPerQueue : Nat := 1
  pruneCutoffs : List Int64 := []
  idleRounds : Bool := false
  /-- How many instances serve the requests, each with its own process memory. -/
  instances : Nat := 1

def ofAppProgramAt {S E : Type} [DbState S] {Cmd : Type → Type} {C A R : Type} {L : Type → Type}
    (writes : App.Writes S E Cmd) (router : Router S E Cmd C A L)
    (observe : Response → R) (now_ms : Nat) :
    AppTask writes → Program S E (AppCall writes C) (AppReply writes A) (AppResult writes R) L
  | .request req =>
    (({ cmd := fun c => writes.commands.run c
        liftCall := .route
        projectReply := fun
          | .answer (.route a) => .answer a
          | .answer (.worker ..) | .unknown => .unknown
        now_ms } :
      Routes S E Cmd (AppCall writes C) (AppReply writes A) C A L).decideProgram router observe req).map .response
  | .worker i _ start =>
    Program.ofWorkflow <|
      ((writes.workers[i].workflow start).mapCall (AppCall.worker i)
        (fun (r : Rpc.Reply (AppReply writes A)) =>
          match r with
          | .answer (.worker j ans) => if h : j = i then .answer (h ▸ ans) else .unknown
          | .answer (.route _) | .unknown => .unknown)).map (.worker i)
  | .prune i cutoff_ms =>
    .txn (writes.prunes[i].run cutoff_ms) fun
      | .ok n => .done (.pruned n)
      | .aborted _ | .failed _ | .unknown _ => .done (.pruned 0)

/-- Build a unified `Service.Setup` directly from pure `writes : App.Writes S E Cmd` and `router`:
runs HTTP `requests` through `router` against `writes.commands`, `scenario.workersPerQueue` lease
workers per entry in `writes.workers` (claiming due jobs, executing attempts against `outside`, and
recording verdicts with `onEnd`/`onAnswer`), and one-shot `writes.prunes` passes for
`scenario.pruneCutoffs`, defaulting `outside` to permissive `Model.Rpc.Server.any`, on
`scenario.instances` instances, each keeping its own copy of the application's `memory` (none by
default), as the server does. -/
def ofApp {S E : Type} [DbState S] {Cmd : Type → Type} {C A R : Type} {L : Type → Type} {M : Type}
    (writes : App.Writes S E Cmd) (router : Router S E Cmd C A L)
    (initDb : S) (requests : List Request) (observe : Response → R)
    (scenario : Scenario S := {})
    {D : Type} {OE : Type}
    (outside : Model.Rpc.Server D (AppCall writes C) (AppReply writes A) OE :=
      by exact Model.Rpc.Server.any _ _)
    (answers : D → Nat → List (AppReply writes A) := fun _ _ => [])
    (memory : Mem L M := by exact Mem.none) :
    Setup (AppTask writes) S E (AppCall writes C) (AppReply writes A) (AppResult writes R) D OE
      L M where
  task x := (ofAppProgramAt writes router observe scenario.now_ms x).alone memory memory.init
  taskAt := some (ofAppProgramAt writes router observe)
  mem := memory
  instances := scenario.instances
  random := match scenario.random with
    | .stream f => .stream fun | .request req => f req | .worker .. | .prune .. => []
    | .branch alphabet => .branch alphabet
  follow
    | .worker i wid _, .worker j res =>
      if h : j = i then (Lease.follow (h ▸ res)).map (.worker i wid) else []
    | _, _ => []
  keep
    | .request _ => true
    | .worker .. | .prune .. => false
  db := initDb
  todo :=
    requests.map .request ++
      (List.finRange writes.prunes.length).flatMap fun i => scenario.pruneCutoffs.map (.prune i)
  recur db t inFlight :=
    (List.finRange writes.workers.length).flatMap fun i =>
      let w := writes.workers[i]
      if scenario.idleRounds || workerDue w.queue db t then
        (List.range scenario.workersPerQueue).flatMap fun wid =>
          let mine := inFlight.filterMap fun
            | .worker j wid' st =>
              if h : j = i then if wid' = wid then some (h ▸ st) else none else none
            | .request _ | .prune .. => none
          ((Lease.next w.lease.jobs mine).map (.worker i wid)).toList
      else []
  tasks_max :=
    let workerCap := (List.finRange writes.workers.length).foldl
      (fun acc i => acc + scenario.workersPerQueue * (writes.workers[i].lease.jobs.batch_max + 1)) 0
    max 8 (requests.length + writes.prunes.length * scenario.pruneCutoffs.length + workerCap)
  outside := outside
  answers := answers
  clock db t :=
    scenario.clock db t ++
      (List.finRange writes.workers.length).flatMap fun i => workerWake writes.workers[i].queue db t
  now_ms := scenario.now_ms
  faults := scenario.faults

end Routes

end Lanes.Check.Service
