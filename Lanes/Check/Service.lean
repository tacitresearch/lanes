/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Check.Dst
public import Lanes.Check.Lasso
public import Lanes.Db.AppSpec
public import Lanes.Db.Memory
public import Lanes.Db.Program
public import Lanes.Model.Rpc
public import Lanes.Web.LiveState
public import Lanes.Web.Http.Router

/-! A service as a transition system: tasks of transactions and outside calls take their steps in any order, crash, and meet a store that fails (`Check.Service.ofApp`). -/

@[expose] public section

namespace Lanes.Check.Service

open Lanes.Db

/-- What a task saw at one step: with its start, all of its memory. A query or transaction that
ran is kept as the database it ran on, and its answer computed again from there. -/
inductive Seen (S A : Type) where
  | ran (db : S) (moment : Moment) (firstId : Int64)
  /-- A live query that ran at `version`; `spans` is none when the raw tables did not answer it. -/
  | watched (db : S) (moment : Moment) (version : Version) (spans : Option (List Span))
  | failed
  | unknown
  | replied (reply : Model.Rpc.Reply A)
  deriving DecidableEq, Hashable

def ids (firstId : Int64) (n : Nat) : Int64 := firstId + Int64.ofNat n

def said {eff : Effect} {S E β : Type} [Tables S] (t : DbM eff S E β) (db : S) (moment : Moment)
    (firstId : Int64) : Outcome E β :=
  match t.run moment (ids firstId) 0 db with
  | .ok (a, _, _) => .ok a
  | .error e => .aborted e

/-- A live query's answer: the query's own, with the version and the spans the store read. -/
def watchSaid {S E β : Type} [Tables S] (q : QueryM S E β) (db : S) (moment : Moment)
    (version : Version) (spans : Option (List Span)) : Outcome E (β × Version × List Span) :=
  match said q db moment 0, spans with
  | .ok a, some spans => .ok (a, version, spans)
  | .ok _, none => .failed (.refused "the store's tables did not answer the live query")
  | .aborted e, _ => .aborted e
  | .failed why, _ => .failed why
  | .unknown why, _ => .unknown why

def rest {S E Q A R : Type} [Tables S] : List (Seen S A) → Program S E Q A R → Program S E Q A R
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
    | .query q k, .replied _ | .query q k, .watched .. => .query q k
    | .txn c k, .replied _ | .txn c k, .watched .. => .txn c k
    | .watch q k, .replied _ | .watch q k, .ran .. => .watch q k
    | .call request deadline_ms k, .ran .. | .call request deadline_ms k, .failed
    | .call request deadline_ms k, .unknown | .call request deadline_ms k, .watched .. =>
      .call request deadline_ms k

structure Running (X S A : Type) where
  start : X
  seen : List (Seen S A) := []
  /-- The outside call it waits on. -/
  call : Option Nat := none
  deriving DecidableEq, Hashable

/-- The faults still to come: a run has finitely many. -/
structure Faults where
  crashes : Nat := 0
  storeFails : Nat := 0
  storeUnknowns : Nat := 0
  callUnknowns : Nat := 0
  deriving DecidableEq, Hashable, Repr

def silent (Q A : Type) : Model.Rpc.Server Unit Q A Empty where
  init := ()
  receive _ _ := ()
  answer _ _ _ := none

/-- An application as the model runs it: the program of each start `X`, its database, and the
outside it calls: with none named, an outside that answers nothing (`Closed`). -/
structure Setup (X S : Type) [Tables S] (E Q A R D OE : Type) where
  task : X → Program S E Q A R
  /-- The tasks a finished task starts. -/
  follow : X → R → List X := fun _ _ => []
  /-- Whether properties may read the result of a task. -/
  keep : X → Bool := fun _ => true
  db : S
  /-- The tables that store a database, which a live query's spans are read from; with none, a
  live query is answered with no spans. -/
  raw : Option (S → Lanes.Db.Db) := none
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
  now_ms : Nat := 0
  firstId : Int64 := 1
  seed : UInt64 := 0
  faults : Faults := {}

/-- An application that calls nothing outside: its `outside` may be left out. -/
abbrev Closed (X S : Type) [Tables S] (E R : Type) := Setup X S E Unit Unit R Unit Empty

/-- Each start a task of one transaction whose outcome is its result: a handler under the
store's faults alone. -/
def transactions {S E Q A : Type} [Tables S] (exec : Q → TxnM S E A) (db : S) (todo : List Q)
    (faults : Faults := {}) : Closed Q S E (Outcome E A) where
  task q := .txn (exec q) .done
  db
  todo
  faults

structure State (X S A R D : Type) where
  db : S
  outside : D
  now_ms : Nat
  nextId : Int64
  nextCall : Nat := 0
  /-- The commits that changed the database or announced a change: a live query's version is
  their count. -/
  commits : Nat := 0
  todo : List X
  tasks : List (Running X S A) := []
  /-- Tasks as they were when a transaction of theirs was answered `unknown`: it may commit yet. -/
  lost : List (Running X S A) := []
  results : List (X × R) := []
  faults : Faults
  deriving DecidableEq, Hashable

inductive How (A : Type) where
  | ran
  | failed
  | unknown
  | sent
  | replied (reply : Model.Rpc.Reply A)
  deriving DecidableEq, Hashable, Repr

inductive Label (X A OE : Type) where
  | start (x : X)
  | step (i : Nat) (x : X) (how : How A)
  | crash (i : Nat) (x : X)
  | late (i : Nat) (x : X)
  | event (e : OE)
  | tick (now_ms : Nat)
  deriving DecidableEq, Hashable, Repr

def Label.role {X A OE : Type} : Label X A OE → Dst.Role
  | .start _ | .event _ => .input
  | .step _ _ .ran | .step _ _ .sent | .step _ _ (.replied (.answer _)) => .progress
  | .step _ _ .failed | .step _ _ .unknown | .step _ _ (.replied .unknown) => .fault
  | .crash .. | .late .. => .fault
  | .tick _ => .clock

def Label.kind {X A OE : Type} : Label X A OE → String
  | .start _ => "start"
  | .step _ _ .ran => "ran"
  | .step _ _ .failed => "failed"
  | .step _ _ .unknown => "unknown"
  | .step _ _ .sent => "sent"
  | .step _ _ (.replied (.answer _)) => "answered"
  | .step _ _ (.replied .unknown) => "unanswered"
  | .crash .. => "crash"
  | .late .. => "late"
  | .event _ => "event"
  | .tick _ => "tick"

section Model

/-- Whether the run of `t` reaches a write: one that does not leaves the database as it was
(`run_of_not_wrote`). -/
def wrote {eff : Effect} {S E α : Type} [Tables S] :
    DbM eff S E α → Moment → (Nat → Int64) → Nat → S → Bool
  | .pure _, _, _, _, _ | .abort _, _, _, _, _ | .bothK .., _, _, _, _ => false
  | .moment k, m, ids, i, db => wrote (k m) m ids i db
  | .freshIdK _ k, m, ids, i, db => wrote (k (ids i)) m ids (i + 1) db
  | .read op k, m, ids, i, db => wrote (k (op.eval db)) m ids i db
  | .write .., _, _, _, _ => true

variable {X S E Q A R D OE : Type} [Tables S] [BEq X]

namespace Setup

variable (app : Setup X S E Q A R D OE)

def init : State X S A R D where
  db := app.db
  outside := app.outside.init
  now_ms := app.now_ms
  nextId := app.firstId
  todo := app.todo
  faults := app.faults

def moment (s : State X S A R D) : Moment := { now_ms := s.now_ms, seed := app.seed }

/-- What a commit of `c` on `s` announces: the changes the store's tracked run gives of the raw
tables, or every live table when they do not answer it. -/
def changes {β : Type} (c : TxnM S E β) (s : State X S A R D) : List Change :=
  match app.raw with
  | none => []
  | some raw =>
    match Memory.runDbMTracked true (app.moment s) (ids s.nextId) c 0 (raw s.db) with
    | .ok (_, _, _, cs, _) => Memory.announced app.liveTables cs
    | .error _ => app.liveTables.map fun table => { table, cells := [] }

/-- The count after a commit of `c` on `s`: one more, unless its run wrote nothing and it
announces nothing. Such a commit is none to a live query, and the stores count only the commits
they announce (`Lanes/Db/IO/Memory.lean`, `runTxn`). -/
def counted {β : Type} (c : TxnM S E β) (s : State X S A R D) : Nat :=
  if wrote c (app.moment s) (ids s.nextId) 0 s.db || !(app.changes c s).isEmpty then s.commits + 1
  else s.commits

def commit {β : Type} (c : TxnM S E β) (s : State X S A R D) : State X S A R D :=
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

def watched {β : Type} (q : QueryM S E β) (s : State X S A R D) : Seen S A :=
  .watched s.db (app.moment s) (Version.ofCount s.commits) (app.reads q (app.moment s) s.db s.commits)

def left (r : Running X S A) : Program S E Q A R := rest r.seen (app.task r.start)

def finish (s : State X S A R D) (i : Nat) (x : X) (result : R) : State X S A R D :=
  { s with
    tasks := s.tasks.eraseIdx i ++ (app.follow x result).map ({ start := · })
    results := if app.keep x then s.results ++ [(x, result)] else s.results }

def put (s : State X S A R D) (i : Nat) (r : Running X S A) : State X S A R D :=
  { s with tasks := s.tasks.set i r }

def startable (s : State X S A R D) : List X :=
  s.todo.eraseDups ++
    (if s.tasks.length < app.tasks_max then app.recur s.db s.now_ms (s.tasks.map (·.start)) else [])

def startSteps (s : State X S A R D) : List (Label X A OE × State X S A R D) :=
  (s.todo.eraseDups.map fun x =>
      (.start x, { s with todo := s.todo.erase x, tasks := s.tasks ++ [{ start := x }] }))
    ++ (if s.tasks.length < app.tasks_max then
      (app.recur s.db s.now_ms (s.tasks.map (·.start))).map fun x =>
        (.start x, { s with tasks := s.tasks ++ [{ start := x }] })
    else [])

def storeFaults (s : State X S A R D) (i : Nat) (r : Running X S A)
    (lose : State X S A R D → State X S A R D) : List (Label X A OE × State X S A R D) :=
  (if 0 < s.faults.storeFails then
      [(.step i r.start .failed,
        put { s with faults := { s.faults with storeFails := s.faults.storeFails - 1 } } i
          { r with seen := r.seen ++ [.failed] })]
    else [])
    ++ (if 0 < s.faults.storeUnknowns then
      [(.step i r.start .unknown,
        put
          (lose { s with faults := { s.faults with storeUnknowns := s.faults.storeUnknowns - 1 } }) i
          { r with seen := r.seen ++ [.unknown] })]
    else [])

def stepTask (s : State X S A R D) (i : Nat) (r : Running X S A) :
    List (Label X A OE × State X S A R D) :=
  let ran : Seen S A := .ran s.db (app.moment s) s.nextId
  match app.left r with
  | .done result => [(.step i r.start .ran, app.finish s i r.start result)]
  | .query _ _ =>
    (.step i r.start .ran, put s i { r with seen := r.seen ++ [ran] })
      :: storeFaults s i r id
  | .txn c _ =>
    (.step i r.start .ran, put (app.commit c s) i { r with seen := r.seen ++ [ran] })
      :: storeFaults s i r fun s => { s with lost := s.lost ++ [r] }
  | .watch q _ =>
    (.step i r.start .ran, put s i { r with seen := r.seen ++ [app.watched q s] })
      :: storeFaults s i r id
  | .call request deadline_ms _ =>
    match r.call with
    | none =>
      [(.step i r.start .sent,
        { s with
          outside := app.outside.receive s.outside ⟨s.nextCall, deadline_ms, request⟩
          nextCall := s.nextCall + 1
          tasks := s.tasks.set i { r with call := some s.nextCall } })]
    | some id =>
      ((app.answers s.outside id).filterMap fun a =>
        (app.outside.answer s.outside id a).map fun d =>
          (.step i r.start (.replied (.answer a)),
            put { s with outside := d } i
              { r with seen := r.seen ++ [.replied (.answer a)], call := none }))
      ++ (if 0 < s.faults.callUnknowns then
        [(.step i r.start (.replied .unknown),
          put { s with faults := { s.faults with callUnknowns := s.faults.callUnknowns - 1 } } i
            { r with seen := r.seen ++ [.replied .unknown], call := none })]
      else [])

def taskSteps (s : State X S A R D) : List (Label X A OE × State X S A R D) :=
  s.tasks.zipIdx.flatMap fun (r, i) => app.stepTask s i r

def crashSteps (s : State X S A R D) : List (Label X A OE × State X S A R D) :=
  if 0 < s.faults.crashes then
    s.tasks.zipIdx.map fun (r, i) =>
      (.crash i r.start,
        { s with tasks := s.tasks.eraseIdx i
                 faults := { s.faults with crashes := s.faults.crashes - 1 } })
  else []

def lateSteps (s : State X S A R D) : List (Label X A OE × State X S A R D) :=
  s.lost.zipIdx.map fun (r, i) =>
    let s' := { s with lost := s.lost.eraseIdx i }
    match app.left r with
    | .txn c _ => (.late i r.start, app.commit c s')
    | .done _ | .query .. | .watch .. | .call .. => (.late i r.start, s')

def eventSteps (s : State X S A R D) : List (Label X A OE × State X S A R D) :=
  (app.events s.outside).filterMap fun (e, xs) =>
    if s.tasks.length + xs.length ≤ app.tasks_max then
      (app.outside.event s.outside e).map fun d =>
        (.event e, { s with outside := d, tasks := s.tasks ++ xs.map ({ start := · }) })
    else none

def tickSteps (s : State X S A R D) : List (Label X A OE × State X S A R D) :=
  ((app.clock s.db s.now_ms).filter (s.now_ms < ·)).map fun t => (.tick t, { s with now_ms := t })

def next (s : State X S A R D) : List (Label X A OE × State X S A R D) :=
  app.startSteps s ++ app.taskSteps s ++ crashSteps s ++ app.lateSteps s ++ app.eventSteps s
    ++ app.tickSteps s

end Setup

/-- The service as the checkers take it (`Check.search`, `Check.live`, `Check.dstWithRole` with
`Label.role`). -/
def model (app : Setup X S E Q A R D OE) : Model (State X S A R D) (Label X A OE) where
  init := [app.init]
  next := app.next

/-- What a fair run owes: a task that may start does, a task that can step does, and the clock
moves when it may. -/
inductive Due (X : Type) where
  | start (x : X)
  | run (x : X)
  | tick
  deriving DecidableEq, Hashable, Repr

/-- Weak fairness of starts, of each task's steps and of the clock. The faults are not owed, and
are finitely many (`Faults`). -/
def fairness (app : Setup X S E Q A R D OE) : Fairness (State X S A R D) (Label X A OE) (Due X) where
  due s :=
    (app.startable s).map .start
      ++ (s.tasks.zipIdx.filter fun (r, i) => !(app.stepTask s i r).isEmpty).map (.run ·.1.start)
      ++ (if (app.tickSteps s).isEmpty then [] else [.tick])
  takes
    | .start x, .start y | .step _ x _, .run y => x == y
    | .tick _, .tick => true
    | .start _, .run _ | .start _, .tick | .step .., .start _ | .step .., .tick
    | .tick _, .start _ | .tick _, .run _ | .crash .., _ | .late .., _ | .event _, _ => false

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

/-- How `Service.model` interprets a route program into a `Program S E OQ OA R`: maps commands `Cmd`
to `TxnM S E`, lifts modelled route calls `(C, A)` into the service's outside `(OQ, OA)`, evaluates
`compute` purely, mints live tokens, and draws `randomBytes` from `draws`. -/
structure Routes (Cmd : Type → Type v) (S : Type) [Tables S]
    (E OQ OA : Type) (C : Type := Empty) (A : Type := Empty) where
  cmd : ∀ {β : Type}, Cmd β → TxnM S E β
  liftCall : C → OQ := by intro c; exact Empty.elim c
  projectReply : Model.Rpc.Reply OA → Model.Rpc.Reply A := fun _ => .unknown
  /-- Byte arrays consumed in order by `OffloadOp.randomBytes n` steps (zero-filled once empty). -/
  draws : List ByteArray := []
  streamMaxChunks : Nat := 100000
  /-- The token a live query's route is given, as the server gives one with no live keys. -/
  mint : String → Version → List Span → LiveToken := RouteProgram.defaultMint

/-- The routes as a server with live keys serves `request` at `now_s`: a live query's token is
the one the server mints (`Live.Shell.mint`). -/
def Routes.serving {Cmd : Type → Type v} {S E OQ OA C A : Type}
    [Tables S] (rt : Routes Cmd S E OQ OA C A) (opts : Live.Options) (keys : Auth.Keys)
    (now_s : Nat) (request : Request) : Routes Cmd S E OQ OA C A :=
  { rt with mint := Live.Shell.mint opts keys now_s request }

/-- Override the random-byte draws consumed by `Routes.task` / `Routes.decide` for a request. -/
def Routes.withDraws {Cmd : Type → Type v} {S E OQ OA C A : Type}
    [Tables S] (rt : Routes Cmd S E OQ OA C A) (draws : List ByteArray) :
    Routes Cmd S E OQ OA C A :=
  { rt with draws }

/-- Fold a `RouteProgram` into a `Program S E OQ OA R`, threading remaining random `draws`. -/
def Routes.foldGo {Cmd : Type → Type v} {S E OQ OA C A R : Type} {α : Type w}
    [Tables S] (rt : Routes Cmd S E OQ OA C A)
    (finish : α → List ByteArray → Program S E OQ OA R) :
    RouteProgram.Of S Cmd E C A α → List ByteArray → Program S E OQ OA R
  | .done a, ds => finish a ds
  | .query q k, ds => .query q fun o => rt.foldGo finish (k o) ds
  | .txn c k, ds => .txn (rt.cmd c) fun o => rt.foldGo finish (k o) ds
  | .watch q k, ds => .watch q fun o => rt.foldGo finish (k o) ds
  | .call req deadline_ms k, ds =>
    .call (rt.liftCall req) deadline_ms fun reply => rt.foldGo finish (k (rt.projectReply reply)) ds
  | .offload (.liveToken topic v spans) k, ds => rt.foldGo finish (k (rt.mint topic v spans)) ds
  | .offload (.randomBytes n) k, ds =>
    let (b, ds') := Routes.drawNext n ds
    rt.foldGo finish (k b) ds'
  | .offload (.compute f) k, ds => rt.foldGo finish (k (f ())) ds

/-- Interpret one `PullStep` inside `Program S E OQ OA ByteArray`. -/
def Routes.evalPull {Cmd : Type → Type v} {S E OQ OA C A St : Type}
    [Tables S] (rt : Routes Cmd S E OQ OA C A)
    (onYield : ByteArray → St → Program S E OQ OA ByteArray) (acc : ByteArray) :
    PullStep C A St → Program S E OQ OA ByteArray
  | .done => .done acc
  | .yield chunk next => onYield chunk next
  | .call req deadline_ms k =>
    .call (rt.liftCall req) deadline_ms fun reply => rt.evalPull onYield acc (k (rt.projectReply reply))
  | .compute f k => rt.evalPull onYield acc (k (f ()))

/-- Drain a `StreamSource C A` inside `Program S E OQ OA R` up to `fuel` chunks so outside `.call`s
inside streams are also executed against the service model. -/
def Routes.drainStream {Cmd : Type → Type v} {S E OQ OA C A : Type}
    [Tables S] (rt : Routes Cmd S E OQ OA C A) {St : Type}
    (step : St → PullStep C A St) : Nat → St → ByteArray → Program S E OQ OA ByteArray
  | 0, _, acc => .done acc
  | fuel + 1, st, acc =>
    rt.evalPull (fun chunk next => rt.drainStream step fuel next (acc ++ chunk)) acc (step st)

/-- Finish a terminal `RouteResult C A` inside `Program S E OQ OA R`. -/
def Routes.finishResult {Cmd : Type → Type v} {S E OQ OA C A R : Type}
    [Tables S] (rt : Routes Cmd S E OQ OA C A) (observe : Response → R) :
    RouteResult C A → Program S E OQ OA R
  | .response resp => .done (observe resp)
  | .stream status headers chunks =>
    .done (observe { status, headers, body := chunks.foldl (· ++ ·) .empty })
  | .streamPull status headers src =>
    (rt.drainStream src.step rt.streamMaxChunks src.init .empty).map fun body =>
      observe { status, headers, body }

/-- A route's program as a task of `Service.model`. -/
def Routes.task {Cmd : Type → Type v} {S E OQ OA C A R : Type}
    [Tables S] (rt : Routes Cmd S E OQ OA C A) (observe : Response → R)
    (p : RouteProgram.Of S Cmd E C A (RouteResult C A)) :
    Program S E OQ OA R :=
  rt.foldGo (fun res _ => rt.finishResult observe res) p rt.draws

def Routes.decide {Cmd : Type → Type v} {S E OQ OA C A R : Type}
    [Tables S] (rt : Routes Cmd S E OQ OA C A) (router : Router S Cmd E C A) (observe : Response → R)
    (request : Request) : Program S E OQ OA R :=
  let request := Router.prepareRequest request
  rt.task observe (router.decide request)

/-- Build a `Service.Setup` for HTTP requests through `router` against `spec.handler`, defaulting
`outside` to permissive `Model.Rpc.Server.any` so route-level `.call`s model-check and verify via
`Service.ofApp_invariant` with zero boilerplate. (`App.Worker.call` is an `Async` IO closure, so
multi-worker checks compose `Worker.program` with a vendor `Rpc.Server`, while `App.Spec.invariant_sql`
covers routes, workers, and prunes together.) -/
def ofApp {S E : Type} [Tables S] {Cmd : Type → Type} {C A R : Type}
    (spec : App.Spec S E Cmd) (router : Router S Cmd E C A)
    (initDb : S) (requests : List Request)
    (observe : Response → R)
    (draws : Request → List ByteArray := fun _ => [])
    (faults : Faults := {})
    {D : Type} {OE : Type}
    (outside : Model.Rpc.Server D C A OE := by exact Model.Rpc.Server.any _ _)
    (answers : D → Nat → List A := fun _ _ => [])
    (clock : S → Nat → List Nat := fun _ _ => [])
    (now_ms : Nat := 0) :
    Setup Request S E C A R D OE where
  task req :=
    ({ cmd := fun c => spec.handler.run c
       liftCall := id
       projectReply := id
       draws := draws req } : Routes Cmd S E C A C A).decide router observe req
  db := initDb
  todo := requests
  outside := outside
  answers := answers
  clock := clock
  now_ms := now_ms
  faults := faults

end Routes

end Lanes.Check.Service
