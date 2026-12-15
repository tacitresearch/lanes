/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Std.Async
public import Lanes.Runtime.LoopPlace
public import Lanes.Runtime.IO.Runner
public import Lanes.Data.Moment
public import Lanes.Db.DbMCore
public import Lanes.Db.Store
public import Lanes.Db.Version

/-! Per-core store backend interface (`Driver`, `Backend`, `Offloaded.classify`) and
the database store handle (`Db.Store`). -/

@[expose] public section

namespace Lanes.Db

open Lanes.Db.Sql

open Std.Async Lanes.Runtime

/-- Per-core non-blocking store driver over tables `S`, abort error `E`, and commands `Cmd`.
Made on the core's thread and used by no other. DB `.query`, `.watch`, and `.txn` steps run
directly on the core's event loop with zero blocking offload hop; `cancel` aborts queued or
in-flight calls (firing PostgreSQL `CancelRequest` on Gate `504`). -/
structure Driver (S E : Type) [DbState S] (Cmd : Type → Type v) :
    Type (max 1 v) where
  query : {β : Type} → ReqId → String → Moment → QueryM S E β → (Outcome E β → BaseIO Unit) → BaseIO Unit
  watchQuery : Option ({β : Type} → ReqId → String → Moment → QueryM S E β →
    (Outcome E (β × Version × List Span) → BaseIO Unit) → BaseIO Unit) := none
  txn : {R : Type} → ReqId → Moment → Cmd R → (Outcome E R → BaseIO Unit) → BaseIO Unit
  cancel : ReqId → BaseIO Unit := fun _ => pure ()
  ready : UInt32 → UInt64 → BaseIO Unit := fun _ _ => pure ()
  tick : BaseIO Unit := pure ()
  wakeAt : BaseIO (Option Nat) := pure none
  stop : BaseIO Unit := pure ()

/-- The driver whose commands are `Cmd'`, each run as the command `f` gives. -/
def Driver.mapCmd {S E : Type} [DbState S] {Cmd : Type → Type v} {Cmd' : Type → Type w}
    (d : Driver S E Cmd) (f : {R : Type} → Cmd' R → Cmd R) : Driver S E Cmd' where
  query := d.query
  watchQuery := d.watchQuery
  txn := fun id moment c onDone => d.txn id moment (f c) onDone
  cancel := d.cancel
  ready := d.ready
  tick := d.tick
  wakeAt := d.wakeAt
  stop := d.stop

/-- Per-core factory attaching a `Driver` directly to a core's `LoopPlace`.
`State` lives in `Type 0` so `openCore` runs in `IO` even when `Cmd` lives in `Type 1`
(such as `Db.TxnM`). -/
structure Backend (S E : Type) [DbState S] (Cmd : Type → Type v) :
    Type (max 1 v) where
  State : Type
  openCore : LoopPlace → IO State
  driver : State → Driver S E Cmd

/-- The backend whose commands are `Cmd'`, each run as the command `f` gives. -/
def Backend.mapCmd {S E : Type} [DbState S] {Cmd : Type → Type v} {Cmd' : Type → Type w}
    (b : Backend S E Cmd) (f : {R : Type} → Cmd' R → Cmd R) : Backend S E Cmd' where
  State := b.State
  openCore := b.openCore
  driver := fun state => (b.driver state).mapCmd f

/-- Classify the result of a store call run off a core's thread (`Runtime.Offload`).
Answered committed only when it ran to its end and committed, and answered failed (did not take
effect) only when it was refused a thread, threw, or ran to its end failed — never while it may
still run (`expired` / `stopped` → `unknown`). -/
def Offloaded.classify {E A : Type} (ran : Option (Outcome E A)) :
    Runtime.Offload.Outcome Unit → Outcome E A
  | .done () =>
    match ran with
    | some out => out
    | none => .unknown "offloaded call ended without an outcome"
  | .failed => .failed .unavailable
  | .refused => .failed .unavailable
  | .expired => .unknown "offloaded call passed its deadline"
  | .stopped => .unknown "offloaded call interrupted by server stop"

theorem Offloaded.classify_committed {E A : Type} {ran : Option (Outcome E A)}
    {told : Runtime.Offload.Outcome Unit} {a : A} (h : Offloaded.classify ran told = .ok a) :
    told = .done () ∧ ran = some (.ok a) := by
  cases told <;> cases ran <;> simp_all [Offloaded.classify]

theorem Offloaded.classify_failed {E A : Type} {ran : Option (Outcome E A)}
    {told : Runtime.Offload.Outcome Unit} {why : Failure} (h : Offloaded.classify ran told = .failed why) :
    told = .refused ∨ told = .failed ∨ (told = .done () ∧ ran = some (.failed why)) := by
  cases told <;> cases ran <;> simp_all [Offloaded.classify]

/-- A store of the tables `S` whose transactions abort with an `E`: what the memory, PostgreSQL
and SQLite databases each make (`Database.store`), and what a server and a worker run on. Each
call runs at the moment its caller gives and is counted under the kind it is given. -/
structure Store (S E : Type) [DbState S] where
  /-- What each core's loop runs the store's calls on. -/
  backend : Backend S E (fun R => String × TxnM S E R)
  /-- The database's thread, for every caller off the cores (`Store.txn`). -/
  runner : Runtime.Runner
  /-- The store's driver on `runner`'s thread, used by no other. -/
  onRunner : Driver S E (fun R => String × TxnM S E R)
  /-- Optional PostgreSQL `FOR UPDATE SKIP LOCKED` hot-path claimer: atomically locks and leases
  up to `limit` unspent pending due rows in `READ COMMITTED`, returning `(leasedRows, spentIds)`.
  Returns `none` on stores without `SKIP LOCKED` (Memory, SQLite, empty) or when the jobs table is
  in `liveTables`. -/
  claimSkipLocked : String → Moment → Sql.Table → Int64 → Int64 → Nat →
    Option (Async (Outcome E (List Sql.Row × List Int64))) := fun _ _ _ _ _ _ => none

namespace Store

variable {S E : Type} [DbState S]

def query {β : Type} (store : Store S E) (kind : String) (moment : Moment) (q : QueryM S E β) :
    Async (Outcome E β) :=
  store.runner.submit (.failed .unavailable) fun id => store.onRunner.query id kind moment q

def txn {β : Type} (store : Store S E) (kind : String) (moment : Moment) (t : TxnM S E β) :
    Async (Outcome E β) :=
  store.runner.submit (.failed .unavailable) fun id => store.onRunner.txn id moment (kind, t)

/-- The answer, the version it was read at, and what it read. -/
def watch {β : Type} (store : Store S E) (kind : String) (moment : Moment) (q : QueryM S E β) :
    Async (Outcome E (β × Version × List Span)) :=
  match store.onRunner.watchQuery with
  | some w => store.runner.submit (.failed .unavailable) fun id => w id kind moment q
  | none => pure (.failed (.refused "this store watches no query"))

/-- Pure zero-table driver over `[DbState S]` (`Db.Choice.none`), evaluating pure queries against an
empty `Sql.State` and refusing writes. -/
def emptyDriver (S E : Type) [DbState S] : Driver S E (fun R => String × TxnM S E R) where
  query := fun _ _ moment q onDone =>
    let out : Outcome E _ := match q.runViaSql moment (fun n => Int64.ofNat (n + 1)) 0 {} with
      | .ok (a, _, _) => .ok a
      | .error (.aborted e) => .aborted e
      | .error (.sql msg) => .failed (.refused msg)
    onDone out
  txn := fun _ _ _ onDone =>
    onDone (.failed (.refused "store-less application (Choice.none) has no database"))

/-- Pure zero-table per-core backend over `[DbState S]`. -/
def emptyBackend (S E : Type) [DbState S] : Backend S E (fun R => String × TxnM S E R) where
  State := Unit
  openCore := fun _ => pure ()
  driver := fun () => emptyDriver S E

/-- Run `body` with a store-less `Store S E` (`Db.Choice.none`), always stopping its runner on exit. -/
def withEmpty {S E α : Type} [DbState S] (body : Store S E → IO α) : IO α := do
  let (runner, ()) ← Runtime.Runner.start {} (fun _ => pure ()) (fun _ => {})
  let store : Store S E := {
    backend := emptyBackend S E
    runner
    onRunner := emptyDriver S E }
  try
    body store
  finally
    runner.stop

/-- Run `body` with a zero-table `Store Unit E` (`Db.Choice.none`), always stopping its runner on
exit. -/
def withUnit {E α : Type} (body : Store Unit E → IO α) : IO α :=
  withEmpty body

end Store

end Lanes.Db
