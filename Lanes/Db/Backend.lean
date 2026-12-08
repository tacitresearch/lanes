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

/-! Per-core store backend interface (`EffectDriver`, `EffectBackend`, `Offloaded.classify`) and
the database store handle (`Db.Store`). -/

@[expose] public section

namespace Lanes.Db

open Std.Async Lanes.Runtime

/-- Per-core non-blocking store driver for `Effect.Router Q Cmd Ext E`.
Made on the core's thread and used by no other. DB `.query`, `.watch`, and `.txn` steps run
directly on the core's event loop with zero blocking offload hop; `cancel` aborts queued or
in-flight calls (firing PostgreSQL `CancelRequest` on Gate `504`). -/
structure EffectDriver (Q : Type → Type u) (Cmd : Type → Type v) (E : Type := String) :
    Type (max 1 u v) where
  query : {β : Type} → ReqId → Moment → Q β → (Outcome E β → BaseIO Unit) → BaseIO Unit
  watchQuery : Option ({β : Type} → ReqId → Moment → Q β →
    (Outcome E (β × Version × List Span) → BaseIO Unit) → BaseIO Unit) := none
  txn : {R : Type} → ReqId → Moment → Cmd R → (Outcome E R → BaseIO Unit) → BaseIO Unit
  cancel : ReqId → BaseIO Unit := fun _ => pure ()
  ready : UInt32 → UInt64 → BaseIO Unit := fun _ _ => pure ()
  tick : BaseIO Unit := pure ()
  wakeAt : BaseIO (Option Nat) := pure none
  stop : BaseIO Unit := pure ()

/-- Per-core factory attaching an `EffectDriver` directly to a core's `LoopPlace`.
`State` lives in `Type 0` so `openCore` runs in `IO` even when `Q` or `Cmd` lives in `Type 1`
(such as `Db.QueryM` and `Db.TxnM`). -/
structure EffectBackend (Q : Type → Type u) (Cmd : Type → Type v) (E : Type := String) :
    Type (max 1 u v) where
  State : Type
  openCore : LoopPlace → IO State
  driver : State → EffectDriver Q Cmd E

/-- The driver whose queries are `Q'` and commands `Cmd'`, each run as `fq` and `fc` give. -/
def EffectDriver.map {Q : Type → Type u} {Cmd : Type → Type v} {Q' : Type → Type w}
    {Cmd' : Type → Type x} {E : Type} (d : EffectDriver Q Cmd E) (fq : {β : Type} → Q' β → Q β)
    (fc : {R : Type} → Cmd' R → Cmd R) : EffectDriver Q' Cmd' E where
  query := fun id moment q onDone => d.query id moment (fq q) onDone
  watchQuery := d.watchQuery.map fun w {_} id moment q onDone => w id moment (fq q) onDone
  txn := fun id moment c onDone => d.txn id moment (fc c) onDone
  cancel := d.cancel
  ready := d.ready
  tick := d.tick
  wakeAt := d.wakeAt
  stop := d.stop

/-- The backend whose commands are `Cmd'`, each run as the command `f` gives. -/
def EffectBackend.mapCmd {Q : Type → Type u} {Cmd : Type → Type v} {Cmd' : Type → Type w} {E : Type}
    (b : EffectBackend Q Cmd E) (f : {R : Type} → Cmd' R → Cmd R) : EffectBackend Q Cmd' E where
  State := b.State
  openCore := b.openCore
  driver := fun state =>
    let d := b.driver state
    { query := d.query, watchQuery := d.watchQuery
      txn := fun id moment c onDone => d.txn id moment (f c) onDone
      cancel := d.cancel, ready := d.ready, tick := d.tick, wakeAt := d.wakeAt, stop := d.stop }

/-- Classify the result of a store call run off a core's thread (`Runtime.Offload`).
Answered committed only when it ran to its end and committed, and answered failed (did not take
effect) only when it was refused a thread, threw, or ran to its end failed — never while it may
still run (`expired` / `stopped` → `unknown`). -/
def Offloaded.classify {E A : Type} (ran : Option (Outcome E A)) :
    Runtime.Offload.Told Unit → Outcome E A
  | .done () =>
    match ran with
    | some out => out
    | none => .unknown "offloaded call ended without an outcome"
  | .failed => .failed .unavailable
  | .refused => .failed .unavailable
  | .expired => .unknown "offloaded call passed its deadline"
  | .stopped => .unknown "offloaded call interrupted by server stop"

theorem Offloaded.classify_committed {E A : Type} {ran : Option (Outcome E A)}
    {told : Runtime.Offload.Told Unit} {a : A} (h : Offloaded.classify ran told = .ok a) :
    told = .done () ∧ ran = some (.ok a) := by
  cases told <;> cases ran <;> simp_all [Offloaded.classify]

theorem Offloaded.classify_failed {E A : Type} {ran : Option (Outcome E A)}
    {told : Runtime.Offload.Told Unit} {why : Failure} (h : Offloaded.classify ran told = .failed why) :
    told = .refused ∨ told = .failed ∨ (told = .done () ∧ ran = some (.failed why)) := by
  cases told <;> cases ran <;> simp_all [Offloaded.classify]

/-- A query counted under the kind it is given. -/
abbrev Kinded (Q : Type → Type u) (β : Type) := String × Q β

/-- A store of the tables `S` whose transactions abort with an `E`: what the memory, PostgreSQL
and SQLite databases each make (`Database.store`), and what a server and a worker run on. Each
call runs at the moment its caller gives and is counted under the kind it is given. -/
structure Store (S E : Type) [Tables S] where
  /-- What each core's loop runs the store's calls on; its queries are counted under `query`. -/
  backend : EffectBackend (QueryM S E) (fun R => String × TxnM S E R) E
  /-- The database's thread, for every caller off the cores (`Store.txn`). -/
  runner : Runtime.Runner
  /-- The store's driver on `runner`'s thread, used by no other. -/
  onRunner : EffectDriver (Kinded (QueryM S E)) (fun R => String × TxnM S E R) E

namespace Store

variable {S E : Type} [Tables S]

def query {β : Type} (store : Store S E) (kind : String) (moment : Moment) (q : QueryM S E β) :
    Async (Outcome E β) :=
  store.runner.submit (.failed .unavailable) fun id => store.onRunner.query id moment (kind, q)

def txn {β : Type} (store : Store S E) (kind : String) (moment : Moment) (t : TxnM S E β) :
    Async (Outcome E β) :=
  store.runner.submit (.failed .unavailable) fun id => store.onRunner.txn id moment (kind, t)

/-- The answer, the version it was read at, and what it read. -/
def watch {β : Type} (store : Store S E) (kind : String) (moment : Moment) (q : QueryM S E β) :
    Async (Outcome E (β × Version × List Span)) :=
  match store.onRunner.watchQuery with
  | some w => store.runner.submit (.failed .unavailable) fun id => w id moment (kind, q)
  | none => pure (.failed (.refused "this store watches no query"))

end Store

end Lanes.Db
