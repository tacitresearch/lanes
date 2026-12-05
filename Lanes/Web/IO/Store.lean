/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Web.IO.Cores
public import Lanes.Web.IO.Live
public import Lanes.Web.Store

/-!
Serving over HTTP with a store behind (`Http.WebStore`), and the IO a store's driver shares:
its counts, and its calls as an adapter of a runtime. Nothing here decides anything.

- `start` starts an application's program on the store `main` chose (`Started`), which
  `App.router` (`Lanes/Web/IO/Router.lean`) serves on loops, a core each: by the store's driver
  (`Loops.backend`) when the store allows it (`WebStore.loops`), else each call on an offload
  thread (`Cores.offloaded`).
- `Calls.handler` runs a system's calls to a store, as the adapter of `Lanes/Db/Model.lean`'s
  port.
- `Counts` is where a driver counts its calls (`Lanes/Db/Counts.lean`), read for the server's
  metrics page.
-/

public section

namespace Lanes.Db

open Std.Async

/-- The counts of the stores it is given to, by kind of request: at most `kinds_max` kinds, and
`other` for the calls of every kind past them (`Tallies`). -/
structure Counts where
  private mk ::
  kinds_max : Nat
  private tallies : IO.Ref (Tallies kinds_max)
  /-- The tallies of each core of a server on loops (`part`). -/
  private parts : IO.Ref (Array (IO.Ref (Tallies kinds_max)))

def Counts.new (kinds_max : Nat := 32) : BaseIO Counts :=
  return { kinds_max, tallies := ← IO.mkRef {}, parts := ← IO.mkRef #[] }

/-- What one core counts in: tallies of its own, which only its thread writes. `read` adds the
tallies of every core. -/
def Counts.part (c : Counts) : BaseIO Counts := do
  let tallies ← IO.mkRef {}
  c.parts.modify (·.push tallies)
  return { c with tallies }

def Counts.count (c : Counts) (kind : String) (f : Tally → Tally) : BaseIO Unit :=
  c.tallies.modify (·.count kind f)

def Counts.read (c : Counts) : BaseIO (Tallies c.kinds_max) := do
  (← c.parts.get).foldlM (fun sum part => return sum.merge (← part.get)) (← c.tallies.get)

/-- The counts as metrics, for `OpsConfig.metrics`. -/
def Counts.metrics (c : Counts) : BaseIO (List Metrics.Family) :=
  return (← c.read).families

end Lanes.Db

namespace Lanes.Http

open Std.Async

/-- The configuration of a server whose store's calls are offloaded: at least `offload_max`
offload threads, so that as many calls run at once as may be in flight. -/
def Cores.offloadedConfig (config : ServerConfig) : ServerConfig :=
  { config with offloadThreads := max config.offloadThreads config.offload_max }

/-- A program's calls run off each core's thread, each on an offload thread for as long as it
runs (`Seat.offloadCancellable`, at most `offload_max` across the cores), its result as
`Offloaded.result` decides: for a store no loop drives, a function or PostgreSQL with
several hosts. `Driver.cancel` cancels queued/in-flight offload work immediately on Gate `504` (#323). -/
def Cores.offloaded {Q A : Type} (call : Q → Async (Db.Result A))
    (watch : Option (Q → Async (Db.Result (A × Db.Version × List Db.Span))) := none) : Cores.Backend Q A :=
  fun seat => do
    let cancels ← IO.mkRef ({} : Std.HashMap ReqId (BaseIO Unit))
    return {
      call := fun c => do
        let ran ← IO.mkRef (none : Option (Db.Result A))
        let cancelFn ← seat.offloadCancellable (do ran.set (some (← (call c.request).block))) fun told => do
          cancels.modify (·.erase c.id)
          seat.reply { id := c.id, result := Offloaded.result (← ran.get) told }
        cancels.modify (·.insert c.id cancelFn)
      watch := watch.map fun w c => do
        let ran ← IO.mkRef none
        let cancelFn ← seat.offloadCancellable (do ran.set (some (← (w c.request).block))) fun told => do
          cancels.modify (·.erase c.id)
          seat.watched { id := c.id, result := Offloaded.result (← ran.get) told }
        cancels.modify (·.insert c.id cancelFn)
      cancel := fun id => do
        if let some cancelFn ← cancels.modifyGet fun m => (m[id]?, m.erase id) then
          cancelFn
      ready := fun _ _ => pure ()
      tick := pure ()
      wakeAt := pure none
      stop := do
        let all ← cancels.modifyGet fun m => (m.toList, {})
        for (_, cancelFn) in all do cancelFn }

/-- A program started on a store: its calls, which a jobs worker may share, the store's counts, and
how the store runs on core loops. `start` makes one. -/
structure Started {Q A : Type} [DecidableEq Q] [DecidableEq A] (p : Db.Program Q A) where
  calls : Db.Calls p
  /-- How the store runs on core loops, or why it offloads (`WebStore.loops`). -/
  loops : Except String (Loops p)
  /-- The store's counts of the program's calls, for the metrics page. -/
  metrics : BaseIO (List Metrics.Family)
  /-- What the store tells of its commits, which live routes need. -/
  announcements : Option Db.Announcements := none

/-- Start `program` on the store `main` chose; or the problems that stop it, which
`Db.Store.start` gives: tables not as declared, a migration that failed. A store whose lifetime
is the process says so on standard error. -/
def start {S : Type} [WebStore S] {Q A : Type} [DecidableEq Q] [DecidableEq A] (store : S)
    (program : Db.Program Q A) : Async (Except (List String) (Started program)) := do
  match ← Db.Store.start store program with
  | .error problems => return .error problems
  | .ok calls =>
    if let some notice := (Db.Store.lifetime store).notice then IO.eprintln notice
    let loops := WebStore.loops store program
    return .ok { calls, loops, metrics := WebStore.metrics store
                 announcements := Db.Store.announcements store }

/-- The options of a program served over a store (`App.router`, `App.routerWebsocket`). -/
structure App.Store where
  /-- Families shown on the metrics page after the store's counts. -/
  metrics : BaseIO (List Metrics.Family) := pure []
  /-- The live routes' options, their keys among them. -/
  live : Live.Options := {}

end Lanes.Http
