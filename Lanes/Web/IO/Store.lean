/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Web.Http.Direct
public import Lanes.Web.IO.Cores
public import Lanes.Web.Store

/-!
Serving over HTTP with a store behind (`Http.WebStore`), and the IO a store's driver shares:
its counts, and its calls as an adapter of a runtime. Nothing here decides anything (rule 3.9).

- `App.program` starts an application's program on the store `main` chose, and `App.calls`
  takes one already started. Either serves the calls on loops, a core each
  (`Http.Cores.serveRelay`): by the store's driver (`Loops.backend`) when the store allows it
  (`WebStore.loops`), else each call on an offload thread (`Cores.offloaded`).
- `Calls.handler` runs a system's calls to a store, as the adapter of `Lanes/Db/Model.lean`'s
  port.
- `Counts` is where a driver counts its calls (`Lanes/Db/Counts.lean`), read for the server's
  metrics page.
-/

public section

namespace Lanes.Db

open Std.Async

/-- The counts of the stores it is given to, by kind of request: at most `kinds_max` kinds, and
`other` for the calls of every kind past them (`Tallies`, rule 2.6). -/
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

/-- A program's calls as an adapter: each call on a task of its own, its result handed back as
an input. A result that finds the inbox full is dropped, which the model allows as a lost
answer. -/
def Calls.handler {Q A : Type} {p : Program Q A} (calls : Calls p) {σ : Signature}
    (port : Port σ Q A) (input : σ.In → BaseIO Bool) (out : σ.Out) :
    Async Unit := do
  if let some c := port.call out then
    background do
      let result ← try calls.call c.request catch _ => pure .unknown
      discard <| input (port.reply { id := c.id, result })

end Lanes.Db

namespace Lanes.Http

open Std.Async

/-- The configuration of a server whose store's calls are offloaded: at least `offload_max`
offload threads, so that as many calls run at once as may be in flight. -/
def Cores.offloadedConfig (config : ServerConfig) : ServerConfig :=
  { config with offloadThreads := max config.offloadThreads config.offload_max }

/-- A program's calls run off each core's thread, each on an offload thread for as long as it
runs (`Seat.offload`, at most `offload_max` across the cores), its result as
`Offloaded.result` decides: for a store no loop drives, a function or PostgreSQL with
several hosts. -/
def Cores.offloaded {Q A : Type} (call : Q → Async (Db.Result A)) : Cores.Backend Q A :=
  fun seat => return {
    call := fun c => do
      let ran ← IO.mkRef (none : Option (Db.Result A))
      seat.offload (do ran.set (some (← (call c.request).block))) fun told => do
        seat.reply { id := c.id, result := Offloaded.result (← ran.get) told }
    ready := fun _ _ => pure ()
    tick := pure ()
    wakeAt := pure none
    stop := pure () }

/-- A program started on a store: its calls, which a jobs worker may share, the store's counts, and
how the store serves them on loops. `start` and `startHot` make one. -/
structure Started {Q A : Type} [DecidableEq Q] [DecidableEq A] (p : Db.Program Q A) where
  calls : Db.Calls p
  /-- The store's counts of the program's calls, for the metrics page. -/
  metrics : BaseIO (List Metrics.Family)
  /-- Its calls go through hot rows. -/
  hot : Bool := false
  /-- Serve the program's calls on loops, behind the gate `bridge` reads. -/
  serve : Bridge (Db.Relay.sig Q A) → ServerConfig → IO Running

/-- Serve a program's calls behind the gate on loops, on as many cores as `Cores.count` gives and
the store's `cores_max` allows: by the store's driver when it allows it (`loops`), else on
offload threads (`Cores.offloaded`). -/
def Cores.serveCalls {Q A : Type} [DecidableEq Q] [DecidableEq A] {p : Db.Program Q A}
    (calls : Db.Calls p) (loops : Except String (Loops p)) (bridge : Bridge (Db.Relay.sig Q A))
    (config : ServerConfig) : IO Running := do
  let count ← Cores.count config
  match loops with
  | .ok l =>
    let cores := match l.cores_max with
      | some most => min count most
      | none => count
    Cores.serveRelay bridge l.backend { config with cores }
  | .error why =>
    let running ← Cores.serveRelay bridge (Cores.offloaded calls.call)
      (Cores.offloadedConfig { config with cores := count })
    return running.offloadedFor why

/-- Start `program` on the store `main` chose; or the problems that stop it, which
`Db.Store.start` gives: tables not as declared, a migration that failed. A store whose lifetime
is the process says so on standard error. -/
def start {S : Type} [WebStore S] {Q A : Type} [DecidableEq Q] [DecidableEq A] (store : S)
    (program : Db.Program Q A) : Async (Except (List String) (Started program)) := do
  match ← Db.Store.start store program with
  | .error problems => return .error problems
  | .ok calls =>
    if let some notice := (Db.Store.lifetime store).notice then IO.eprintln notice
    return .ok { calls, metrics := WebStore.metrics store
                 serve := Cores.serveCalls calls (WebStore.loops store program) }

/-- The options of a program served over a store (`App.store`). -/
structure App.Store where
  /-- Families shown on the metrics page after the store's counts. -/
  metrics : BaseIO (List Metrics.Family) := pure []

/-- A program over a store, started first (`start`, `startHot`), its calls served on loops behind
the gate `bridge` reads: by the store's driver when it allows it, else on offload threads. The
metrics page shows the store's counts, then `opts.metrics`. -/
def App.store {Q A : Type} [DecidableEq Q] [DecidableEq A] {p : Db.Program Q A}
    (started : Started p) (bridge : Bridge (Db.Relay.sig Q A)) (opts : App.Store := {}) : App where
  hot := started.hot
  start config :=
    let given := config.ops.metrics
    started.serve bridge { config with
      ops := { config.ops with metrics := return (← given) ++ (← started.metrics) ++ (← opts.metrics) } }

end Lanes.Http
