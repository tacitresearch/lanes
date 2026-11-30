/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Web.Http.Direct
public import Lanes.Web.IO.Server
public import Lanes.Web.Store

/-!
Serving over HTTP with a store behind (`Http.WebStore`), and the IO a store's driver shares:
its counts, and its calls as an adapter of a runtime. Nothing here decides anything (rule 3.9).

- `serveProgram` starts an application's program on the store `main` chose and serves it with
  `serveCalls`.
- `serveCalls` serves a program's calls on loops, a core each (`Http.serveCores`): by the
  store's driver (`Loops.backend`) when the store allows it (`WebStore.loops`), else each call
  on an offload thread (`Cores.offloaded`). A request's `arrive` runs off its core's thread. It
  says on standard error which.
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

/-- Serve a program's calls behind the gate on loops, on as many cores as `Cores.count` gives and
the store's `cores_max` allows: by the store's driver when it allows it (`loops`), else on
offload threads (`Cores.offloaded`). It says on standard error which, and why. The metrics page
shows `metrics` after what `config` gives it. -/
def serveCalls {Q A : Type} [DecidableEq Q] [DecidableEq A] (bridge : Bridge (Db.Relay.sig Q A))
    {p : Db.Program Q A} (calls : Db.Calls p) (loops : Except String (Loops p))
    (config : ServerConfig := {})
    (arrive : Option (Request → IO (Except Response Request)) := none)
    (metrics : BaseIO (List Metrics.Family) := pure []) : Async Running := do
  let given := config.ops.metrics
  let config := { config with ops := { config.ops with metrics := return (← given) ++ (← metrics) } }
  let (l, why) := match loops with
    | .ok l => (l, none)
    | .error why => ({ backend := Cores.offloaded calls.call }, some why)
  let count ← Cores.count config
  let cores := match l.cores_max with
    | some most => min count most
    | none => count
  match why with
  | none =>
    let running ← serveCores bridge l.backend { config with cores } arrive
    IO.eprintln s!"lanes: serving on {cores} loops"
    return running
  | some why =>
    let running ← serveCores bridge l.backend (Cores.offloadedConfig { config with cores }) arrive
    IO.eprintln s!"lanes: serving on {cores} loops, the store's calls on offload threads: {why}"
    return running.offloadedFor why

/-- Start `program` on the store `main` chose and serve its calls (`serveCalls`), with the
store's counts on the metrics page; or the problems that stop it, which `Db.Store.start`
gives. A store whose lifetime is the process says so on standard error. -/
def serveProgram {S : Type} [WebStore S] {Q A : Type} [DecidableEq Q] [DecidableEq A]
    (bridge : Bridge (Db.Relay.sig Q A)) (store : S) (program : Db.Program Q A)
    (config : ServerConfig := {})
    (arrive : Option (Request → IO (Except Response Request)) := none) :
    Async (Except (List String) Running) := do
  match ← Db.Store.start store program with
  | .error problems => return .error problems
  | .ok calls =>
    if let some notice := (Db.Store.lifetime store).notice then IO.eprintln notice
    return .ok (← serveCalls bridge calls (WebStore.loops store program) config arrive
      (WebStore.metrics store))

end Lanes.Http
