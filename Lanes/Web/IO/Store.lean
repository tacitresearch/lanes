/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Web.Http.Direct
public import Lanes.Web.IO.Cores
public import Lanes.Web.IO.Live
public import Lanes.Web.Store

/-!
Serving over HTTP with a store behind (`Http.WebStore`), and the IO a store's driver shares:
its counts, and its calls as an adapter of a runtime. Nothing here decides anything (rule 3.9).

- `start` starts an application's program on the store `main` chose (`Started`), and
  `App.store` serves its calls on loops, a core each (`Http.Cores.serveCalls`): by the store's
  driver (`Loops.backend`) when the store allows it (`WebStore.loops`), else each call on an
  offload thread (`Cores.offloaded`).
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
def Cores.offloaded {Q A : Type} (call : Q → Async (Db.Result A))
    (watch : Option (Q → Async (Db.Result (A × Db.Version × List Db.Span))) := none) : Cores.Backend Q A :=
  fun seat => return {
    call := fun c => do
      let ran ← IO.mkRef (none : Option (Db.Result A))
      seat.offload (do ran.set (some (← (call c.request).block))) fun told => do
        seat.reply { id := c.id, result := Offloaded.result (← ran.get) told }
    watch := watch.map fun w c => do
      let ran ← IO.mkRef none
      seat.offload (do ran.set (some (← (w c.request).block))) fun told => do
        seat.watched { id := c.id, result := Offloaded.result (← ran.get) told }
    ready := fun _ _ => pure ()
    tick := pure ()
    wakeAt := pure none
    stop := pure () }

/-- A store's call open for a span: the request's span, the call's, its kind, and when it began on
the monotonic clock and on the wall clock, in nanoseconds. -/
structure Cores.Open where
  parent : Lanes.Trace.Parent
  span : Lanes.Trace.SpanId
  kind : String
  mono_ns : Nat
  wall_ns : Nat

/-- The store's calls of requests that carry a span, each recorded as a child of the request's
span from its start to its reply (`Trace.storeSpan`). At most `open_max` are open on a core; a call
past them is not traced. -/
def Cores.traced {Q A : Type} (t : Telemetry) (kind : Q → String) (backend : Cores.Backend Q A)
    (open_max : Nat := 4096) : Cores.Backend Q A :=
  fun seat => do
    let opened ← IO.mkRef (∅ : Std.HashMap Nat Cores.Open)
    let replied (r : Db.Reply A) : BaseIO Unit := do
      if let some o ← opened.modifyGet fun m => (m.get? r.id, m.erase r.id) then
        let end_ns := o.wall_ns + ((← IO.monoNanosNow) - o.mono_ns)
        t.span ((Trace.storeSpan o.parent o.span o.kind (Trace.outcome r.result) o.wall_ns.toUInt64
          end_ns.toUInt64).bounded t.limits)
      seat.reply r
    let driver ← backend { seat with reply := replied }
    return { driver with
      call := fun c => do
        if let some parent ← seat.entering then
          if (← opened.get).size < open_max then
            let span := (← Ops.freshSpan).span
            let o : Cores.Open :=
              { parent, span, kind := kind c.request, mono_ns := ← IO.monoNanosNow
                wall_ns := ← Ops.wallNs }
            opened.modify (·.insert c.id o)
        driver.call c }

/-- A program started on a store: its calls, which a jobs worker may share, the store's counts, and
how the store serves them on loops. `start` and `startHot` make one. -/
structure Started {Q A : Type} [DecidableEq Q] [DecidableEq A] (p : Db.Program Q A) where
  calls : Db.Calls p
  /-- The store's counts of the program's calls, for the metrics page. -/
  metrics : BaseIO (List Metrics.Family)
  /-- Serve the program's calls on loops, behind the gate `bridge` reads, and its live routes as
  `Cores.Watching` says. -/
  serve : Bridge (Db.Relay.sig Q A) → ServerConfig → Option (Cores.Watching Q A) → IO Running
  /-- What the store tells of its commits, which live routes need. -/
  announcements : Option Db.Announcements := none

/-- Serve a program's calls behind the gate on loops, on as many cores as `Cores.count` gives and
the store's `cores_max` allows: by the store's driver when it allows it (`loops`), else on
offload threads (`Cores.offloaded`). -/
def Cores.serveCalls {Q A : Type} [DecidableEq Q] [DecidableEq A] {p : Db.Program Q A}
    (calls : Db.Calls p) (loops : Except String (Loops p)) (bridge : Bridge (Db.Relay.sig Q A))
    (config : ServerConfig) (watching : Option (Cores.Watching Q A) := none) : IO Running := do
  let count ← Cores.count config
  let traced (b : Cores.Backend Q A) : Cores.Backend Q A :=
    match config.ops.telemetry with
    | some t => Cores.traced t p.kind b
    | none => b
  match loops with
  | .ok l =>
    let cores := match l.cores_max with
      | some most => min count most
      | none => count
    Cores.serveRelay bridge (traced l.backend) { config with cores } watching
  | .error why =>
    let running ← Cores.serveRelay bridge (traced (Cores.offloaded calls.call calls.watch))
      (Cores.offloadedConfig { config with cores := count }) watching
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
                 serve := fun bridge config watching =>
                   Cores.serveCalls calls (WebStore.loops store program) bridge config watching
                 announcements := Db.Store.announcements store }

/-- The options of a program served over a store (`App.store`). -/
structure App.Store where
  /-- Families shown on the metrics page after the store's counts. -/
  metrics : BaseIO (List Metrics.Family) := pure []
  /-- The live routes' options, their keys among them. -/
  live : Live.Options := {}

/-- Live routes served beside a program's calls (`docs/LIVE.md`): the stream at `Live.streamPath`,
and the script and each live query answered by the relay on the core's loop (`Live.Runner.watching`);
or why they cannot be. A program with no live table has none. -/
def Live.serve {Q A : Type} [DecidableEq Q] [DecidableEq A] {p : Db.Program Q A}
    (started : Started p) (bridge : Bridge (Db.Relay.sig Q A)) (opts : Live.Options)
    (config : ServerConfig) :
    IO (Option (Live.Runner × Bridge (Db.Relay.sig Q A) × ServerConfig × Cores.Watching Q A)) := do
  if p.liveTables.isEmpty then return none
  let some keys := opts.signing | throw (.userError "live routes need a key: App.Store.live.keys is empty")
  if started.calls.watch.isNone then throw (.userError "this store serves no live route")
  let some heard := started.announcements | throw (.userError "this store announces no commit, which live routes need")
  let runner ← Live.Runner.start opts keys heard
  let bridge := { bridge with
    decode := fun id r =>
      if r.path == Live.streamPath && (Stream.msg? r).isNone then .error (Response.events [])
      else bridge.decode id r }
  let config := { config with
    streams := some fun r => r.path == Live.streamPath || config.streams.any (· r)
    pulled := some fun r => do
      match ← runner.pull r with
      | some response => return some response
      | none => match config.pulled with
        | some ask => ask r
        | none => return none }
  return some (runner, bridge, config, runner.watching p.live bridge)

/-- A program over a store, started first (`start`, `startHot`), its calls served on loops behind
the gate `bridge` reads: by the store's driver when it allows it, else on offload threads, with
its live routes (`Live.serve`). The metrics page shows the store's counts, then `opts.metrics`. -/
def App.store {Q A : Type} [DecidableEq Q] [DecidableEq A] {p : Db.Program Q A}
    (started : Started p) (bridge : Bridge (Db.Relay.sig Q A)) (opts : App.Store := {}) : App where
  run config := do
    let given := config.ops.metrics
    let config := { config with
      ops := { config.ops with metrics := return (← given) ++ (← started.metrics) ++ (← opts.metrics) } }
    match ← Live.serve started bridge opts.live config with
    | none => started.serve bridge config none
    | some (runner, bridge, config, watching) =>
      try return (← started.serve bridge config (some watching)).alsoStop runner.stop
      catch e =>
        runner.stop
        throw e

end Lanes.Http
