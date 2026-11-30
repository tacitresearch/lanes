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
- `serveCalls` serves a program's calls on loops, a core each (`Http.serveCores` with the
  store's `Loops.backend`), when both halves allow it: the server's (`loopsServe`: in the clear,
  no streams, no `arrive`) and the store's (`WebStore.loops`). Otherwise it serves them on
  tasks, with `serveHandler`. It says on standard error which way it serves and, on tasks, why;
  `Running.served` holds the same.
- `serveStore` serves a system on the runtime. An output the port reads as a call runs on a task
  of its own, and its result comes back as an input.
- `serveHandler` serves an application whose logic is a handler so: the relay
  (`Lanes/Db/Relay.lean`) behind the gate, on a runtime. It is for what a loop does not serve:
  a store that is a function, streams and `arrive`. `serveCalls` serves on loops where it can
  (`Lanes/Web/IO/Cores.lean`), and not yet with TLS (issue #538).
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
    {sys : System σ} [Hashable σ.Id] (port : Port σ Q A) (rt : Runtime sys) (out : σ.Out) :
    Async Unit := do
  if let some c := port.call out then
    background do
      let result ← try calls.call c.request catch _ => pure .unknown
      discard <| rt.tryInput (port.reply { id := c.id, result })

end Lanes.Db

namespace Lanes.Http

open Std.Async

/-- Serve `sys` behind the gate on the runtime, its calls to the store run by `call`, each on a
task of its own. A result that finds the inbox full is dropped, which the store's model allows
as a lost answer. -/
def serveStore {σ : Signature} (sys : System σ) [Hashable σ.Id] {Q A : Type} (bridge : Bridge σ)
    (port : Db.Port σ Q A) (call : Q → Async (Db.Result A)) (config : ServerConfig := {})
    (runtimeConfig : Runtime.Config := {}) (onOutput : σ.Out → Async Unit := fun _ => pure ())
    (arrive : Option (Request → IO (Except Response Request)) := none) :
    Async (Server (admittedFronted sys bridge)) := do
  let running : IO.Promise (Option (Server (admittedFronted sys bridge))) ← IO.Promise.new
  let out : σ.Out → Async Unit := fun o =>
    match port.call o with
    | some c => background do
      let result ← try call c.request catch _ => pure .unknown
      if let some (some server) ← await running.result? then
        discard <| server.tryInput (port.reply { id := c.id, result })
    | none => onOutput o
  let server ← serveFronted sys bridge config runtimeConfig out arrive
  running.resolve (some server)
  return server

/-- Serve an application whose logic is a handler on tasks: the relay behind the gate on a
runtime, `bridge` reading and writing its inputs and outputs, and `call` running its calls to
the store. A call that throws is answered unknown. -/
def serveHandler {Q A : Type} [DecidableEq Q] [DecidableEq A] (bridge : Bridge (Db.Relay.sig Q A))
    (call : Q → Async (Db.Result A)) (config : ServerConfig := {})
    (arrive : Option (Request → IO (Except Response Request)) := none) :
    Async (Server (admittedFronted (Db.Relay.system Q A) bridge)) :=
  serveStore (Db.Relay.system Q A) bridge (Db.Relay.port Q A) call config (arrive := arrive)

/-- Whether loops can serve what the server is asked: in the clear, with no streams and no
`arrive`; else why not, in that order. The store has a half of its own (`WebStore.loops`). -/
def loopsServe (config : ServerConfig) (arrives : Bool) : Except String Unit :=
  if config.tls.isSome then .error "the server has TLS"
  else if config.streams.isSome then .error "requests may stream"
  else if arrives then .error "requests have work in IO before they enter (arrive)"
  else .ok ()

/-- Serve a program's calls behind the gate: on loops when both the server and the store allow
it (`loops`), on as many cores as `Cores.count` gives and the store's `cores_max` allows; else on
tasks (`serveHandler`). It says on standard error which way it serves and, on tasks, why. The
metrics page shows `metrics` after what `config` gives it. -/
def serveCalls {Q A : Type} [DecidableEq Q] [DecidableEq A] (bridge : Bridge (Db.Relay.sig Q A))
    {p : Db.Program Q A} (calls : Db.Calls p) (loops : Except String (Loops p))
    (config : ServerConfig := {})
    (arrive : Option (Request → IO (Except Response Request)) := none)
    (metrics : BaseIO (List Metrics.Family) := pure []) : Async Running := do
  let given := config.ops.metrics
  let config := { config with ops := { config.ops with metrics := return (← given) ++ (← metrics) } }
  match loopsServe config arrive.isSome *> loops with
  | .ok l =>
    let count ← Cores.count config
    let cores := match l.cores_max with
      | some most => min count most
      | none => count
    let running ← serveCores bridge l.backend { config with cores }
    IO.eprintln s!"lanes: serving on {cores} loops"
    return running
  | .error why =>
    let server ← serveHandler bridge calls.call config arrive
    IO.eprintln s!"lanes: serving on tasks, the relay on a runtime: {why}"
    return .ofServer server why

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
    if Db.Store.lifetime store matches .process then
      IO.eprintln "lanes: the store keeps what it commits only until this process ends"
    return .ok (← serveCalls bridge calls (WebStore.loops store program) config arrive
      (WebStore.metrics store))

end Lanes.Http
