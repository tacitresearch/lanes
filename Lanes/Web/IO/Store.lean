/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Web.Http.Direct
public import Lanes.Web.IO.Server

/-!
Serving over HTTP on tasks with the typed store behind, its calls run by a function:
PostgreSQL's driver (`Postgres.Typed.Store.call`) or the store in memory of the test kit
(`Lanes.Testing.Store`). Neither function here decides anything (rule 3.9).

- `serveStore` serves a system on the runtime. An output the port reads as a call runs on a task
  of its own, and its result comes back as an input.
- `serveHandler` serves an application whose logic is a handler so: the relay
  (`Lanes/Db/Relay.lean`) behind the gate, on a runtime. It is for what a loop does not serve:
  a store that is a function, and streams. `Postgres.Typed.serve` serves on loops where it can
  (`Lanes/Web/IO/Cores.lean`), and not yet with TLS or `arrive` (issue #538).
-/

public section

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

end Lanes.Http
