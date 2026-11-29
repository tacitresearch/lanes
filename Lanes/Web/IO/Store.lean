/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Web.Http.Direct
public import Lanes.Web.IO.Server

/-!
Serving over HTTP with the typed store behind, its calls run by a function: PostgreSQL's driver
(`Postgres.Typed.serve`) or the store in memory of the test kit (`Lanes.Testing.Store`). Neither
function here decides anything (rule 3.9).

- `serveHandler` serves an application whose logic is a handler. No runtime runs. The task that
  put a request before the gate does what `Direct.admitted` says: it starts the call, and the
  task the call ends on gives the gate what `Direct.replied` says.
  `Lanes/Web/Http/DirectSound.lean` proves this path is the relay behind the gate.
- `serveStore` serves any other system on the runtime. An output the port reads as a call runs on
  a task of its own, and its result comes back as an input.
-/

public section

namespace Lanes.Http

open Std.Async

/-- Serve an application whose logic is a handler: `bridge` reads and writes the relay's inputs
and outputs, and `call` runs a call to the store. A call that throws is answered unknown. -/
def serveHandler {Q A : Type} [DecidableEq Q] [DecidableEq A] (bridge : Bridge (Db.Relay.sig Q A))
    (call : Q → Async (Db.Result A)) (config : ServerConfig := {})
    (arrive : Option (Request → IO (Except Response Request)) := none) :
    Async (Server (admittedFronted (Db.Relay.system Q A) bridge)) :=
  serveDirect (Db.Relay.system Q A) bridge (config := config) (arrive := arrive) fun x answer =>
    match Direct.admitted bridge x with
    | .answer a => answer a
    | .call c => do
      let finish (result : Except IO.Error (Db.Result A)) : BaseIO Unit :=
        let result := match result with
          | .ok result => result
          | .error _ => .unknown
        match Direct.replied bridge { id := c.id, result } with
        | some a => answer a
        | none => pure ()
      match ← BaseAsync.toRawBaseIO (call c.request) with
      | .pure result => finish result
      | .ofTask task => discard <| BaseIO.mapTask (t := task) (sync := true) finish
    | .nothing => pure ()

/-- Serve `sys` behind the gate on the runtime, its calls to the store run by `call`, each on a
task of its own. A result that finds the inbox full is dropped, which the store's model allows
as a lost answer. For a system that is more than the relay: the relay is `serveHandler`'s. -/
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

end Lanes.Http
