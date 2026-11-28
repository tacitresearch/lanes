/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Db.Model
public import Lanes.Web.IO.Server

/-!
A system served over HTTP whose calls to the typed store are run by a function it is given. It
decides nothing (rule 3.9): an output the port reads as a call is run on a task of its own, and
its result comes back as an input; any other output the bridge does not answer goes to
`onOutput`. The function may be PostgreSQL's driver (`Postgres.Typed.serve`) or the store in
memory of the test kit (`Lanes.Testing.Store`).
-/

public section

namespace Lanes.Http

open Std.Async

/-- Serve `sys` behind the gate, its calls to the store run by `call`, each on a task of its
own. A result that finds the inbox full is dropped, which the store's model allows as a lost
answer. -/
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
