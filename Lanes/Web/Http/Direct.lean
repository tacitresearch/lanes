/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Db.Relay
public import Lanes.Web.Http.Admit

/-!
The relay off the runtime. An application whose logic is a handler is `served` over the relay
(`Lanes/Db/Relay.lean`), an actor that keeps nothing, so its step need not be made by the
runtime: the task that put a request before the gate makes it, where the gate admitted the
request and again where the store answered.

`Direct.admitted` and `Direct.replied` are those two steps, with the bridge's reading of what
the relay puts out. The server (`Http.serveHandler`) and `Http.Loopback` perform what they
return. `Direct.memory` is the path against a database in memory, where a call's transaction
runs at once.

`Lanes/Web/Http/DirectSound.lean` proves that a run of the path is a run of `fronted` over the
relay, with the same requests, answers, calls and replies.
-/

@[expose] public section

namespace Lanes.Http.Direct

open Lanes.Db

variable {Q A : Type} [DecidableEq Q] [DecidableEq A]

/-- What the path does with an input the gate admitted. -/
inductive Deed (Q : Type) where
  /-- The bridge reads the relay's output as a response: the gate is given it. -/
  | answer (answer : ReqId × Response)
  | call (c : Call Q)
  /-- The relay's output is no response and no call: nothing is done. -/
  | nothing

/-- The relay's step on an input the gate admitted, as the path performs it. -/
def admitted (bridge : Bridge (Relay.sig Q A)) (x : Relay.In Q A) : Deed Q :=
  match bridge.encode (Relay.relay x), Relay.relay x with
  | some answer, _ => .answer answer
  | none, .call c => .call c
  | none, _ => .nothing

/-- The relay's step on a reply of the store: the answer the gate is given, if the bridge reads
the relay's output as one. -/
def replied (bridge : Bridge (Relay.sig Q A)) (reply : Reply A) : Option (ReqId × Response) :=
  bridge.encode (Relay.relay (.store reply))

/-- The path against a database in memory: a call's transaction runs on `db` at once, at a
context of the call's own (`Handler.call`, `Db.ownCtx`). The database after, and the answer the
gate is given. -/
def memory (bridge : Bridge (Relay.sig Q A)) (handler : Handler Q A) (x : Relay.In Q A)
    (db : Db) : Db × Option (ReqId × Response) :=
  match admitted bridge x with
  | .answer answer => (db, some answer)
  | .call c =>
    let (result, db) := handler.call (Db.ownCtx handler c) c.request db
    (db, replied bridge { id := c.id, result })
  | .nothing => (db, none)

end Lanes.Http.Direct
