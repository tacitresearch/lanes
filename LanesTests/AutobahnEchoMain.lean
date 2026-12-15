/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lanes

/-!
Minimal WebSocket echo server (`Endpoint.ws` over `App.run`) for the Autobahn WebSocket
conformance suite (`scripts/autobahn.py`).

Echoes every text and binary message back to the client on `GET /`. Configures generous payload,
message, and outbox bounds (`20 MiB` payload/message, `32 MiB` outbox) so Autobahn's section 9
large-message cases (up to 16 MiB) can round-trip while still enforcing bounded memory.
-/

namespace LanesTests.AutobahnEcho

open Lanes Lanes.Db Lanes.Http

/-- WebSocket session limits sized for Autobahn section 9 (up to 16 MiB single-frame echo). -/
def wsConfig : WebSocket.Session.Config := {
  limits := { maxPayload := 20 <<< 20, maxMessage := 20 <<< 20 }
  frame_max := 65536
  outbox_max := 32 <<< 20
}

/-- Storeless router serving an anonymous WebSocket echo endpoint at `GET /`. -/
def router (origin : String) : Router Unit String Db.NoCmd :=
  Router.of [SubRouter.mount (U := Unit) {
    name := "autobahn"
    auth := { origin := some origin }
    endpoints := [
      .ws "echo" (.get .root : Route Unit) .anon
        (onConnect := fun _ => return .accept () [])
        (onMessage := fun _ _ msg => return .reply () [msg])
        (config := wsConfig)
    ] }]

end LanesTests.AutobahnEcho

open Lanes LanesTests.AutobahnEcho in
def main (args : List String) : IO UInt32 :=
  App.run
    { name := "lanesAutobahnEcho"
      migrations := []
      writes := App.Writes.unit
      router }
    args
