/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Services.Postgres.IO.Listen
public import Lanes.Services.Postgres.IO.Engine
public import Lanes.Web.IO.Hub

/-!
PostgreSQL `LISTEN/NOTIFY` cross-instance bridge for `Lanes.Http.Hub`: publishes JSON-encoded
`WebSocket.HubFrame` payloads via `pg_notify` and delivers peer notifications while ignoring
echoes matching this instance's `origin`.
-/

public section

namespace Lanes.Postgres.Hub

open Lanes.Http Lanes.WebSocket Std.Async

/-- PostgreSQL `NOTIFY` rejects payloads of 8000 bytes or more. -/
def payload_max_bytes : Nat := 7999

/-- Build a `Hub.Bridge` backed by a PostgreSQL `Pool` (for `pg_notify`) and a `Listen` session
on `BgLoop` for `channel`. Pass a distinct `origin` per running instance so local publishes are
not delivered twice. -/
def bridge (pool : Pool) (client : Client.Config) (channel : Listen.Channel) (origin : String)
    (timeout_ms : Nat := 5000) (publish_max : Nat := 256) : IO Http.Hub.Bridge := do
  let inflight ← IO.mkRef (0 : Nat)
  return {
    publish := fun topic message => do
      let payload := HubFrame.encode { origin, topic, message }
      if payload.utf8ByteSize > payload_max_bytes then return
      let allowed ← inflight.modifyGet fun n =>
        if n < publish_max then (true, n + 1) else (false, n)
      unless allowed do return
      let work : Async Unit := do
        try
          let _ ← pool.withSession timeout_ms fun s =>
            s.exec (.statement { sql := "SELECT pg_notify($1, $2)", params := [some channel.name, some payload] })
          pure ()
        finally
          inflight.modify (· - 1)
      discard <| work.asTask.toBaseIO
    listen := fun deliver => do
      let listener ← Listen.start {
        client
        channel
        heard := fun raw => do
          if let some frame := HubFrame.decode raw then
            if frame.origin != origin then deliver frame.topic frame.message
      }
      return discard <| listener.stop.asTask.toBaseIO
  }

end Lanes.Postgres.Hub
