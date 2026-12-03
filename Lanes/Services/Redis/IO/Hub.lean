/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Services.Redis.IO.Pool
public import Lanes.Services.Redis.IO.Subscriber
public import Lanes.Web.IO.Hub

/-!
Redis/Valkey pub/sub cross-instance bridge for `Lanes.Http.Hub`: publishes JSON-encoded
`WebSocket.HubFrame` payloads on `<channel>` and subscribes via `Redis.Subscriber`, ignoring
echoes matching this instance's `origin`.
-/

public section

namespace Lanes.Redis.Hub

open Lanes.Http Lanes.WebSocket Std.Async

/-- Build a `Hub.Bridge` backed by a Redis `Pool` (for `PUBLISH`) and a dedicated
`Redis.Subscriber` on `channel`. Pass a distinct `origin` per running instance so local
publishes are not delivered twice. -/
def bridge (pool : Pool) (client : Client.Config) (channel : String) (origin : String)
    (timeout_ms : Nat := 5000) : Http.Hub.Bridge where
  publish topic message := do
    let payload := (HubFrame.encode { origin, topic, message }).toUTF8
    let work : Async Unit := do
      let _ ← pool.exec timeout_ms (.publish channel.toUTF8 payload)
      pure ()
    discard <| work.asTask.toBaseIO
  listen deliver := do
    let cfg : Subscriber.Config := { channels := [channel.toUTF8] }
    let handle ← (Subscriber.start client cfg fun delivery => do
      match delivery with
      | .message m =>
        if let some raw := String.fromUTF8? m.payload then
          if let some frame := HubFrame.decode raw then
            if frame.origin != origin then deliver frame.topic frame.message
      | .opening | .gap => pure ()).block
    return discard <| handle.stop.asTask.toBaseIO

end Lanes.Redis.Hub
