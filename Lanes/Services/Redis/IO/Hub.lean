/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Services.Redis.IO.Pool
public import Lanes.Services.Redis.IO.Subscriber
public import Lanes.Web.IO.Hub

/-!
Redis/Valkey pub/sub cross-instance bridge for `Lanes.Http.Hub`:
- Publishes JSON-encoded `WebSocket.HubFrame` payloads sequentially on per-topic channels
  (`<channel>:<topic>`) inside the hub's ordered bridge worker (preventing publish reordering).
- Subscribes via `Redis.Subscriber` using pattern `<channel>:*` (and exact `<channel>` for peer
  compatibility) and surfaces reconnect gaps explicitly through `Hub.Event.bridgeGap`.
-/

public section

namespace Lanes.Redis.Hub

open Lanes.Http Lanes.WebSocket Std.Async

/-- Per-topic Redis pub/sub channel name `<channelPrefix>:<topic>`. -/
private def topicChannel (channelPrefix topic : String) : ByteArray :=
  (s!"{channelPrefix}:{topic}").toUTF8

/-- Build a `Hub.Bridge` backed by a Redis `Pool` (for ordered sequential `PUBLISH` on per-topic
channels `<channel>:<topic>`) and a dedicated `Redis.Subscriber` on pattern `<channel>:*` plus
exact `<channel>`. Surfaces reconnect gaps explicitly via `onGap`. -/
@[no_expose] def bridge (pool : Pool) (client : Client.Config) (channel : String) (origin : String)
    (timeout_ms : Nat := 5000) : IO Http.Hub.Bridge := do
  return {
    publish := fun topic message => do
      let payload := (HubFrame.encode { origin, topic, message }).toUTF8
      let target := topicChannel channel topic
      let work : Async Bool := do
        match ← observing (pool.exec timeout_ms (.publish target payload)) with
        | .ok (.value _) => return true
        | .ok .unknown | .ok (.refused _) | .error _ => return false
      let run : IO Bool := do
        match ← IO.wait (← work.asTask) with
        | .ok ok => return ok
        | .error _ => return false
      match ← run.toBaseIO with
      | .ok ok => return ok
      | .error _ => return false
    listen := fun deliver onGap => do
      let cfg : Subscriber.Config := {
        channels := [channel.toUTF8]
        patterns := [(channel ++ ":*").toUTF8]
      }
      let handle ← (Subscriber.start client cfg fun delivery => do
        match delivery with
        | .message m =>
          if let some raw := String.fromUTF8? m.payload then
            if let some frame := HubFrame.decode raw then
              if frame.origin != origin then deliver frame.topic frame.message
        | .gap => onGap none
        | .opening => pure ()).block
      return discard <| handle.stop.asTask.toBaseIO
  }

end Lanes.Redis.Hub
