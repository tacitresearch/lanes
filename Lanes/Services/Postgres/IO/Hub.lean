/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Services.Postgres.IO.Listen
public import Lanes.Services.Postgres.IO.Engine
public import Lanes.Web.IO.Hub

/-!
PostgreSQL `LISTEN/NOTIFY` cross-instance bridge for `Lanes.Http.Hub`:
- Publishes JSON-encoded `WebSocket.HubFrame` payloads sequentially via `pg_notify` on the hub's
  ordered bridge worker (preventing publish reordering) and explicitly returns `false` when the
  7999-byte `NOTIFY` payload limit or database call fails (never silent drops).
- Supports per-topic PostgreSQL channel routing via `topicChannel` (sanitized identifier bounded
  to 63 bytes) alongside the shared `channel` entry point.
-/

public section

namespace Lanes.Postgres.Hub

open Lanes.Http Lanes.WebSocket Std.Async

/-- PostgreSQL `NOTIFY` rejects payloads of 8000 bytes or more. -/
def payload_max_bytes : Nat := 7999

/-- Derive a deterministic, valid PostgreSQL `LISTEN/NOTIFY` channel identifier (≤ 63 bytes) for
`topic` under `prefixChannel`. -/
def topicChannel (prefixChannel : Listen.Channel) (topic : String) : String :=
  let clean := String.ofList ((topic.toList.map fun c =>
    if c.isAlphanum || c == '_' then c.toLower else '_').take 40)
  let raw := s!"{prefixChannel.name}_{clean}"
  (raw.take 63).toString

/-- Build a `Hub.Bridge` backed by a PostgreSQL `Pool` (for ordered sequential `pg_notify`) and a
`Listen` session on `BgLoop` for `channel`. Pass a distinct `origin` per running instance so local
publishes are not delivered twice. -/
def bridge (pool : Pool) (client : Client.Config) (channel : Listen.Channel) (origin : String)
    (timeout_ms : Nat := 5000) : IO Http.Hub.Bridge := do
  return {
    payload_max := some payload_max_bytes
    publish := fun topic message => do
      let payload := HubFrame.encode { origin, topic, message }
      if payload.utf8ByteSize > payload_max_bytes then return false
      let work : Async Bool := do
        match ← observing (pool.withSession timeout_ms fun s =>
          s.exec (.statement { sql := "SELECT pg_notify($1, $2)", params := [some channel.name, some payload] })) with
        | .ok (.ok _) => return true
        | .ok (.error _) | .error _ => return false
      let run : IO Bool := do
        match ← IO.wait (← work.asTask) with
        | .ok ok => return ok
        | .error _ => return false
      match ← run.toBaseIO with
      | .ok ok => return ok
      | .error _ => return false
    listen := fun deliver onGap => do
      let connectedOnce ← IO.mkRef false
      let listener ← Listen.start {
        client
        channel
        heard := fun raw => do
          if let some frame := HubFrame.decode raw then
            if frame.origin != origin then deliver frame.topic frame.message
        listening := do
          let first ← connectedOnce.modifyGet fun seen => (!seen, true)
          unless first do onGap none
      }
      return do
        let stopIO : IO Unit := do discard <| IO.wait (← listener.stop.asTask)
        discard <| stopIO.toBaseIO
  }

end Lanes.Postgres.Hub
