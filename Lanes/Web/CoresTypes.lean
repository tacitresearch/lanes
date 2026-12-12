/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Std.Async
public import Lanes.Web.Http.Gate
public import Lanes.Web.Http.WebSocketSession
public import Lanes.Web.ServerConfig
public import Lanes.Db.Backend

/-! Pure HTTP server/core interface types (`Running`, generational `ConnHandle`, `Place`,
`Served`) and re-exports of the HTTP-free per-core backend types (`Driver`,
`Backend`, `idSpan`, `coreOf`). -/

@[expose] public section

namespace Lanes.Http

open Lanes.Db Lanes.Runtime

/-- A server that is running on loops. -/
structure Running where
  private mk ::
  private listening : UInt16
  /-- Its cores, a loop each. -/
  cores : Nat
  /-- Readiness answers `503` from now on, while the server goes on serving. -/
  drain : BaseIO Unit
  /-- All in-flight work: waiting gate requests, offloaded jobs, and open streams. -/
  inFlight : BaseIO Nat
  /-- The connections each core holds, as the acceptor counts them. -/
  connections : BaseIO (Array Nat)
  /-- The calls of `ServerConfig.offload_max` taken and not yet given back. -/
  offloading : BaseIO Nat
  /-- Stop accepting connections; requests in flight are answered `503`. Returns once every
  connection has written what it owes and closed. -/
  stop : Std.Async.Async Unit
  /-- Returns when the server has shut down, and throws if it ended on an error. -/
  wait : Std.Async.Async Unit
  /-- Read the certificate and key of `ServerConfig.tls` again, for connections accepted from now
  on. On an error, which is OpenSSL's reason, the identity is left as it was. -/
  reloadTls : IO Unit
  private awaitStop : Nat → IO Unit → Std.Async.Async Unit

namespace Running

/-- Internal constructor for `Lanes.Http.serve`. -/
@[no_expose] def mkRunning (listening : UInt16) (cores : Nat) (drain : BaseIO Unit) (inFlight : BaseIO Nat)
    (connections : BaseIO (Array Nat)) (offloading : BaseIO Nat) (stop : Std.Async.Async Unit)
    (wait : Std.Async.Async Unit) (reloadTls : IO Unit)
    (awaitStop : Nat → IO Unit → Std.Async.Async Unit) : Running :=
  { listening, cores, drain, inFlight, connections, offloading, stop, wait, reloadTls, awaitStop }

/-- The port the server listens on: the one picked when `ServerConfig.port` is `0`. -/
@[no_expose] def port (r : Running) : UInt16 := r.listening

/-- Wait as `wait` does, and on SIGTERM or SIGINT stop without dropping the requests in flight,
as `Http.Shutdown.step` decides. `listening` runs once the signals are caught. -/
@[no_expose] def stopOnSignal (r : Running) (drain_ms : Nat) (listening : IO Unit := pure ()) :
    Std.Async.Async Unit :=
  r.awaitStop drain_ms listening

/-- The same server, which runs `after` once it has stopped. -/
@[no_expose] def alsoStop (r : Running) (after : BaseIO Unit) : Running :=
  { r with stop := do r.stop; after, awaitStop := fun n l => do r.awaitStop n l; after }

end Running

namespace Cores

/-- Lifecycle phase of the server loops, shared across the acceptor, cores, and offload workers. -/
inductive Phase where
  | serving
  | stopping
  deriving DecidableEq, Repr

/-- Generational handle for an accepted connection: pairs an OS socket FD with a monotonic
generation counter so stale events after FD reuse never hit a freshly accepted socket. -/
structure ConnHandle where
  socket : UInt32
  gen : Nat
  deriving DecidableEq, Repr, Hashable

/-- What whatever stands behind a core's gate is given of the core. -/
structure Place where
  index : Nat
  cores : Nat
  watch : UInt32 → BaseIO Bool
  close : UInt32 → BaseIO Unit
  /-- An answer to a request waiting at this core's gate, given it after what the core is doing. -/
  answer : ReqId × Response → BaseIO Unit
  /-- Wake a streamed response (`headId`) immediately so it pulls newly ready SSE events (#647). -/
  wakeStream : ReqId → BaseIO Unit := fun _ => pure ()
  /-- Configure WebSocket session limits for an upcoming 101 upgrade on `id`. -/
  wsConfigure : ReqId → WebSocket.Session.Config → BaseIO Unit := fun _ _ => pure ()
  /-- Push a WebSocket frame or close onto an upgraded socket owned by this core. -/
  wsPush : ReqId → WebSocket.Session.Push → BaseIO Unit := fun _ _ => pure ()
  /-- Answer a delivered WebSocket frame or close notification on this core. -/
  wsAnswer : ReqId → Nat → WebSocket.Session.Verdict → BaseIO Unit := fun _ _ _ => pure ()
  now_ms : BaseIO Nat
  wall_ms : BaseIO Nat
  /-- Run work off the core's thread, told on it what became of it; the action returned cancels it. -/
  offloadCancellable : IO Unit → (Offload.Outcome Unit → BaseIO Unit) → BaseIO (BaseIO Unit)

/-- Project an HTTP core's `Place` to the HTTP-free `Runtime.LoopPlace` used by store backends. -/
def Place.toLoopPlace (p : Place) : LoopPlace where
  index := p.index
  cores := p.cores
  watch := p.watch
  close := p.close
  now_ms := p.now_ms
  wall_ms := p.wall_ms
  offloadCancellable := p.offloadCancellable

/-- What a core serves behind its gate, made on the core's thread and used by no other: the
requests the gate admits, the pulls and ends of the streams their answers open, and the store's
sockets and timers. -/
structure Served where
  /-- A request the gate admitted under its id; its answer is given through `Place.answer`. -/
  enter : ReqId → Request → BaseIO Unit
  /-- The answer to pull `index` of the stream the answer to `id` opened. -/
  pull : (id : ReqId) → (head : Request) → (index : Nat) → (after : Option String) → BaseIO Stream.Part
  /-- No connection writes the stream of `id` any more. -/
  closed : ReqId → BaseIO Unit
  /-- The gate answered `id` itself, for taking too long or for stopping (`#323`). -/
  cancel : ReqId → BaseIO Unit
  /-- The upgraded WebSocket socket for `id` is now attached and ready to accept `wsPush`. -/
  wsAttached : ReqId → BaseIO Unit := fun _ => pure ()
  /-- Deliver an incoming WebSocket message or close notification to the handler for `id`. -/
  wsDeliver : ReqId → Nat → WebSocket.Session.Incoming → BaseIO Unit := fun _ _ _ => pure ()
  /-- The upgraded WebSocket socket for `id` has closed. -/
  wsClosed : ReqId → BaseIO Unit := fun _ => pure ()
  ready : UInt32 → UInt64 → BaseIO Unit
  tick : BaseIO Unit
  /-- When it next has work, on the monotonic clock. -/
  wakeAt : BaseIO (Option Nat)
  stop : BaseIO Unit

export Lanes.Db (Driver Backend)
export Lanes.Runtime (idSpan coreOf)

end Cores

end Lanes.Http
