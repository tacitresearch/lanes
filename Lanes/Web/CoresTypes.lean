/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Std.Async
public import Lanes.Web.Http.Gate
public import Lanes.Web.Http.Offload
public import Lanes.Web.Http.Upgrade
public import Lanes.Web.ServerConfig
public import Lanes.Data.Moment
public import Lanes.Db.Store
public import Lanes.Db.Version

/-! Pure server/core interface types shared across event loops, store drivers, routers, and
WebSockets: `Running`, generational `ConnHandle`, `Seat`, `Driver`, `Backend`, `Place`,
`Dispatch`, `Behind`, and request-id core partitioning (`idSpan`, `coreOf`). -/

@[expose] public section

namespace Lanes.Http

open Lanes.Db

/-- A server that is running on loops. -/
structure Running where
  private mk ::
  private listening : UInt16
  /-- Its cores, a loop each. -/
  cores : Nat
  /-- Why its store's calls run on offload threads (`Http.Cores.offloaded`), if they do. -/
  offloaded : Option String := none
  /-- Readiness answers `503` from now on, while the server goes on serving. -/
  drain : BaseIO Unit
  /-- All in-flight work: waiting gate requests, offloaded jobs, and open WebSocket/SSE streams. -/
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

/-- Internal constructor for `Lanes.Http.serveDispatch`. -/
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

/-- The same server, its store's calls run on offload threads for `why`. -/
@[no_expose] def offloadedFor (r : Running) (why : String) : Running := { r with offloaded := some why }

end Running

namespace Cores

/-- Generational handle for an accepted connection: pairs an OS socket FD with a monotonic
generation counter so stale events after FD reuse never hit a freshly accepted socket. -/
structure ConnHandle where
  socket : UInt32
  gen : Nat
  deriving DecidableEq, Repr, Hashable

/-- What a store is given of the core it runs on. -/
structure Seat (A : Type) where
  index : Nat
  cores : Nat
  /-- From now on the core tells the store, through `Driver.ready`, when `socket` is readable or
  writable. `false` if the loop did not take it. -/
  watch : UInt32 → BaseIO Bool
  /-- The core forgets `socket` and closes it. -/
  close : UInt32 → BaseIO Unit
  /-- A call's reply, which the core gives the gate after what it is doing. -/
  reply : Reply A → BaseIO Unit
  /-- A live query's reply (`Driver.watch`), with the version it read at and the spans it read. -/
  watched : Reply (A × Db.Version × List Db.Span) → BaseIO Unit
  /-- The monotonic clock and the wall clock, as the core read them before this turn. -/
  now_ms : BaseIO Nat
  wall_ms : BaseIO Nat
  /-- Run work off the core's thread, told on it what became of it (`Core.offload`). -/
  offload : IO Unit → (Offload.Told Unit → BaseIO Unit) → BaseIO Unit
  /-- Run cancellable work off the core's thread, returning a cancel action (#323). -/
  offloadCancellable : IO Unit → (Offload.Told Unit → BaseIO Unit) → BaseIO (BaseIO Unit) :=
    fun work tell => do offload work tell; return pure ()

/-- A store one core runs calls on. It is made on the core's thread and used by no other. -/
structure Driver (Q : Type) where
  /-- Start a call. Its reply is given to `Seat.reply`, now or later. -/
  call : Call Q → BaseIO Unit
  /-- Start a live query (`Program.live`). Its reply is given to `Seat.watched`, now or later.
  `none`: the store serves no live route. -/
  watch : Option (Call Q → BaseIO Unit) := none
  /-- Cancel an in-flight call or watch (e.g. when Gate expires a request with `504`, #323). -/
  cancel : ReqId → BaseIO Unit := fun _ => pure ()
  /-- A socket the store had the core watch is readable (1) or writable (2). -/
  ready : UInt32 → UInt64 → BaseIO Unit
  /-- Called at each tick of the core. -/
  tick : BaseIO Unit
  /-- When the store next has something to do without a socket being ready, if it knows. -/
  wakeAt : BaseIO (Option Nat)
  /-- The server stops: the store lets go of what it holds. -/
  stop : BaseIO Unit

/-- How each core gets its store: called on the core's thread. -/
abbrev Backend (Q A : Type) := Seat A → IO (Driver Q)

/-- What whatever stands behind a core's gate is given of the core. -/
structure Place where
  index : Nat
  cores : Nat
  watch : UInt32 → BaseIO Bool
  close : UInt32 → BaseIO Unit
  /-- An answer to a request waiting at this core's gate, given it after what the core is doing. -/
  answer : ReqId × Response → BaseIO Unit
  /-- Deliver a typed push directly to an upgraded protocol (`id`) without colon-header encoding. -/
  push : ReqId → Upgrade.Push → BaseIO Unit := fun _ _ => pure ()
  /-- Wake a streamed response (`headId`) immediately so it pulls newly ready SSE events (#647). -/
  wakeStream : ReqId → BaseIO Unit := fun _ => pure ()
  /-- An answer to `id` that did not reach this core: a connection that switched protocols under
  `id` is broken, and a request is answered at its deadline. -/
  lost : ReqId → BaseIO Unit
  now_ms : BaseIO Nat
  wall_ms : BaseIO Nat
  offload : IO Unit → (Offload.Told Unit → BaseIO Unit) → BaseIO Unit
  offloadCancellable : IO Unit → (Offload.Told Unit → BaseIO Unit) → BaseIO (BaseIO Unit) :=
    fun work tell => do offload work tell; return pure ()

/-- Derive a store `Seat A` directly from a core `Place`, eliminating `Place`/`Seat` boilerplate. -/
def Place.toSeat {A : Type} (place : Place)
    (reply : Reply A → BaseIO Unit)
    (watched : Reply (A × Db.Version × List Db.Span) → BaseIO Unit := fun _ => pure ()) :
    Seat A where
  index := place.index
  cores := place.cores
  watch := place.watch
  close := place.close
  reply
  watched
  now_ms := place.now_ms
  wall_ms := place.wall_ms
  offload := place.offload
  offloadCancellable := place.offloadCancellable

/-- How an HTTP request enters a core's gate: optional pre-processing and decoding to either an
immediate response (`.error`) or a typed request value (`.ok`). -/
structure Dispatch (α : Type) where
  prepare : Request → Request := id
  decode : ReqId → Request → Except Response α

/-- What stands behind a core's single gate: a store driver, router, effect router, or WebSocket
handler. Made on the core's thread and used by no other. -/
structure Behind (α : Type) where
  /-- An input the gate admitted. `false`: it was refused, and its request is answered `503`. -/
  forward : α → BaseIO Bool
  /-- Typed message delivered from an upgraded protocol (`headId`) without colon-header encoding;
  the handler calls `reply` with the acknowledgement (`.taken` or error response). -/
  onUpgrade : ReqId → Upgrade.Incoming → (Response → BaseIO Unit) → BaseIO Unit :=
    fun _ _ reply => reply (.text "no upgrade handler\n" 400)
  ready : UInt32 → UInt64 → BaseIO Unit
  /-- Work of its own, at each turn of the loop: `true` while some is left. -/
  turn : BaseIO Bool
  tick : BaseIO Unit
  /-- When it next has work, on the monotonic clock. -/
  wakeAt : BaseIO (Option Nat)
  stop : BaseIO Unit
  /-- Cancel an in-flight request (`id`) when the gate times out (`504`) or stops (`#323`). -/
  cancel : ReqId → BaseIO Unit := fun _ => pure ()

/-- Per-core non-blocking store driver for `Effect.EffectRouter Q Cmd Ext E`.
Made on the core's thread and used by no other. DB `.query`, `.liveQuery`, and `.txn` steps run
directly on the core's event loop with zero blocking offload hop; `cancel` aborts queued or
in-flight calls (firing PostgreSQL `CancelRequest` on Gate `504`). -/
structure EffectDriver (Q : Type → Type u) (Cmd : Type → Type v) (E : Type := String) :
    Type (max 1 u v) where
  query : {β : Type} → ReqId → Moment → Q β → (Db.Outcome E β → BaseIO Unit) → BaseIO Unit
  watchQuery : Option ({β : Type} → ReqId → Moment → Q β →
    (Db.Outcome E (β × Db.Version × List Db.Span) → BaseIO Unit) → BaseIO Unit) := none
  txn : {R : Type} → ReqId → Moment → Cmd R → (Db.Outcome E R → BaseIO Unit) → BaseIO Unit
  cancel : ReqId → BaseIO Unit := fun _ => pure ()
  ready : UInt32 → UInt64 → BaseIO Unit := fun _ _ => pure ()
  tick : BaseIO Unit := pure ()
  wakeAt : BaseIO (Option Nat) := pure none
  stop : BaseIO Unit := pure ()

/-- Per-core factory attaching an `EffectDriver` directly to an HTTP core's `Place`.
`State` lives in `Type 0` so `openCore` runs in `IO` even when `Q` or `Cmd` lives in `Type 1`
(such as `Db.QueryM` and `Db.TxnM`). -/
structure EffectBackend (Q : Type → Type u) (Cmd : Type → Type v) (E : Type := String) :
    Type (max 1 u v) where
  State : Type
  openCore : Place → IO State
  driver : State → EffectDriver Q Cmd E

/-- The id the requests of core `index` start from: a request's core is its id's quotient by
it (`coreOf`). -/
def idSpan : Nat := 2 ^ 48

def coreOf (id : ReqId) : Nat := id / idSpan

end Cores

end Lanes.Http
