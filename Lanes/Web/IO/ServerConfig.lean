/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Std.Async
public import Lanes.Web.Http.Gate
public import Lanes.Web.Http.Conn
public import Lanes.Web.IO.Ops
public import Lanes.Runtime.IO.Signal

/-! A server's configuration, and the reload of its certificate at SIGHUP. -/

public section

namespace Lanes.Http

open Std Std.Async

/-- The server's certificate and key, PEM files read at the start and at each reload. -/
structure TlsConfig where
  /-- The certificate chain: the server's certificate, then the intermediates. -/
  cert : System.FilePath
  /-- The private key of the certificate, unencrypted. -/
  key : System.FilePath

/-- Every limit is explicit. -/
structure ServerConfig where
  /-- The IPv4 address to bind. -/
  host : String := "127.0.0.1"
  /-- `0` picks a free port. -/
  port : UInt16 := 8080
  /-- Larger request bodies are refused with `413`. -/
  maxBodyBytes : Nat := 1048576
  /-- The other limits of a request; its `body_max` is `maxBodyBytes`. -/
  limits : Request.Limits := {}
  /-- Requests read from one connection whose responses are not yet written. -/
  inflight_max : Nat := 16
  /-- Connections open at once. One more is closed as soon as it is accepted. -/
  connections_max : Nat := 1024
  /-- Calls of work in IO, a request's `arrive` among them, that wait or run at once; one more is
  refused (a request answered `503` before its work begins). -/
  offload_max : Nat := 64
  /-- Work in IO a request needs before it enters, run off its core's thread as a call within
  `offload_max`: it answers the request, or gives the request that enters. -/
  arrive : Option (Request → IO (Except Response Request)) := none
  /-- The requests `arrive` is run for; the rest enter at once. -/
  arrives : Request → Bool := fun _ => true
  /-- The threads that run the calls' work, shared by the cores; `0` (default) scales lazily on
  demand up to `max 4 cores` so blocking auth/HTTP work never head-of-line stalls cheap work
  while idle threads do not contend on the queue (`JobQueue`). -/
  offloadThreads : Nat := 0
  /-- How long a connection with nothing in flight is kept open for the next request.
  Default 65 s sits above AWS ALB / Cloudflare 60 s keep-alive to prevent half-closed races. -/
  idle_ms : Nat := 65000
  head_ms : Nat := 10000
  body_ms : Nat := 30000
  /-- Which requests stream, by their head (`Conn.Config.streams`): the body is handed to the
  system in pieces, and the answer may open a response whose parts the system gives one at a
  time. -/
  streams : Option (Request → Bool) := none
  /-- Legacy pull hook taking a tagged `Request` (kept for existing tests). Prefer `onPull`. -/
  pulled : Option (Request → BaseIO (Option Response)) := none
  /-- Typed pull hook `(head, headId, index, after) → Option Response` without colon-header encoding. -/
  onPull : Option (Request → Nat → Nat → Option String → BaseIO (Option Response)) := none
  /-- Called immediately when a streamed response closes or its client disconnects (`headId`). -/
  onStreamClose : Option (Nat → BaseIO Unit) := none
  piece_max : Nat := 65536
  streamBody_max : Nat := 1099511627776
  part_max : Nat := 1048576
  poll_ms : Nat := 1000
  heartbeat_ms : Nat := 15000
  /-- A response that the client has not taken in this long ends the connection. -/
  write_ms : Nat := 30000
  /-- How long what the client still sends is read and dropped before the socket is closed, so
  that the client reads the last response rather than a reset. -/
  linger_ms : Nat := 2000
  /-- How often deadlines are looked at: a connection is told one has passed up to this late. -/
  tick_ms : Nat := 25
  /-- The server's threads (`Lanes/Web/IO/Cores.lean`), each on a CPU of its own
  with the connections the acceptor gave it. `0`: as many as the CPUs the process may use
  (`Cores.count`). -/
  cores : Nat := 0
  /-- The gate's bounds. On high-core machines, each core receives at least
  `min gate.maxPending gateMinPerCore` slots so dividing `1024 / 64` does not starve cores. -/
  gate : GateConfig := {}
  /-- Minimum per-core gate slots (capped by `gate.maxPending`) on high-core machines. -/
  gateMinPerCore : Nat := 64
  /-- Use per-core `SO_REUSEPORT` listening sockets when supported (Linux/macOS); gracefully
  falls back to the single-listener `Acceptor` thread on Windows (`wepoll`). -/
  reusePort : Bool := false
  /-- Bounded non-blocking access-log ring buffer capacity flushed by a background thread so slow
  stdout/stderr never stalls event-loop cores. -/
  logRing_max : Nat := 4096
  /-- Metrics, health and the access log, answered and written by the server: all off by
  default (`Lanes/Web/IO/Ops.lean`). -/
  ops : OpsConfig := {}
  /-- Serve TLS with this certificate and key; with none, connections are in the clear. -/
  tls : Option TlsConfig := none

/-- Per-core gate `maxPending` budget: divides `maxPending` across `cores` with a floor of
`gateMinPerCore` (never exceeding `maxPending` itself, and at least 1 when `maxPending > 0`). -/
def ServerConfig.perCoreMaxPending (config : ServerConfig) (cores : Nat) : Nat :=
  if config.gate.maxPending == 0 then 0
  else min config.gate.maxPending (max (max 1 config.gateMinPerCore) (config.gate.maxPending / max 1 cores))

def ServerConfig.conn (config : ServerConfig) (upgrades : Option (Request → Bool)) :
    Conn.Config where
  limits := { config.limits with body_max := config.maxBodyBytes }
  inflight_max := config.inflight_max
  idle_ms := config.idle_ms
  head_ms := config.head_ms
  body_ms := config.body_ms
  streams := config.streams
  piece_max := config.piece_max
  streamBody_max := config.streamBody_max
  part_max := config.part_max
  poll_ms := config.poll_ms
  heartbeat_ms := config.heartbeat_ms
  upgrades

/-- Clamp `n` to the maximum `UInt32` value (`0xffffffff`) instead of wrapping modulo 2^32. -/
def clampUInt32 (n : Nat) : UInt32 :=
  (min n 0xffffffff).toUInt32

/-- Wait for SIGHUP, from `next` on, and `reload` at each, until `hup` is stopped. A reload that
fails is said on stderr, with OpenSSL's reason, and changes nothing. -/
private def reloadOnHangup (reload : IO Unit) (hup : Signal.Waiter) (next : AsyncTask Int) :
    Async Unit := do
  let mut next := next
  repeat
    let waited : Except IO.Error Int ← await (next : Task (Except IO.Error Int))
    match waited with
    | .error _ => break
    | .ok _ =>
      match ← reload.toBaseIO with
      | .ok () => pure ()
      | .error e => IO.eprintln s!"lanes: the TLS certificate and key were not reloaded: {e}"
      next ← hup.wait

/-- `act`, with `reload`, if there is one, run at each SIGHUP meanwhile. -/
def onHangup (reload : Option (IO Unit)) (act : Async Unit) : Async Unit := do
  if System.Platform.isWindows then act
  else
    let some reload := reload | act
    let hup ← Signal.Waiter.mk .sighup true
    let first ← hup.wait
    background (reloadOnHangup reload hup first)
    try act
    finally hup.stop

end Lanes.Http
