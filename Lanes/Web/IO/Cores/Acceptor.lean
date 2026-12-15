/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Lib.Net.IO.Loop
public import Lanes.Web.Http.Accept
public import Lanes.Web.IO.Cores.Types

/-!
Connection acceptance for `Cores`:
- Single-listener `Acceptor` thread using `Acceptor.decide` and `Acceptor.settle` to balance
  connections across cores via non-blocking pipes (Linux, macOS, Windows/`wepoll`), with clamped
  `UInt32` wait timeouts and zero-leak cleanup on startup failure.
- Optional per-core `SO_REUSEPORT` listener setup on Linux/macOS (`openReusePortListeners`),
  gracefully falling back to the `Acceptor` thread on Windows (`wepoll`) or unsupported kernels.
-/

public section

namespace Lanes.Http

/-- The thread that accepts for `cores` cores. -/
structure Acceptor (cores : Nat) where
  loop : UInt32
  listener : UInt32
  connections_max : Nat
  tick_ms : Nat
  feeds : Vector Cores.Feed cores
  phase : IO.Ref Cores.Phase
  ops : Ops
  /-- When a failed accept was last logged. -/
  logged_ms : IO.Ref (Option Nat)
  log : Log.Logger := {}
  /-- Connections accepted in one wake, at most. -/
  accepts_max : Nat
  net : Loop.Ops := .real

namespace Acceptor

variable {cores : Nat}

private def unacceptedLog_ms : Nat := 10000

def accept (a : Acceptor cores) : BaseIO Accepted := do
  let socket ← a.net.accept a.listener
  return if socket == Loop.failed then .none
    else if socket == Loop.unaccepted then .failed
    else .socket socket

def enter (a : Acceptor cores) (socket : UInt32) : BaseIO Unit := do
  let held ← a.feeds.mapM (·.held)
  match decide a.connections_max held.toList with
  | .refuse =>
    a.ops.refused
    a.net.close socket
  | .hand core =>
    let feed := a.feeds[(core.cast (by simp) : Fin cores)]
    let dealt := offered (← feed.dealt.get)
    feed.dealt.set dealt
    let settled := settle dealt (← a.net.give feed.pipe socket)
    if settled.refuse then
      feed.dealt.set settled.dealt
      a.ops.refused
      a.net.close socket

/-- Accept what waits, at most `accepts_max` connections: whether more may wait. -/
def wake (a : Acceptor cores) : BaseIO Bool := do
  for _ in [0:a.accepts_max] do
    match next (← a.accept) with
    | .place socket => a.enter socket
    | .sleep => return false
    | .report =>
      a.ops.unaccepted
      let now_ms ← a.net.monoMsNow
      if logs unacceptedLog_ms (← a.logged_ms.get) now_ms then
        a.logged_ms.set (some now_ms)
        a.log.log .error "the system could not give the server a connection"
      return false
  return true

/-- Outcome of one `Acceptor.stepOnce` turn: either continue with the reusable event buffer and
whether more connections may wait (`more`), or stop and close the listener and feed pipes. -/
inductive Turn where
  | again (events : ByteArray) (more : Bool)
  | stop

/-- One iteration of the acceptor loop: wait, check stopping phase, and accept up to `accepts_max`
connections. -/
def stepOnce (a : Acceptor cores) (events : ByteArray) (more : Bool) : BaseIO Turn := do
  let events ← a.net.wait a.loop events (if more then 0 else clampUInt32 a.tick_ms)
  if (← a.phase.get) == .stopping then
    return .stop
  let more ← a.wake
  return .again events more

/-- Close the acceptor's listener, feed write ends, and loop. -/
def finish (a : Acceptor cores) : BaseIO Unit := do
  a.net.close a.listener
  for feed in a.feeds do a.net.close feed.pipe
  a.net.close a.loop

/-- Accept at each wake, at most `tick_ms` apart, until the server stops, which is looked at
before each wake's `accepts_max` connections. Then no connection is taken, and each core finds
the end of its feed behind what it was given. -/
def run (a : Acceptor cores) : BaseIO Unit := do
  let mut events := ByteArray.emptyWithCapacity 2048
  let mut more := false
  repeat
    match ← a.stepOnce events more with
    | .again ev m =>
      events := ev
      more := m
    | .stop => break
  a.finish

/-- Open `cores` listening sockets bound to the same `(ipv4, port)` with `SO_REUSEPORT` when
supported (Linux/macOS). Returns `none` on platforms without `SO_REUSEPORT` (e.g. Windows/`wepoll`),
cleaning up any partially opened listeners on error with zero leaks. -/
def openReusePortListeners (ipv4 : UInt32) (port : UInt16) (cores : Nat)
    (backlog : UInt32 := 1024) : IO (Option (UInt16 × Array UInt32)) := do
  if cores == 0 then return none
  if !(← Loop.supportsReusePort) then return none
  let first ← Loop.listenReusePort ipv4 port backlog
  if first == Loop.failed then return none
  let actualPort ← Loop.port first
  let mut listeners : Array UInt32 := #[first]
  for _ in [1:cores] do
    let fd ← Loop.listenReusePort ipv4 actualPort backlog
    if fd == Loop.failed then
      for opened in listeners do Loop.close opened
      return none
    listeners := listeners.push fd
  return some (actualPort, listeners)

end Acceptor

end Lanes.Http
