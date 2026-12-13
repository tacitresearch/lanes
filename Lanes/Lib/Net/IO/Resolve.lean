/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Std.Async
public import Lanes.Lib.Net.Ip
public import Lanes.Lib.Net.IO.Deadline

/-! # Shared host/DNS resolution and promise-await helpers for network clients -/

public section

namespace Lanes.Net

open Std Std.Async

/-- Convert a parsed IP address and port into a `Std.Net.SocketAddress`. -/
def socketAddress (a : Ip.Addr) (port : UInt16) : Option Std.Net.SocketAddress :=
  some (a.toSocketAddress port)

/-- The addresses of a name, from the system's resolver. -/
def lookup (name : String) : Async (Array Std.Net.IPAddr) :=
  DNS.getAddrInfo name ""

/-- Resolve `host` at each call, parsing IP literals and `localhost` locally and preferring IPv4
over IPv6 from DNS (`Address.preferred`). -/
def resolve (host : String) (port : UInt16)
    (lookup : String → Async (Array Std.Net.IPAddr) := Net.lookup) :
    Async (Option Std.Net.SocketAddress) := do
  match Address.of host with
  | .ip a => return some (a.toSocketAddress port)
  | .name name =>
    let found ← lookup name
    return (Address.preferred (· matches .v4 _) found.toList).map fun
      | .v4 addr => .v4 ⟨addr, port⟩
      | .v6 addr => .v6 ⟨addr, port⟩

/-- `resolve`, given up on after `timeout_ms`: `none` when the time ran out. Closing a socket
does not end a lookup, so a call with a deadline resolves through this. The system's lookup is
not cancelled: it ends on the resolver's thread, and nothing waits for it. -/
def resolveWithin (timeout_ms : Nat) (host : String) (port : UInt16)
    (lookup : String → Async (Array Std.Net.IPAddr) := Net.lookup) :
    Async (Option (Option Std.Net.SocketAddress)) :=
  Lanes.Async.within timeout_ms (resolve host port lookup)

/-- Resolve `host` to raw 4-byte IPv4 or 16-byte IPv6 address bytes for non-blocking loop dials. -/
def resolveBytes (name : String) : BaseIO (Option ByteArray) := do
  match ← (DNS.getAddrInfo name "").asTask.toBaseIO with
  | .error _ => return none
  | .ok task =>
    match ← IO.wait task with
    | .error _ => return none
    | .ok found =>
      return (Address.preferred (· matches .v4 _) found.toList).map fun a =>
        (Ip.Addr.ofStd a).toBytes

/-- Await a promise's value without allocating an async task when it is already resolved. -/
def resolved {α : Type} (p : IO.Promise α) : Async (Option α) := do
  if ← p.isResolved then return p.result?.get
  Async.ofAsyncTask (p.result?.map (sync := true) .ok)

end Lanes.Net
