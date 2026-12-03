/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Std.Async
public import Lanes.Lib.Net.Ip

/-! # Shared host/DNS resolution and promise-await helpers for network clients -/

public section

namespace Lanes.Net

open Std Std.Async

/-- Convert a parsed IP address and port into a `Std.Net.SocketAddress`. -/
def socketAddress (a : Ip.Addr) (port : UInt16) : Option Std.Net.SocketAddress :=
  match a with
  | .v4 n =>
    match Digits.split 256 4 n.val with
    | [a, b, c, d] => some (.v4 ⟨.ofParts a.toUInt8 b.toUInt8 c.toUInt8 d.toUInt8, port⟩)
    | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ => none
  | .v6 n =>
    match (Digits.split 65536 8 n.val).map Nat.toUInt16 with
    | [a, b, c, d, e, f, g, h] => some (.v6 ⟨.ofParts a b c d e f g h, port⟩)
    | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _] | [_, _, _, _, _, _]
      | [_, _, _, _, _, _, _] | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ => none

/-- Resolve `host` at each call, parsing IP literals and `localhost` locally and preferring IPv4
over IPv6 from DNS (`Address.preferred`). -/
def resolve (host : String) (port : UInt16) : Async (Option Std.Net.SocketAddress) := do
  match Address.of host with
  | .ip a => return socketAddress a port
  | .name name =>
    let found ← DNS.getAddrInfo name ""
    return (Address.preferred (· matches .v4 _) found.toList).map fun
      | .v4 addr => .v4 ⟨addr, port⟩
      | .v6 addr => .v6 ⟨addr, port⟩

/-- Resolve `host` to raw 4-byte IPv4 or 16-byte IPv6 address bytes for non-blocking loop dials. -/
def resolveBytes (name : String) : BaseIO (Option ByteArray) := do
  match ← (DNS.getAddrInfo name "").asTask.toBaseIO with
  | .error _ => return none
  | .ok task =>
    match ← IO.wait task with
    | .error _ => return none
    | .ok found =>
      return (Address.preferred (· matches .v4 _) found.toList).map fun
        | .v4 a => ⟨a.octets.toArray⟩
        | .v6 a => ⟨a.segments.toArray.foldl (fun (b : Array UInt8) (s : UInt16) =>
            (b.push (s >>> 8).toUInt8).push s.toUInt8) #[]⟩

/-- Await a promise's value without allocating an async task when it is already resolved. -/
def resolved {α : Type} (p : IO.Promise α) : Async (Option α) := do
  if ← p.isResolved then return p.result?.get
  Async.ofAsyncTask (p.result?.map (sync := true) .ok)

end Lanes.Net
