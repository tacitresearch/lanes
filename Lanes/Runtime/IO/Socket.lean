/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Lib.Net.IO.Loop

/-! Non-blocking buffered socket write helpers (`push` and `flush`) shared by HTTP cores and database engines. -/

public section

namespace Lanes.Runtime.Socket

/-- Write `bytes` after what waits. What the socket does not take waits; `none` if it is broken. -/
def push (socket : UInt32) (out : ByteArray) (sent : Nat) (bytes : ByteArray)
    (writeFn : UInt32 → ByteArray → USize → BaseIO UInt64 := Loop.write) :
    BaseIO (Option (ByteArray × Nat)) := do
  if sent < out.size then
    if sent > 0 && sent * 2 ≥ out.size then
      return some (out.extract sent out.size ++ bytes, 0)
    return some (out ++ bytes, sent)
  let n ← writeFn socket bytes 0
  if n == Loop.broken then return none
  return if n.toNat == bytes.size then some (.empty, 0) else some (bytes, n.toNat)

/-- Flush buffered outgoing bytes on a non-blocking socket; `none` if it is broken. -/
def flush (socket : UInt32) (out : ByteArray) (sent : Nat)
    (writeFn : UInt32 → ByteArray → USize → BaseIO UInt64 := Loop.write) :
    BaseIO (Option (ByteArray × Nat)) := do
  if out.size ≤ sent then return some (.empty, 0)
  let n ← writeFn socket out sent.toUSize
  if n == Loop.broken then return none
  let sent := sent + n.toNat
  if sent ≥ out.size then return some (.empty, 0)
  if sent * 2 ≥ out.size then return some (out.extract sent out.size, 0)
  return some (out, sent)

end Lanes.Runtime.Socket
