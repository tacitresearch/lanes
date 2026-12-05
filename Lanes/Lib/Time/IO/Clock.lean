/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Std.Time

/-!
System wall clock in IO: fails closed by throwing on clock read error or non-positive Unix
timestamp so security checks (token expiration, session lifetimes, OAuth tickets, SigV4) never fall
back to epoch `0`. `wallMsOrZero` is solely for non-security log timestamps.
-/

public section

namespace Lanes.Clock

/-- Validate a raw millisecond wall-clock reading, failing closed on error or a non-positive Unix
timestamp (≤ 0). -/
def checkWallMs : Except IO.Error Int → IO Nat
  | .ok ms =>
    if ms ≤ 0 then
      throw (IO.userError "clock: wall clock returned non-positive Unix timestamp")
    else
      return ms.toNat
  | .error e => throw e

/-- Milliseconds since the Unix epoch from the system wall clock; fails closed on error or
non-positive timestamp. -/
def wallMs : IO Nat := do
  let r ← Std.Time.Timestamp.now.toBaseIO
  checkWallMs (r.map fun t => t.toMillisecondsSinceUnixEpoch.toInt)

/-- Seconds since the Unix epoch from the system wall clock; fails closed on error. -/
def wallS : IO Nat := return (← wallMs) / 1000

/-- Best-effort milliseconds since the Unix epoch for non-security log timestamps; returns `0` if
the clock cannot be read so logging never aborts the caller. -/
def wallMsOrZero : BaseIO Nat := do
  match ← wallMs.toBaseIO with
  | .ok ms => return ms
  | .error _ => return 0

end Lanes.Clock
