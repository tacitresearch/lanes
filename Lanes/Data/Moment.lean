/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Data.Time

/-! Wall time and entropy given to a pure step by its environment. -/

@[expose] public section

namespace Lanes

/-- What the environment gives a step at its moment: the time and some entropy. The runtime
reads them, the checker and the simulator choose them, and a trace records them, so a step stays
a function of what it is given. -/
structure Moment where
  /-- Wall time, in milliseconds since the Unix epoch, as the runtime read it. -/
  now_ms : Nat := 0
  /-- 64 bits of non-cryptographic entropy for jitter or sampling: recorded in traces and never
  for keys, tokens, nonces, or uniqueness, since the environment may give any seed, two equal
  ones included. Cryptographic secrets come from `Crypto.randomBytes`. -/
  seed : UInt64 := 0
  deriving DecidableEq, Repr, Hashable, Inhabited

/-- Wall time as a typed `Instant`. -/
def Moment.instant (m : Moment) : Instant := Instant.ofNatMs m.now_ms

@[simp] theorem Moment.instant_ms (m : Moment) : m.instant.ms = Int64.ofNat m.now_ms := rfl

end Lanes
