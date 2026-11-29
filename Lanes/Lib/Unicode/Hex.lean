/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/-! The hex of the generated Unicode tables: digits and `A` to `F`, as the Unicode Character
Database writes a code point. -/

@[expose] public section

namespace Lanes.Unicode

def hexNat (s : String) : Nat :=
  s.foldl (fun n c => n * 16 + if c ≤ '9' then c.toNat - '0'.toNat else c.toNat - 'A'.toNat + 10) 0

end Lanes.Unicode
