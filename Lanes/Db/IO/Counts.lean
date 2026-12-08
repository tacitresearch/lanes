/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Db.CountsMetrics

/-! Shared per-core store call counters (`Db.Counts`), exposed on the server's metrics page. -/

public section

namespace Lanes.Db

/-- The counts of the stores it is given to, by kind of request: at most `kinds_max` kinds, and
`other` for the calls of every kind past them (`Tallies`). -/
structure Counts where
  private mk ::
  kinds_max : Nat
  private tallies : IO.Ref (Tallies kinds_max)
  /-- The tallies of each core of a server on loops (`part`). -/
  private parts : IO.Ref (Array (IO.Ref (Tallies kinds_max)))

def Counts.new (kinds_max : Nat := 32) : BaseIO Counts :=
  return { kinds_max, tallies := ← IO.mkRef {}, parts := ← IO.mkRef #[] }

/-- What one core counts in: tallies of its own, which only its thread writes. `read` adds the
tallies of every core. -/
def Counts.part (c : Counts) : BaseIO Counts := do
  let tallies ← IO.mkRef {}
  c.parts.modify (·.push tallies)
  return { c with tallies }

def Counts.count (c : Counts) (kind : String) (f : Tally → Tally) : BaseIO Unit :=
  c.tallies.modify (·.count kind f)

def Counts.read (c : Counts) : BaseIO (Tallies c.kinds_max) := do
  (← c.parts.get).foldlM (fun sum part => return sum.merge (← part.get)) (← c.tallies.get)

/-- The counts as metrics, for `OpsConfig.metrics`. -/
def Counts.metrics (c : Counts) : BaseIO (List Metrics.Family) :=
  return (← c.read).families

end Lanes.Db
