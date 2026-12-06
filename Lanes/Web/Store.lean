/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Db.Counts
public import Lanes.Lib.Metrics

/-! A store's call tallies formatted as Prometheus/OpenMetrics families. -/

@[expose] public section

namespace Lanes.Db.Tallies

variable {kinds_max : Nat}

/-- The counts as metrics, each sample labelled with its kind. -/
def families (t : Tallies kinds_max) : List Metrics.Family :=
  let byKind := fun (count : Tally → Nat) =>
    Metrics.Series.counter (t.all.map fun (kind, c) => ([("kind", kind)], count c))
  [ { name := "lanes_store_calls_total", help := "Calls of the store begun, by kind of request."
      series := byKind (·.calls) },
    { name := "lanes_store_attempts_total"
      help := "Attempts of those calls ended, each a transaction of its own."
      series := byKind (·.attempts) },
    { name := "lanes_store_conflicts_total"
      help := "Attempts rolled back by a serialization failure, a deadlock or a unique violation."
      series := byKind (·.conflicts) },
    { name := "lanes_store_calls_ended_total"
      help := "Calls ended, by outcome: committed; conflict or unavailable, failed at attempts_max; \
        aborted by its transaction; error, a statement refused; unknown, the COMMIT lost."
      series := .counter (t.all.flatMap fun (kind, c) =>
        c.outcomes.map fun (outcome, n) => ([("kind", kind), ("outcome", outcome)], n)) } ]

end Lanes.Db.Tallies
