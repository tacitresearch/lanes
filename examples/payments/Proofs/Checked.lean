/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Proofs.Expiry
import Proofs.Service
import Tests.Expiry
import Tests.Service

/-! The theorems are of the runs `lake test` checks. The tests do not import the proofs, so the
proofs import the tests' setups and say so here. -/

namespace Shop.ServiceTests

open Lanes Lanes.Check Shop

/-- The theorem `Shop.charged_at_most_once` is of these runs: the requests are tasks of the
router's. -/
example (f : Faults) :
    (Service.model (app f)).toSpec.Invariant fun s =>
      ∀ order, (s.outside.slots.filter (·.request.order == order)).length ≤ 1 :=
  charged_at_most_once config front (fun ask => route_noCalls config settings _ ask.request)
    _ _ _ _ _ _ _ _

end Shop.ServiceTests

namespace Shop.ExpiryTests

open Lanes Shop Shop.Expiry

/-- The theorem `Shop.Expiry.charged_at_most_once` is of these runs, and of every other offer of
steps. -/
example (orders : List Int64) :
    (machine config.send skew_max (offer skew_max orders)).toSpec.Invariant fun s =>
      ∀ order, (payments s order).length ≤ 1 :=
  Expiry.charged_at_most_once config skew_max (by decide) _

end Shop.ExpiryTests
