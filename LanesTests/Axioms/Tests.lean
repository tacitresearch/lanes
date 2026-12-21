/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lanes.Proof.Gate
import LanesTests.Migration
import LanesTests.Oracle.Url
import LanesTests.Progress

/-! The axiom gate (see `LanesTests/Axioms.lean`) for the theorems of `LanesTests/`, the fixtures included. -/

-- LanesTests.Migration
lanes_gate [LanesTests.Migration.addStars_keeps]

-- LanesTests.Oracle.Url
lanes_gate [LanesTests.Oracle.Url.resolve_examples]

-- LanesTests.Progress
lanes_gate [LanesTests.Progress.indexed, LanesTests.Progress.event,
            LanesTests.Progress.poll, LanesTests.Progress.cut,
            LanesTests.Progress.stream, LanesTests.Progress.subscription,
            LanesTests.Progress.matched]
