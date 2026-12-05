/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LanesTests.Axioms.Check
import LanesTests.Axioms.Core
import LanesTests.Axioms.Data
import LanesTests.Axioms.Db
import LanesTests.Axioms.Lib
import LanesTests.Axioms.Outside
import LanesTests.Axioms.Proof
import LanesTests.Axioms.Semantics
import LanesTests.Axioms.Services
import LanesTests.Axioms.Testing
import LanesTests.Axioms.Tests
import LanesTests.Axioms.Web

/-!
The axiom gate. Each headline theorem may depend only on Lean's three standard
axioms. If a `sorry` or a new axiom reaches one of them, its gate stops compiling. The gates are
built by `lake build`, not linked into the test executable.

A theorem's gate is in `LanesTests/Axioms/<Area>.lean`, for the directory under `Lanes/` of the
module that states it (`Lanes/Web/Http/Wire.lean` is `Web.lean`; `LanesTests/`, the fixtures included,
is `Tests.lean`), after the other gates of that module, under the line `-- <module>`.
-/
