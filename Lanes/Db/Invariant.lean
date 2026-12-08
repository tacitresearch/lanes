/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/-! An invariant written once: a decidable `Prop` named by its one sentence, from which the model checker's `always` property (`Db.Invariant.always`) and the counterexample search's clause are made. -/

@[expose] public section

namespace Lanes.Db

/-- What every state should satisfy, named by the sentence that says it. -/
structure Invariant (S : Type) where
  name : String
  holds : S → Prop
  [dec : DecidablePred holds]

attribute [instance] Invariant.dec

end Lanes.Db
