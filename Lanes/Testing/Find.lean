/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Testing.Run
public import Lanes.Db.Txn

/-! What a counterexample to an invariant is: a state in which every clause holds, and one step after which a clause does not. -/

@[expose] public section

namespace Lanes.Find

structure Clause (S : Type) where
  name : String
  holds : S → Prop
  [dec : DecidablePred holds]

attribute [instance] Clause.dec

/-- The invariant the clauses are of. -/
def All {S : Type} (cs : List (Clause S)) (s : S) : Prop := ∀ c ∈ cs, c.holds s

instance {S : Type} (cs : List (Clause S)) : DecidablePred (All cs) :=
  fun s => inferInstanceAs (Decidable (∀ c ∈ cs, c.holds s))

/-- The names of the clauses that fail. -/
def broken {S : Type} (cs : List (Clause S)) (s : S) : List String :=
  (cs.filter fun c => decide ¬ c.holds s).map (·.name)

open Db in
/-- A database the clauses hold of, and a transaction of the handler that commits one they do
not hold of. -/
structure Counterexample {Q A : Type} (h : Handler Q A) (cs : List (Clause Db)) where
  before : Db
  ctx : Handler.Ctx h.ids
  request : Q
  answer : A
  after : Db
  holds : All cs before
  runs : (h.txnAt ctx request).run before = .ok (answer, after)
  breaks : ¬ All cs after

end Lanes.Find
