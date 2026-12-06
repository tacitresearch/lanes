/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LanesTests.FindFixture

/-! A typed `DbM` counterexample written by hand: a vote counted twice breaks `Counted`. -/

namespace LanesTests.Find

open Lanes Lanes.Db Lanes.Find

def counted : Find.Typed.Counterexample (handler { voteTwice := true }) [Linked, Counted] where
  before :=
    { stories := TableMap.empty.upsert 0 { id := 0, score := 1 }
      votes := TableMap.empty.upsert (0, "a") { story := 0, voter := "a" } }
  moment := {}
  ids := [0]
  request := .vote 0 "a"
  answer := .done
  after :=
    { stories := TableMap.empty.upsert 0 { id := 0, score := 2 }
      votes := TableMap.empty.upsert (0, "a") { story := 0, voter := "a" } }
  nextId := 0
  holds := by decide +kernel
  runs := by
    set_option maxRecDepth 100000 in
    exact Eq.refl _
  breaks := by decide +kernel

end LanesTests.Find
