/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LanesTests.FindFixture

/-! A counterexample written by hand: a vote added twice leaves a story whose score is not the number of its votes. -/

namespace LanesTests.Find

open Lanes Lanes.Db Lanes.Find

def counted : Counterexample (handler { voteTwice := true }) [Linked, Counted] where
  before := { tables := [("stories", [[.int 0, .int 1]]), ("votes", [[.int 0, .text "a"]])] }
  ctx := {}
  request := .vote 0 "a"
  answer := .done
  after := { tables := [("stories", [[.int 0, .int 2]]), ("votes", [[.int 0, .text "a"]])] }
  holds := by decide +kernel
  runs := by
    set_option maxRecDepth 100000 in
    exact Eq.refl _
  breaks := by decide +kernel

end LanesTests.Find
