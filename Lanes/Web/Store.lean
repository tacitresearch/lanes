/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Db.Store
public import Lanes.Lib.Metrics
public import Lanes.Web.IO.Cores

/-! The interface of a store to a server. -/

@[expose] public section

namespace Lanes.Http

/-- How a store runs a program's calls on the loops of a server. -/
structure Loops {Q A : Type} (p : Db.Program Q A) where
  /-- The most cores it serves, if it has a most. -/
  cores_max : Option Nat := none
  backend : Cores.Backend Q A

/-- A store a server can be given. A call on a task and a call on a loop are calls of one store:
together they are one record of its contract, each core a caller. -/
class WebStore (S : Type) extends Db.Store S where
  /-- Of a program started: how its calls run on loops, or why they run only on tasks. -/
  loops : {Q A : Type} → S → {p : Db.Program Q A} → Db.Calls p → Except String (Loops p)
  /-- The counts of the calls of every program started, by kind of request. -/
  metrics : S → BaseIO (List Metrics.Family)

end Lanes.Http
