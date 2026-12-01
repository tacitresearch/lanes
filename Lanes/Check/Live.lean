/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Check.Lasso
public import Lanes.Check.System
public import Lanes.Core.FairScheduler

/-! The lasso search over actor systems, under the fairness of `System.Run.Fair`. -/

@[expose] public section

namespace Lanes.Check

variable {σ : Signature} {sys : System σ} {D : Type}

/-- The system's own events that `System.Run.Fair` owes, and the events `inputs` owes. -/
def obligations [σ.Inspect] (env : EnvModel σ) (inputs : Node sys env D → List (Event σ) := fun _ => []) :
    Fairness (Node sys env D) (Event σ) (Event σ) where
  due n := (n.world.state.maybeOwed Enum.all).filter (n.world.state.owed env) ++ inputs n
  takes l o := l == o
  restarts n l o := (n.world.state.arms l).contains o

/-- Each input `owed` selects that the driver offers and the system takes, as a clock's tick
that is always due. -/
def owedInputs [Enum σ.Id] (sc : Scenario σ D) (owed : σ.In → Bool) (n : Node sys sc.env D) :
    List (Event σ) :=
  (sc.driver.inputs n.world.driver).filterMap fun (x, _) =>
    if owed x && (n.world.state.step sc.env (.input x)).isSome then some (.input x) else none

def LeadsTo.toNode [Enum σ.Id] {env : EnvModel σ} (prop : LeadsTo (World sys D)) :
    LeadsTo (Node sys env D) :=
  { name := prop.name, p := fun n => prop.p n.world, q := fun n => prop.q n.world }

/-- `fair := false` counts every cycle, as if no event were owed. A cycle in which the driver
offers an input `owed` selects, and the system could take it, is fair only if it takes it. -/
def systemLive [σ.Inspect] (sys : System σ) [sys.Inspect] [BEq D] [Hashable D]
    (sc : Scenario σ D) (props : List (LeadsTo (World sys D)))
    (opts : Options (World sys D) := {}) (fair : Bool := true) (owed : σ.In → Bool := fun _ => false) :
    LiveReport (World sys D) (Event σ) :=
  let props' := props.map (·.toNode (env := sc.env))
  let report := if fair then live (model sys sc) (obligations sc.env (owedInputs sc owed)) props' (Node.options opts)
    else live (model sys sc) Fairness.none props' (Node.options opts)
  report.map (·.world)

def LiveReport.renderSystem [σ.Inspect] [sys.Inspect]
    (r : LiveReport (World sys D) (Event σ)) : String :=
  r.render (fun w => w.state.render) Event.render

end Lanes.Check
