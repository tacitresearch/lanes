/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Check.Lasso
public import Lanes.Check.System
public import Lanes.Core.FairScheduler

/-!
# Liveness of actor systems

`Check.systemLive` searches the worlds `Check.system` explores for a fair run in which a
leads-to never comes true. Fairness is `System.Run.Fair`'s: each owed event (`SysState.owed`: a
delivery to an actor that is up, an armed timer of an actor that is up, a start of a stopped
actor with mail, an output) that stays owed is taken, unless the steps keep arming its timer
again (`SysState.arms`). Inputs, drops, duplicates, crashes and restarts are never owed.
-/

@[expose] public section

namespace Lanes.Check

variable {σ : Signature} {sys : System σ} {D : Type}

/-- The fairness of `System.Run.Fair`, over the worlds the checker stores: an obligation is the
event that meets it. -/
def obligations [σ.Inspect] (env : EnvModel σ) : Fairness (Node sys env D) (Event σ) (Event σ) where
  due n := (n.world.state.maybeOwed Enum.all).filter (n.world.state.owed env)
  takes l o := l == o
  restarts n l o := (n.world.state.arms l).contains o

/-- A leads-to over the worlds of `system`, stated over its nodes. -/
def LeadsTo.toNode [Enum σ.Id] {env : EnvModel σ} (prop : LeadsTo (World sys D)) :
    LeadsTo (Node sys env D) :=
  { name := prop.name, p := fun n => prop.p n.world, q := fun n => prop.q n.world }

/--
Check each leads-to on every fair run of the instance: the scenario's driver, its fault budgets
and its bounds. `fair := false` drops the obligations, so that every cycle counts: what a run
that never delivers a message it could would do.
-/
def systemLive [σ.Inspect] (sys : System σ) [sys.Inspect] [BEq D] [Hashable D]
    (sc : Scenario σ D) (props : List (LeadsTo (World sys D)))
    (opts : Options (World sys D) := {}) (fair : Bool := true) : LiveReport (World sys D) (Event σ) :=
  let props' := props.map (·.toNode (env := sc.env))
  let report := if fair then live (model sys sc) (obligations sc.env) props' (Node.options opts)
    else live (model sys sc) Fairness.none props' (Node.options opts)
  report.map (·.world)

/-- `render` for a report of `systemLive`. -/
def LiveReport.renderSystem [σ.Inspect] [sys.Inspect]
    (r : LiveReport (World sys D) (Event σ)) : String :=
  r.render (fun w => w.state.render) Event.render

end Lanes.Check
