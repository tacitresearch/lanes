/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Model.Outside
public import Lanes.Check.Search
public import Lanes.Check.Dst

/-! Executable `Check.Model` adapters and DST event roles for `Lanes.Model.Process`. -/

@[expose] public section

namespace Lanes.Model.Process

variable {S In Out D : Type}

/-- Enabled events from `w`, given the inputs the environment may offer in `w`. -/
def enabledEvents [DecidableEq In] (cfg : FaultConfig) (inputs : World S In Out → List In)
    (w : World S In Out) : List (Event In Out) :=
  let ins := if cfg.maxInbox.all (w.inbox.length < ·) then (inputs w).map .input else []
  let delivs :=
    if !w.up then []
    else if cfg.mayReorder then w.inbox.eraseDups.map .deliver
    else match w.inbox with | x :: _ => [.deliver x] | [] => []
  let outs := match w.outbox with | y :: _ => [.output y] | [] => []
  let crashes := if cfg.mayCrash && w.up then [.crash] else []
  let restarts := if !w.up then [.restart] else []
  ins ++ delivs ++ outs ++ crashes ++ restarts

/-- Executable `Check.Model` for exploring `p` under `cfg` and input generator `inputs`. -/
def model [DecidableEq In] [DecidableEq Out]
    (p : Process S In Out) (cfg : FaultConfig) (inputs : World S In Out → List In) :
    Lanes.Check.Model (World S In Out) (Event In Out) where
  init := [World.init p]
  next w := (enabledEvents cfg inputs w).filterMap fun ev =>
    (p.stepWorld cfg w ev).map (ev, ·)

/-- Executable `Check.Model` for `p` composed with outside `o` and input sampler `samples`. -/
def withOutsideModel [DecidableEq In] [DecidableEq Out]
    (p : Process S In Out) (o : Outside In Out D) (cfg : FaultConfig) (samples : D → List In) :
    Lanes.Check.Model (World S In Out × D) (Event In Out) where
  init := [(World.init p, o.init)]
  next wd :=
    let (w, d) := wd
    (enabledEvents cfg (fun _ => samples d) w).filterMap fun ev =>
      match p.stepWorld cfg w ev, o.seeEvent d ev with
      | some w', some d' => some (ev, (w', d'))
      | _, _ => none

/-- Semantic DST role of a `Process.Event`, for `Check.dstWithRole`. -/
def Event.role : Event In Out → Lanes.Check.Dst.Role
  | .input _ => .input
  | .deliver _ | .output _ => .progress
  | .crash | .restart => .fault

end Lanes.Model.Process
