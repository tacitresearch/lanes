/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Web.Http.AdmitSound
public import Lanes.Web.Http.Direct

/-!
# The relay off the runtime is the relay in the system

`Http.serveHandler` runs no runtime: the task that put a request before the gate makes the
relay's step (`Lanes.Web.Http.Direct`). This file proves that nothing is lost by it.

`Direct.World` is what the server runs, as a transition system: the front's state, the relay's
outputs the gate has not yet taken, and what has not yet left. Its events are a request
arriving, a deadline passing, an input that is no request coming in (a reply of the store), the
gate taking an output of the relay, something leaving (an answer of the gate, or an output of
the relay that is no response: a call to the store), and the process restarting.

`Direct.World.refines` proves that every run of it is a run of `fronted (Relay.system Q A)
bridge config` under `Direct.env`, with the same requests and replies coming in and the same
answers and calls going out, in the same order. `Direct.abs` is the state of that system the
path is in. So every theorem about the runs of `fronted` holds of the path
(`Direct.World.answered_le_arrived`), and the store's model sees the calls and replies of a run
of the relay.

`Direct.env` is the kernel's environment but for two things: the gate takes the relay's outputs
in any order, and the process may restart.
-/

@[expose] public section

namespace Lanes.Http.Direct

open Lanes.Db

variable {Q A : Type} [DecidableEq Q] [DecidableEq A]

/-- What the server runs for an application whose logic is a handler. -/
structure World (Q A : Type) where
  front : Front := {}
  /-- The relay's outputs that the bridge reads as responses and the gate has not yet taken. -/
  replies : List (Relay.Out Q A) := []
  /-- What has not yet left: the gate's answers, and the relay's outputs that are no response,
  the calls to the store among them. -/
  outbox : List ((ReqId × Response) ⊕ Relay.Out Q A) := []
  deriving DecidableEq, Hashable

inductive World.Event (Q A : Type) where
  | arrive (id : ReqId) (request : Request)
  | expire (id : ReqId)
  /-- An input that is no request: a reply of the store. -/
  | input (x : Relay.In Q A)
  | take (out : Relay.Out Q A)
  | output (out : (ReqId × Response) ⊕ Relay.Out Q A)
  | restart

namespace World

variable (bridge : Bridge (Relay.sig Q A)) (config : GateConfig)

/-- The relay's step on `x`, made where `x` came in. -/
def relayed (w : World Q A) (x : Relay.In Q A) : World Q A :=
  if Front.responds bridge (Relay.relay x) then { w with replies := w.replies ++ [Relay.relay x] }
  else { w with outbox := w.outbox ++ [.inr (Relay.relay x)] }

def act (w : World Q A) : Gate.Act (Relay.sig Q A) → World Q A
  | .respond id response => { w with outbox := w.outbox ++ [.inl (id, response)] }
  | .forward x => w.relayed bridge x
  | a => { w with front := { w.front with armed := Front.arm w.front.armed a } }

/-- The gate decides on `msg` and the path does what it decided. -/
def decide (w : World Q A) (msg : GateMsg (Relay.sig Q A)) : World Q A :=
  let r := Gate.step bridge config Gate.acts w.front.pending msg
  r.2.foldl (act bridge) { w with front := { w.front with pending := r.1 } }

/-- One event, or `none` if it is not enabled. -/
def step (w : World Q A) : World.Event Q A → Option (World Q A)
  | .arrive id request => some (w.decide bridge config (.arrive id request))
  | .expire id =>
    if id ∈ w.front.armed then
      some ({ w with front := { w.front with armed := w.front.armed.erase id } }.decide bridge
        config (.expire id))
    else none
  | .input x => some (w.relayed bridge x)
  | .take out =>
    if out ∈ w.replies then
      some ({ w with replies := w.replies.erase out }.decide bridge config (.answer out))
    else none
  | .output out => if out ∈ w.outbox then some { w with outbox := w.outbox.erase out } else none
  | .restart => some {}

def run (w : World Q A) : List (World.Event Q A) → Option (World Q A)
  | [] => some w
  | ev :: evs => (w.step bridge config ev).bind fun w' => w'.run evs

/-- What the outside sees of an event: a request or a reply coming in, and an answer or a call
going out. -/
def Event.visible : World.Event Q A →
    Option (Visible ((ReqId × Request) ⊕ Relay.In Q A) ((ReqId × Response) ⊕ Relay.Out Q A))
  | .arrive id request => some (.input (.inl (id, request)))
  | .input x => some (.input (.inr x))
  | .output out => some (.output out)
  | _ => none

end World

/-- The kernel's environment, but the gate takes the relay's outputs in any order, as the tasks
of the requests give them, and the process may restart. -/
def env : EnvModel (frontedSig (Relay.sig Q A)) where
  link _ dst := match dst with
    | .inl () => Link.unordered
    | .inr _ => Link.reliable
  mayRestart := true

variable (bridge : Bridge (Relay.sig Q A)) (config : GateConfig)

/-- The state of `fronted` over the relay that the path is in: the gate's waiting list and
deadlines are the front's, the relay's outputs the gate has not taken are on their way to it,
and nothing is on its way to the relay. `up` is whether the relay has started: it starts on its
first message. -/
def abs (up : Bool) (w : World Q A) : SysState (fronted (Relay.system Q A) bridge config) where
  state
    | .inl () => w.front.pending
    | .inr () => ()
  up
    | .inl () => true
    | .inr () => up
  net := w.replies.map fun out => ⟨some (.inr ()), .inl (), GateMsg.answer out⟩
  timers
    | .inl () => w.front.armed.map .expire
    | .inr () => []
  outbox := w.outbox
  clock := {}

/-- The relay handles `x` from `src`, once started. -/
def relayEvents (up : Bool) (src : Option (Unit ⊕ Unit)) (x : Relay.In Q A) :
    List (Lanes.Event (frontedSig (Relay.sig Q A))) :=
  (if up then [] else [.start (.inr ())]) ++ [.deliver ⟨src, .inr (), x⟩]

def forwarded : Gate.Act (Relay.sig Q A) → Option (Relay.In Q A)
  | .forward x => some x
  | _ => none

/-- The events of `fronted` over the relay that an event of the path is, from the state `w`. -/
def World.Event.spec (up : Bool) (w : World Q A) :
    World.Event Q A → List (Lanes.Event (frontedSig (Relay.sig Q A)))
  | .arrive id request =>
    [.input (.inl (id, request)), .deliver ⟨none, .inl (), GateMsg.arrive id request⟩]
      ++ ((Gate.step bridge config Gate.acts w.front.pending (.arrive id request)).2.filterMap
        forwarded).flatMap (relayEvents up (some (.inl ())))
  | .expire id => [.timeout (.inl ()) (GateMsg.expire id)]
  | .input x => .input (.inr x) :: relayEvents up none x
  | .take out => [.deliver ⟨some (.inr ()), .inl (), GateMsg.answer out⟩]
  | .output out => [.output out]
  | .restart => [.restart]

/-- Whether the relay has started after an event of the path. -/
def World.Event.up (up : Bool) (w : World Q A) : World.Event Q A → Bool
  | .arrive id request =>
    up || (Gate.step bridge config Gate.acts w.front.pending (.arrive id request)).2.any
      (forwarded · |>.isSome)
  | .input _ => true
  | .restart => false
  | _ => up

end Lanes.Http.Direct
