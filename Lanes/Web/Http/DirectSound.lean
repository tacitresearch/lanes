/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Web.Http.AdmitSound
public import Lanes.Db.Contract
public import Lanes.Web.Http.Direct

/-!
# The relay off the runtime is the relay in the system

`Http.Cores.serveRelay` runs no runtime: the core that put a request before its gate makes the
relay's step (`Lanes.Web.Http.Direct`). This file proves that nothing is lost by it.

`Direct.World` is what one core runs, as a transition system: the front's state, the relay's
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

`World.Run` is an endless run of the path. A request that waits in one is answered, with the
bridge's reading of a reply of the store or with `504` (`World.Run.pending_answered`), and the
store's reply to an admitted request reaches the gate (`World.Run.admitted_replied`). What the
server's ticker and tasks are trusted to do, and that the store answers, are premises of each.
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

-- `SysState.step` erases an output by the signature's decidable equality.
local instance : BEq ((ReqId × Response) ⊕ Relay.Out Q A) := instBEqOfDecidableEq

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

/-! ## What each actor of the specification does -/

variable {bridge : Bridge (Relay.sig Q A)} {config : GateConfig}

/-- What the gate does, as an effect of the gate in `fronted` over the relay. -/
def gateEff (config : GateConfig) :
    Gate.Act (Relay.sig Q A) → List (Effect (frontedSig (Relay.sig Q A)) (.inl ()))
  | .respond id response => [.emit (.inl (id, response))]
  | .forward x => [.send (.inr ()) x]
  | .arm id => [.after config.requestTimeout_ms (GateMsg.expire id)]
  | .disarm id => [.cancel (GateMsg.expire id)]

theorem gate_step (ctx : Ctx (Unit ⊕ Unit)) (pending : List ReqId)
    (msg : GateMsg (Relay.sig Q A)) :
    ((fronted (Relay.system Q A) bridge config).actor (.inl ())).stepAt ctx pending msg
      = ((Gate.step bridge config Gate.acts pending msg).1,
          (Gate.step bridge config Gate.acts pending msg).2.flatMap (gateEff config)) := by
  simp only [Actor.mapEff, Actor.mapSrc, gateActor]
  rw [Front.gate_step_acts]
  simp only [List.flatMap_assoc, List.flatMap_map, Prod.mk.injEq, true_and]
  congr 1
  funext a
  cases a <;> simp [Front.Gate.Act.perform, Wiring.left, frontWiring, Effect.filterMapOut,
    frontedOutput, gateEff]

theorem relay_step (ctx : Ctx (Unit ⊕ Unit)) (s : Unit) (x : Relay.In Q A) :
    ((fronted (Relay.system Q A) bridge config).actor (.inr ())).stepAt ctx s x
      = ((), if Front.responds bridge (Relay.relay x)
          then [.send (.inl ()) (GateMsg.answer (Relay.relay x))]
          else [.emit (.inr (Relay.relay x))]) := by
  simp only [Actor.mapEff, Actor.mapSrc, Relay.front, Front.responds, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, Wiring.right, frontWiring]
  by_cases h : (bridge.encode (Relay.relay x)).isSome = true <;>
    simp [h, Effect.filterMapOut, frontedOutput]

/-! ## The path's state as a state of the specification -/

theorem abs_pending (up : Bool) (w : World Q A) (pending : List ReqId) :
    ({ abs bridge config up w with
        state := update (abs bridge config up w).state (.inl ()) pending } :
        SysState (fronted (Relay.system Q A) bridge config))
      = abs bridge config up { w with front := { w.front with pending } } := by
  apply SysState.ext' <;> try rfl
  funext i
  rcases i with ⟨⟩ | ⟨⟩ <;> simp [abs, update]

theorem abs_act (up : Bool) (w : World Q A) (a : Gate.Act (Relay.sig Q A))
    (ha : forwarded a = none) :
    (abs bridge config up w).performAll (.inl ()) (gateEff config a)
      = abs bridge config up (w.act bridge a) := by
  cases a with
  | respond id response => rfl
  | forward x => simp [forwarded] at ha
  | arm id =>
    apply SysState.ext' <;> try rfl
    funext i
    rcases i with ⟨⟩ | ⟨⟩
    · by_cases h : id ∈ w.front.armed <;>
        simp [gateEff, SysState.perform, abs, update, World.act, Front.arm, h]
      · exact ⟨id, h, rfl⟩
      · exact fun x hx e => h (GateMsg.expire.inj e ▸ hx)
    · simp [gateEff, SysState.perform, abs, update, World.act]
  | disarm id =>
    apply SysState.ext' <;> try rfl
    funext i
    rcases i with ⟨⟩ | ⟨⟩
    · simp [gateEff, SysState.perform, abs, update, World.act, Front.arm]
      exact (map_erase fun x _ hx => GateMsg.expire.inj hx).symm
    · simp [gateEff, SysState.perform, abs, update, World.act]

theorem abs_acts (up : Bool) (acts : List (Gate.Act (Relay.sig Q A)))
    (hacts : acts.filterMap forwarded = []) (w : World Q A) :
    (abs bridge config up w).performAll (.inl ()) (acts.flatMap (gateEff config))
      = abs bridge config up (acts.foldl (World.act bridge) w) := by
  induction acts generalizing w with
  | nil => rfl
  | cons a acts ih =>
    have ha : forwarded a = none := by
      cases h : forwarded a with
      | none => rfl
      | some x => simp [h] at hacts
    have hrest : acts.filterMap forwarded = [] := by simpa [List.filterMap_cons, ha] using hacts
    have h := abs_act (bridge := bridge) (config := config) up w a ha
    simp only [SysState.performAll] at h ih ⊢
    rw [List.flatMap_cons, List.foldl_append, h, List.foldl_cons]
    exact ih hrest _

theorem gateEff_running (acts : List (Gate.Act (Relay.sig Q A))) :
    (acts.flatMap (gateEff config)).any Effect.isStop = false := by
  induction acts with
  | nil => rfl
  | cons a acts ih => cases a <;> simpa [gateEff, Effect.isStop] using ih

/-- The gate handles a message it passes nothing on for. -/
theorem handle_gate (up : Bool) (w : World Q A) (msg : GateMsg (Relay.sig Q A))
    (src : Sender (Unit ⊕ Unit))
    (hquiet : (Gate.step bridge config Gate.acts w.front.pending msg).2.filterMap forwarded = []) :
    (abs bridge config up w).handle env (.inl ()) msg src
      = abs bridge config up (w.decide bridge config msg) := by
  unfold SysState.handle SysState.settle
  rw [show (abs bridge config up w).state (.inl ()) = w.front.pending from rfl, gate_step]
  rw [abs_pending, abs_acts up _ hquiet, gateEff_running]
  rfl

/-- The path's state with one message on its way to the relay. -/
def absMail (bridge : Bridge (Relay.sig Q A)) (config : GateConfig) (up : Bool) (w : World Q A)
    (src : Option (Unit ⊕ Unit)) (x : Relay.In Q A) :
    SysState (fronted (Relay.system Q A) bridge config) :=
  { abs bridge config up w with net := (abs bridge config up w).net ++ [⟨src, .inr (), x⟩] }

/-- The gate admits an arrival: it waits with its deadline armed, and its input is on its way to
the relay. -/
theorem handle_gate_forward (up : Bool) (w : World Q A) (id : ReqId) (request : Request)
    (x : Relay.In Q A) (src : Sender (Unit ⊕ Unit))
    (h : Gate.step bridge config Gate.acts w.front.pending (.arrive id request)
      = (id :: w.front.pending, [.forward x, .arm id])) :
    (abs bridge config up w).handle env (.inl ()) (.arrive id request) src
      = absMail bridge config up
          { w with front := { pending := id :: w.front.pending
                              armed := Front.arm (σ := Relay.sig Q A) w.front.armed (.arm id) } }
          (some (.inl ())) x := by
  unfold SysState.handle SysState.settle
  rw [show (abs bridge config up w).state (.inl ()) = w.front.pending from rfl, gate_step, h]
  simp only [gateEff, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append,
    List.nil_append, List.any_cons, List.any_nil, Effect.isStop, Bool.or_false,
    Bool.false_eq_true, ↓reduceIte, SysState.performAll_cons, SysState.performAll_nil]
  apply SysState.ext' <;> try rfl
  · funext i
    rcases i with ⟨⟩ | ⟨⟩ <;> simp [SysState.perform, abs, absMail, update]
  · funext i
    rcases i with ⟨⟩ | ⟨⟩
    · by_cases hid : id ∈ w.front.armed <;>
        simp [SysState.perform, abs, absMail, update, Front.arm, hid]
      · exact ⟨id, hid, rfl⟩
      · exact fun y hy e => hid (GateMsg.expire.inj e ▸ hy)
    · simp [SysState.perform, abs, absMail, update]

theorem gate_recover (t : Moment) (pending : List ReqId) :
    ((fronted (Relay.system Q A) bridge config).actor (.inl ())).recoverAt t pending
      = (pending, pending.map fun id => .after config.requestTimeout_ms (GateMsg.expire id)) := by
  simp only [Actor.mapEff, Actor.mapSrc, gateActor, List.flatMap_map, Prod.mk.injEq, true_and]
  induction pending with
  | nil => rfl
  | cons id pending ih => simpa [Wiring.left, Effect.filterMapOut] using ih

theorem relay_recover (t : Moment) (s : Unit) :
    ((fronted (Relay.system Q A) bridge config).actor (.inr ())).recoverAt t s = ((), []) := rfl

/-- What the relay does with `x`, in any state of the specification, under any environment. -/
theorem handle_relay (env : EnvModel (frontedSig (Relay.sig Q A)))
    (c : SysState (fronted (Relay.system Q A) bridge config)) (x : Relay.In Q A)
    (src : Sender (Unit ⊕ Unit)) :
    c.handle env (.inr ()) x src
      = if Front.responds bridge (Relay.relay x) then
          { c with net := c.net ++ [⟨some (.inr ()), .inl (), GateMsg.answer (Relay.relay x)⟩] }
        else { c with outbox := c.outbox ++ [.inr (Relay.relay x)] } := by
  unfold SysState.handle SysState.settle
  rw [relay_step]
  by_cases h : Front.responds bridge (Relay.relay x) = true <;>
    simp [h, SysState.perform, Effect.isStop]

theorem not_mem_abs_net (up : Bool) (w : World Q A) (src : Option (Unit ⊕ Unit))
    (x : Relay.In Q A) :
    (⟨src, .inr (), x⟩ : Envelope (frontedSig (Relay.sig Q A))) ∉ (abs bridge config up w).net := by
  simp [abs]

/-- The relay, started, handles the message on its way to it. -/
theorem deliver_relay (w : World Q A) (src : Option (Unit ⊕ Unit)) (x : Relay.In Q A) :
    (absMail bridge config true w src x).step env (.deliver ⟨src, .inr (), x⟩)
      = some (abs bridge config true (w.relayed bridge x)) := by
  rw [SysState.step_deliver]
  refine ⟨rfl, ?_, ?_⟩
  · simp [SysState.deliverable, env, Link.reliable, absMail, abs, Envelope.sameLink,
      List.find?_append, List.find?_map]
    rw [List.find?_eq_none.mpr fun out _ => by simp [Envelope.sameLink]]
    rfl
  · have herase : (absMail bridge config true w src x).net.erase ⟨src, .inr (), x⟩
        = (abs bridge config true w).net := by
      simp only [absMail]
      rw [List.erase_append_right _ (not_mem_abs_net true w src x)]
      simp
    rw [handle_relay]
    simp only [herase]
    unfold World.relayed
    split <;> simp [abs, absMail]

/-- The relay starts on its first message. -/
theorem start_relay (w : World Q A) (src : Option (Unit ⊕ Unit)) (x : Relay.In Q A) :
    (absMail bridge config false w src x).step env (.start (.inr ()))
      = some (absMail bridge config true w src x) := by
  rw [SysState.step_start]
  refine ⟨rfl, .inl ?_, ?_⟩
  · simp [SysState.hasMail, absMail]
  · unfold SysState.startActor SysState.settle
    rw [relay_recover]
    apply SysState.ext' <;> try rfl
    · funext i
      rcases i with ⟨⟩ | ⟨⟩ <;> simp [absMail, abs]
    · funext i
      rcases i with ⟨⟩ | ⟨⟩ <;> simp [absMail, abs, update]

/-- The relay handles the message on its way to it, starting first if it has not. -/
theorem run_relay (up : Bool) (w : World Q A) (src : Option (Unit ⊕ Unit)) (x : Relay.In Q A) :
    (absMail bridge config up w src x).run env (relayEvents up src x)
      = some (abs bridge config true (w.relayed bridge x)) := by
  cases up with
  | true =>
    simp only [relayEvents, ↓reduceIte, List.nil_append, SysState.run]
    rw [deliver_relay]
    rfl
  | false =>
    simp only [relayEvents, Bool.false_eq_true, ↓reduceIte, List.cons_append, List.nil_append,
      SysState.run]
    rw [start_relay, Option.bind_some, deliver_relay]
    rfl

theorem relayEvents_hidden (up : Bool) (src : Option (Unit ⊕ Unit)) (x : Relay.In Q A) :
    (relayEvents up src x).filterMap Lanes.Event.visible = [] := by
  cases up <;> simp [relayEvents, Lanes.Event.visible]

/-! ## The gate's side -/

/-- The gate handles a message that has just come in for it. -/
theorem deliver_gate (up : Bool) (w : World Q A) (src : Option (Unit ⊕ Unit))
    (msg : GateMsg (Relay.sig Q A))
    (hnew : (⟨src, .inl (), msg⟩ : Envelope (frontedSig (Relay.sig Q A)))
      ∉ (abs bridge config up w).net) :
    ({ abs bridge config up w with
        net := (abs bridge config up w).net ++ [⟨src, .inl (), msg⟩] } :
        SysState (fronted (Relay.system Q A) bridge config)).step env (.deliver ⟨src, .inl (), msg⟩)
      = some ((abs bridge config up w).handle env (.inl ()) msg (.ofSrc src)) := by
  rw [SysState.step_deliver]
  refine ⟨rfl, by simp [SysState.deliverable, env, Link.unordered], ?_⟩
  congr 1
  simp only
  rw [List.erase_append_right _ hnew]
  simp

/-- The gate takes an output of the relay. -/
theorem take_gate (up : Bool) (w : World Q A) (out : Relay.Out Q A) (hout : out ∈ w.replies) :
    (abs bridge config up w).step env (.deliver ⟨some (.inr ()), .inl (), GateMsg.answer out⟩)
      = some ((abs bridge config up { w with replies := w.replies.erase out }).handle env
          (.inl ()) (.answer out) (.ofSrc (some (.inr ())))) := by
  rw [SysState.step_deliver]
  refine ⟨rfl, ?_, ?_⟩
  · simp only [SysState.deliverable, env, Link.unordered, Bool.false_eq_true, ↓reduceIte,
      List.contains_iff_mem]
    exact List.mem_map_of_mem hout
  · congr 1
    apply SysState.ext' <;> try rfl
    exact map_erase fun x _ hx => by cases hx; rfl

/-- A deadline passes at the gate. -/
theorem timeout_gate (up : Bool) (w : World Q A) (id : ReqId) (hid : id ∈ w.front.armed) :
    (abs bridge config up w).step env (.timeout (.inl ()) (GateMsg.expire id))
      = some ((abs bridge config up
          { w with front := { w.front with armed := w.front.armed.erase id } }).handle env
          (.inl ()) (.expire id) .timer) := by
  rw [SysState.step_timeout]
  refine ⟨rfl, List.mem_map_of_mem hid, ?_⟩
  congr 1
  apply SysState.ext' <;> try rfl
  funext i
  rcases i with ⟨⟩ | ⟨⟩
  · simp only [abs, update_self]
    exact map_erase fun x _ hx => GateMsg.expire.inj hx
  · simp [abs, update]

theorem arrive_cases (pending : List ReqId) (id : ReqId) (request : Request) :
    (Gate.step bridge config Gate.acts pending (.arrive id request)).2.filterMap forwarded = []
      ∨ ∃ x, Gate.step bridge config Gate.acts pending (.arrive id request)
          = (id :: pending, [.forward x, .arm id]) := by
  simp only [Gate.step]
  split
  · exact .inl rfl
  · split
    · exact .inl rfl
    · split
      · exact .inl rfl
      · exact .inr ⟨_, rfl⟩

theorem answer_quiet (pending : List ReqId) (out : Relay.Out Q A) :
    (Gate.step bridge config Gate.acts pending (.answer out)).2.filterMap forwarded = [] := by
  simp only [Gate.step]
  split
  · split <;> rfl
  · rfl

theorem expire_quiet (pending : List ReqId) (id : ReqId) :
    (Gate.step bridge config Gate.acts pending (.expire id)).2.filterMap forwarded
      = ([] : List (Relay.In Q A)) := by
  simp only [Gate.step]
  split <;> rfl

theorem abs_init :
    SysState.init (fronted (Relay.system Q A) bridge config) env = abs bridge config false {} := by
  apply SysState.ext' <;> try rfl
  · funext i
    rcases i with ⟨⟩ | ⟨⟩ <;> rfl
  · funext i
    rcases i with ⟨⟩ | ⟨⟩ <;> rfl
  · funext i
    rcases i with ⟨⟩ | ⟨⟩ <;> rfl

/-! ## Each event of the path is a run of the specification -/

theorem relayEvents_flatMap_hidden (up : Bool) (src : Option (Unit ⊕ Unit))
    (xs : List (Relay.In Q A)) :
    (xs.flatMap (relayEvents up src)).filterMap Lanes.Event.visible = [] := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.flatMap_cons, List.filterMap_append, relayEvents_hidden, ih]; rfl

theorem input_request (up : Bool) (w : World Q A) (id : ReqId) (request : Request) :
    (abs bridge config up w).step env (.input (.inl (id, request)))
      = some { abs bridge config up w with
          net := (abs bridge config up w).net ++ [⟨none, .inl (), GateMsg.arrive id request⟩] } :=
  rfl

theorem input_other (up : Bool) (w : World Q A) (x : Relay.In Q A) :
    (abs bridge config up w).step env (.input (.inr x)) = some (absMail bridge config up w none x) :=
  rfl

theorem sim_arrive (up : Bool) (w : World Q A) (id : ReqId) (request : Request) :
    (abs bridge config up w).run env
        (World.Event.spec bridge config up w (.arrive id request))
      = some (abs bridge config (World.Event.up bridge config up w (.arrive id request))
          (w.decide bridge config (.arrive id request))) := by
  have hnew : (⟨none, .inl (), GateMsg.arrive id request⟩ : Envelope (frontedSig (Relay.sig Q A)))
      ∉ (abs bridge config up w).net := by simp [abs]
  simp only [World.Event.spec, World.Event.up, List.cons_append, List.nil_append, SysState.run]
  rw [input_request, Option.bind_some, deliver_gate up w none (.arrive id request) hnew,
    Option.bind_some]
  rcases arrive_cases (bridge := bridge) (config := config) w.front.pending id request with
    hquiet | ⟨x, hx⟩
  · have hnone : (Gate.step bridge config Gate.acts w.front.pending (.arrive id request)).2.any
        (forwarded · |>.isSome) = false := by
      rw [List.any_eq_false]
      intro a ha hsome
      obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp hsome
      have : y ∈ (Gate.step bridge config Gate.acts w.front.pending
          (.arrive id request)).2.filterMap forwarded := List.mem_filterMap.mpr ⟨a, ha, hy⟩
      simp [hquiet] at this
    rw [hquiet, hnone, Bool.or_false, handle_gate up w _ _ hquiet]
    rfl
  · rw [handle_gate_forward up w id request x _ hx, hx]
    simp only [List.filterMap_cons, forwarded, List.filterMap_nil, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, List.any_cons, Option.isSome_some, Bool.true_or,
      Bool.or_true]
    rw [run_relay]
    congr 1
    simp only [World.decide, hx, List.foldl_cons, List.foldl_nil, World.act, World.relayed]
    split <;> rfl

/-- An event of the path, from the state `w`, is the run `World.Event.spec` of the
specification, from the state the path is in to the state it is in afterwards, with the same
things coming in and going out. -/
theorem sim_step (up : Bool) {w w' : World Q A} {ev : World.Event Q A}
    (hstep : w.step bridge config ev = some w') :
    (abs bridge config up w).run env (ev.spec bridge config up w)
        = some (abs bridge config (ev.up bridge config up w) w')
      ∧ (ev.spec bridge config up w).filterMap Lanes.Event.visible = ev.visible.toList := by
  cases ev with
  | arrive id request =>
    simp only [World.step, Option.some.injEq] at hstep
    subst hstep
    refine ⟨sim_arrive up w id request, ?_⟩
    rw [World.Event.spec, List.filterMap_append, relayEvents_flatMap_hidden, List.append_nil]
    rfl
  | expire id =>
    simp only [World.step] at hstep
    split at hstep
    · next hid =>
      simp only [Option.some.injEq] at hstep
      subst hstep
      refine ⟨?_, rfl⟩
      simp only [World.Event.spec, World.Event.up, SysState.run, timeout_gate up w id hid,
        Option.bind_some]
      rw [handle_gate up _ _ _ (expire_quiet _ id)]
    · simp at hstep
  | input x =>
    simp only [World.step, Option.some.injEq] at hstep
    subst hstep
    refine ⟨?_, ?_⟩
    · simp only [World.Event.spec, World.Event.up, SysState.run]
      rw [input_other, Option.bind_some]
      exact run_relay up w none x
    · have hseen : Lanes.Event.visible (Lanes.Event.input (σ := frontedSig (Relay.sig Q A))
          (.inr x)) = some (Visible.input (.inr x)) := rfl
      rw [World.Event.spec, List.filterMap_cons_some hseen, relayEvents_hidden]
      rfl
  | take out =>
    simp only [World.step] at hstep
    split at hstep
    · next hout =>
      simp only [Option.some.injEq] at hstep
      subst hstep
      refine ⟨?_, rfl⟩
      simp only [World.Event.spec, World.Event.up, SysState.run, take_gate up w out hout,
        Option.bind_some]
      rw [handle_gate up _ _ _ (answer_quiet _ out)]
    · simp at hstep
  | output out =>
    simp only [World.step] at hstep
    split at hstep
    · next hout =>
      simp only [Option.some.injEq] at hstep
      subst hstep
      have h := (SysState.step_output (env := env) (c := abs bridge config up w)
        (out := out)).mpr ⟨hout, rfl⟩
      refine ⟨?_, rfl⟩
      simp only [World.Event.spec, World.Event.up, SysState.run, h, Option.bind_some]
      rfl
    · simp at hstep
  | restart =>
    simp only [World.step, Option.some.injEq] at hstep
    subst hstep
    have h := (SysState.step_restart (env := env) (c := abs bridge config up w)).mpr ⟨rfl, rfl⟩
    refine ⟨?_, rfl⟩
    simp only [World.Event.spec, World.Event.up, SysState.run, h, Option.bind_some, abs_init]

/-! ## Whole runs -/

/-- **Every run of the path is a run of the relay behind the gate.** A run of the path from its
start is a run of `fronted (Relay.system Q A) bridge config` from its start, under `env`, with
the same requests and replies coming in and the same answers and calls going out, in the same
order, and it ends in the state the path is in (`abs`). -/
theorem World.refines {events : List (World.Event Q A)} {w : World Q A}
    (hrun : ({} : World Q A).run bridge config events = some w) :
    ∃ (events' : List (Lanes.Event (frontedSig (Relay.sig Q A)))) (up : Bool),
      (SysState.init (fronted (Relay.system Q A) bridge config) env).run env events'
          = some (abs bridge config up w)
        ∧ events'.filterMap Lanes.Event.visible = events.filterMap World.Event.visible := by
  suffices ∀ (events : List (World.Event Q A)) (up₀ : Bool) (w₀ w : World Q A),
      w₀.run bridge config events = some w →
      ∃ events' up, (abs bridge config up₀ w₀).run env events' = some (abs bridge config up w)
        ∧ events'.filterMap Lanes.Event.visible = events.filterMap World.Event.visible by
    rw [abs_init]
    exact this events false {} w hrun
  intro events
  induction events with
  | nil =>
    intro up₀ w₀ w hrun
    simp only [World.run, Option.some.injEq] at hrun
    subst hrun
    exact ⟨[], up₀, rfl, rfl⟩
  | cons ev events ih =>
    intro up₀ w₀ w hrun
    simp only [World.run] at hrun
    cases hstep : w₀.step bridge config ev with
    | none => simp [hstep] at hrun
    | some w₁ =>
      rw [hstep, Option.bind_some] at hrun
      obtain ⟨hrun₁, hvis₁⟩ := sim_step up₀ hstep
      obtain ⟨evs₂, up, hrun₂, hvis₂⟩ := ih (ev.up bridge config up₀ w₀) w₁ w hrun
      refine ⟨ev.spec bridge config up₀ w₀ ++ evs₂, up, ?_, ?_⟩
      · rw [SysState.run_append, hrun₁, Option.bind_some, hrun₂]
      · rw [List.filterMap_append, hvis₁, hvis₂, List.filterMap_cons]
        cases World.Event.visible ev <;> rfl

/-- A loop's part of a store's record is the part of the relay behind the gate in `Http.fronted`. -/
theorem World.record_refines {events : List (World.Event Q A)} {w : World Q A}
    (hrun : ({} : World Q A).run bridge config events = some w) :
    ∃ (events' : List (Lanes.Event (frontedSig (Relay.sig Q A)))) (c : SysState _),
      (SysState.init (fronted (Relay.system Q A) bridge config) env).run env events' = some c
        ∧ port.record (events.filterMap World.Event.visible)
          = port.record (events'.filterMap Lanes.Event.visible) := by
  obtain ⟨events', up, hrun', hvis⟩ := World.refines hrun
  exact ⟨events', _, hrun', congrArg _ hvis.symm⟩

namespace World

def arrived (events : List (World.Event Q A)) : List ReqId :=
  events.filterMap fun
    | .arrive id _ => some id
    | _ => none

def answered (events : List (World.Event Q A)) : List ReqId :=
  events.filterMap fun
    | .output (.inl (id, _)) => some id
    | _ => none

end World

/-- The path answers no request more often than it arrived, restarts included: the gate's
theorem `fronted_answered_le_arrived`, of the relay off the runtime. -/
theorem World.answered_le_arrived {events : List (World.Event Q A)} {w : World Q A}
    (hrun : ({} : World Q A).run bridge config events = some w) (id : ReqId) :
    (World.answered events).count id ≤ (World.arrived events).count id := by
  obtain ⟨events', up, hrun', hvis⟩ := World.refines hrun
  have hle := fronted_answered_le_arrived (env := env) rfl hrun' id
  let inId : Visible ((ReqId × Request) ⊕ Relay.In Q A) ((ReqId × Response) ⊕ Relay.Out Q A)
      → Option ReqId
    | .input (.inl (id, _)) => some id
    | _ => none
  let outId : Visible ((ReqId × Request) ⊕ Relay.In Q A) ((ReqId × Response) ⊕ Relay.Out Q A)
      → Option ReqId
    | .output (.inl (id, _)) => some id
    | _ => none
  have harrived : Fronted.arrived events' = World.arrived events := by
    have h1 : Fronted.arrived events' = (events'.filterMap Lanes.Event.visible).filterMap inId := by
      simp only [Fronted.arrived, List.filterMap_filterMap]
      congr 1
      funext ev
      cases ev with
      | input x => rcases x with ⟨_, _⟩ | _ <;> rfl
      | output o => rcases o with ⟨_, _⟩ | _ <;> rfl
      | _ => rfl
    have h2 : World.arrived events = (events.filterMap World.Event.visible).filterMap inId := by
      simp only [World.arrived, List.filterMap_filterMap]
      congr 1
      funext ev
      cases ev with
      | output o => rcases o with ⟨_, _⟩ | _ <;> rfl
      | _ => rfl
    rw [h1, h2, hvis]
  have hanswered : Fronted.answered events' = World.answered events := by
    have h1 : Fronted.answered events' = (events'.filterMap Lanes.Event.visible).filterMap outId := by
      simp only [Fronted.answered, List.filterMap_filterMap]
      congr 1
      funext ev
      cases ev with
      | input x => rcases x with ⟨_, _⟩ | _ <;> rfl
      | output o => rcases o with ⟨_, _⟩ | _ <;> rfl
      | _ => rfl
    have h2 : World.answered events = (events.filterMap World.Event.visible).filterMap outId := by
      simp only [World.answered, List.filterMap_filterMap]
      congr 1
      funext ev
      cases ev with
      | output o => rcases o with ⟨_, _⟩ | _ <;> rfl
      | _ => rfl
    rw [h1, h2, hvis]
  rw [← harrived, ← hanswered]
  exact hle

/-! ## At the bounds -/

theorem World.act_pending (w : World Q A) (acts : List (Gate.Act (Relay.sig Q A))) :
    (acts.foldl (World.act bridge) w).front.pending = w.front.pending := by
  induction acts generalizing w with
  | nil => rfl
  | cons a acts ih =>
    rw [List.foldl_cons, ih]
    cases a with
    | forward x => simp only [World.act, World.relayed]; split <;> rfl
    | _ => rfl

theorem World.decide_pending (w : World Q A) (msg : GateMsg (Relay.sig Q A)) :
    (w.decide bridge config msg).front.pending
      = (Gate.step bridge config Gate.acts w.front.pending msg).1 :=
  World.act_pending _ _

/-- An event keeps the waiting list within `maxPending` and free of repeats. -/
theorem World.step_bounded {w w' : World Q A} {ev : World.Event Q A}
    (h : w.front.pending.length ≤ config.maxPending ∧ w.front.pending.Nodup)
    (hstep : w.step bridge config ev = some w') :
    w'.front.pending.length ≤ config.maxPending ∧ w'.front.pending.Nodup := by
  cases ev with
  | arrive id request =>
    simp only [World.step, Option.some.injEq] at hstep
    rw [← hstep, World.decide_pending]
    exact Gate.step_bounded bridge config Gate.acts _ h
  | expire id =>
    simp only [World.step] at hstep
    split at hstep
    · simp only [Option.some.injEq] at hstep
      rw [← hstep, World.decide_pending]
      exact Gate.step_bounded bridge config Gate.acts _ h
    · simp at hstep
  | input x =>
    simp only [World.step, Option.some.injEq] at hstep
    rw [← hstep]
    simp only [World.relayed]
    split <;> exact h
  | take out =>
    simp only [World.step] at hstep
    split at hstep
    · simp only [Option.some.injEq] at hstep
      rw [← hstep, World.decide_pending]
      exact Gate.step_bounded bridge config Gate.acts _ h
    · simp at hstep
  | output out =>
    simp only [World.step] at hstep
    split at hstep
    · simp only [Option.some.injEq] at hstep
      exact hstep ▸ h
    · simp at hstep
  | restart =>
    simp only [World.step, Option.some.injEq] at hstep
    exact hstep ▸ ⟨Nat.zero_le _, List.nodup_nil⟩

/-- **At most `maxPending` requests wait, and none waits twice**, after every run of the path.
A request that arrives while `maxPending` wait is answered `503` (`Gate.step`). -/
theorem World.run_bounded {events : List (World.Event Q A)} {w : World Q A}
    (hrun : ({} : World Q A).run bridge config events = some w) :
    w.front.pending.length ≤ config.maxPending ∧ w.front.pending.Nodup := by
  suffices ∀ (events : List (World.Event Q A)) (w₀ w : World Q A),
      w₀.front.pending.length ≤ config.maxPending ∧ w₀.front.pending.Nodup →
      w₀.run bridge config events = some w →
      w.front.pending.length ≤ config.maxPending ∧ w.front.pending.Nodup from
    this events {} w ⟨Nat.zero_le _, List.nodup_nil⟩ hrun
  intro events
  induction events with
  | nil =>
    intro w₀ w h hrun
    simp only [World.run, Option.some.injEq] at hrun
    exact hrun ▸ h
  | cons ev events ih =>
    intro w₀ w h hrun
    simp only [World.run] at hrun
    cases hstep : w₀.step bridge config ev with
    | none => simp [hstep] at hrun
    | some w₁ =>
      rw [hstep, Option.bind_some] at hrun
      exact ih w₁ w (World.step_bounded h hstep) hrun

/-- **A deadline that passes while a request's transaction runs**: the request is answered
`504` and waits no longer. -/
theorem World.expire_answers {w : World Q A} {id : ReqId} (harmed : id ∈ w.front.armed)
    (hpending : id ∈ w.front.pending) (hnodup : w.front.pending.Nodup) :
    ∃ w', w.step bridge config (.expire id) = some w'
      ∧ w'.outbox = w.outbox ++ [.inl (id, timedOut)] ∧ id ∉ w'.front.pending := by
  refine ⟨({ w with front := { w.front with armed := w.front.armed.erase id } }).decide bridge
    config (.expire id), by simp only [World.step, harmed, ↓reduceIte], ?_, ?_⟩
  · simp [World.decide, Gate.step, hpending, Gate.acts, World.act]
  · rw [World.decide_pending]
    simp only [Gate.step, hpending, ↓reduceIte]
    exact hnodup.not_mem_erase

/-- **The answer of a transaction that ends after its request's deadline is dropped**: the gate
takes the relay's output for a request that waits no longer, and nothing leaves for it. -/
theorem World.late_answer_dropped {w : World Q A} {out : Relay.Out Q A} {id : ReqId}
    {response : Response} (hout : out ∈ w.replies) (hencode : bridge.encode out = some (id, response))
    (hgone : id ∉ w.front.pending) :
    w.step bridge config (.take out) = some { w with replies := w.replies.erase out } := by
  simp [World.step, hout, World.decide, Gate.step, hencode, hgone]

/-! ## An admitted request is answered, with the store's reply or with `504`

An endless run of the path is `World.Run`. The path has no scheduler of its own, so what it is
trusted to do is a premise of each theorem, by name: the process does not restart
(`Run.Stays`), the ticker passes each deadline that stays armed (`Run.Expires`), the gate is
given each output of the relay that waits for it (`Run.Takes`), and what waits to leave leaves
(`Run.Leaves`). That the store answers is `Db.Answers`.

The measure of both theorems is the request's place on its way: its call waits to leave, is at
the store, its reply waits for the gate, its answer waits to leave. Each premise moves it one
place on, and the deadline cuts the way short. -/

namespace World

/-- An endless run of the path from its start: at each position an event enabled there, or
none. -/
structure Run (bridge : Bridge (Relay.sig Q A)) (config : GateConfig) where
  state : Nat → World Q A
  event : Nat → Option (World.Event Q A)
  init : state 0 = {}
  exec : ∀ n, match event n with
    | some ev => (state n).step bridge config ev = some (state (n + 1))
    | none => state (n + 1) = state n

namespace Run

variable (r : Run bridge config)

/-- The process does not restart. -/
def Stays : Prop := ∀ n, r.event n ≠ some .restart

/-- The ticker passes each deadline that stays armed. -/
def Expires : Prop :=
  ∀ n id, (∀ m, n ≤ m → id ∈ (r.state m).front.armed) →
    ∃ m, n ≤ m ∧ r.event m = some (.expire id)

/-- The gate is given each output of the relay that waits for it. -/
def Takes : Prop :=
  ∀ n out, (∀ m, n ≤ m → out ∈ (r.state m).replies) →
    ∃ m, n ≤ m ∧ r.event m = some (.take out)

/-- What waits to leave leaves: an answer is written, a call is made. -/
def Leaves : Prop :=
  ∀ n out, (∀ m, n ≤ m → out ∈ (r.state m).outbox) →
    ∃ m, n ≤ m ∧ r.event m = some (.output out)

end Run

-- `World.step` erases by the signature's decidable equality.
local instance : BEq ((ReqId × Response) ⊕ Relay.Out Q A) := instBEqOfDecidableEq

/-- What an act of the gate leaves for the gate to take: the relay's output on an input passed
on, where the bridge reads it as a response. -/
def waits (bridge : Bridge (Relay.sig Q A)) : Gate.Act (Relay.sig Q A) → Option (Relay.Out Q A)
  | .forward x => if Front.responds bridge (Relay.relay x) then some (Relay.relay x) else none
  | _ => none

/-- What an act of the gate leaves to go out: an answer, or the relay's output on an input
passed on, where the bridge reads it as no response. -/
def leaves (bridge : Bridge (Relay.sig Q A)) :
    Gate.Act (Relay.sig Q A) → Option ((ReqId × Response) ⊕ Relay.Out Q A)
  | .respond id response => some (.inl (id, response))
  | .forward x => if Front.responds bridge (Relay.relay x) then none else some (.inr (Relay.relay x))
  | _ => none

theorem foldl_act (acts : List (Gate.Act (Relay.sig Q A))) (w : World Q A) :
    acts.foldl (World.act bridge) w
      = { front := { pending := w.front.pending, armed := acts.foldl Front.arm w.front.armed }
          replies := w.replies ++ acts.filterMap (waits bridge)
          outbox := w.outbox ++ acts.filterMap (leaves bridge) } := by
  induction acts generalizing w with
  | nil => simp
  | cons a acts ih =>
    rw [List.foldl_cons, ih, List.foldl_cons, List.filterMap_cons, List.filterMap_cons]
    cases a with
    | forward x => simp only [World.act, World.relayed, waits, leaves]; split <;> simp [Front.arm]
    | _ => simp [World.act, waits, leaves, Front.arm]

/-- The path after the gate decides on `msg`, in closed form. -/
theorem decide_eq (w : World Q A) (msg : GateMsg (Relay.sig Q A)) :
    w.decide bridge config msg
      = { front :=
            { pending := (Gate.step bridge config Gate.acts w.front.pending msg).1
              armed := (Gate.step bridge config Gate.acts w.front.pending msg).2.foldl Front.arm
                w.front.armed }
          replies := w.replies
            ++ (Gate.step bridge config Gate.acts w.front.pending msg).2.filterMap (waits bridge)
          outbox := w.outbox
            ++ (Gate.step bridge config Gate.acts w.front.pending msg).2.filterMap
              (leaves bridge) } := by
  rw [World.decide, foldl_act]

theorem mem_decide_outbox {w : World Q A} {out : (ReqId × Response) ⊕ Relay.Out Q A}
    (h : out ∈ w.outbox) (msg : GateMsg (Relay.sig Q A)) :
    out ∈ (w.decide bridge config msg).outbox := by
  rw [decide_eq]
  exact List.mem_append_left _ h

theorem mem_decide_replies {w : World Q A} {out : Relay.Out Q A} (h : out ∈ w.replies)
    (msg : GateMsg (Relay.sig Q A)) : out ∈ (w.decide bridge config msg).replies := by
  rw [decide_eq]
  exact List.mem_append_left _ h

/-- What waits to leave waits until it leaves. -/
theorem outbox_stays {w w' : World Q A} {ev : World.Event Q A}
    {out : (ReqId × Response) ⊕ Relay.Out Q A} (hstep : w.step bridge config ev = some w')
    (hout : out ∈ w.outbox) (hev : ev ≠ .output out) (hrestart : ev ≠ .restart) :
    out ∈ w'.outbox := by
  cases ev with
  | arrive id request =>
    simp only [World.step, Option.some.injEq] at hstep
    exact hstep ▸ mem_decide_outbox hout _
  | expire id =>
    simp only [World.step] at hstep
    split at hstep
    · simp only [Option.some.injEq] at hstep
      subst hstep
      exact mem_decide_outbox (by exact hout) _
    · simp at hstep
  | input x =>
    simp only [World.step, Option.some.injEq] at hstep
    subst hstep
    simp only [World.relayed]
    split <;> simp [hout]
  | take out' =>
    simp only [World.step] at hstep
    split at hstep
    · simp only [Option.some.injEq] at hstep
      subst hstep
      exact mem_decide_outbox (by exact hout) _
    · simp at hstep
  | output out' =>
    simp only [World.step] at hstep
    split at hstep
    · simp only [Option.some.injEq] at hstep
      subst hstep
      exact (List.mem_erase_of_ne fun h => hev (by rw [h])).mpr hout
    · simp at hstep
  | restart => exact absurd rfl hrestart

/-- An output of the relay waits for the gate until the gate takes it. -/
theorem replies_stay {w w' : World Q A} {ev : World.Event Q A} {out : Relay.Out Q A}
    (hstep : w.step bridge config ev = some w') (hout : out ∈ w.replies) (hev : ev ≠ .take out)
    (hrestart : ev ≠ .restart) : out ∈ w'.replies := by
  cases ev with
  | arrive id request =>
    simp only [World.step, Option.some.injEq] at hstep
    exact hstep ▸ mem_decide_replies hout _
  | expire id =>
    simp only [World.step] at hstep
    split at hstep
    · simp only [Option.some.injEq] at hstep
      subst hstep
      exact mem_decide_replies (by exact hout) _
    · simp at hstep
  | input x =>
    simp only [World.step, Option.some.injEq] at hstep
    subst hstep
    simp only [World.relayed]
    split <;> simp [hout]
  | take out' =>
    simp only [World.step] at hstep
    split at hstep
    · simp only [Option.some.injEq] at hstep
      subst hstep
      exact mem_decide_replies ((List.mem_erase_of_ne fun h => hev (by rw [h])).mpr hout) _
    · simp at hstep
  | output out' =>
    simp only [World.step] at hstep
    split at hstep
    · simp only [Option.some.injEq] at hstep
      exact hstep ▸ hout
    · simp at hstep
  | restart => exact absurd rfl hrestart

/-- An event keeps what the front keeps: every waiting request has its deadline armed, and none
waits twice. -/
theorem step_inv {w w' : World Q A} {ev : World.Event Q A}
    (hstep : w.step bridge config ev = some w') (h : w.front.Inv) : w'.front.Inv := by
  cases ev with
  | arrive id request =>
    simp only [World.step, Option.some.injEq] at hstep
    subst hstep
    rw [decide_eq]
    exact Front.inv_step (bridge := bridge) (config := config) (.arrive id request) h
  | expire id =>
    simp only [World.step] at hstep
    split at hstep
    · simp only [Option.some.injEq] at hstep
      subst hstep
      rw [decide_eq]
      exact Front.inv_step (bridge := bridge) (config := config) (.expire id) h
    · simp at hstep
  | input x =>
    simp only [World.step, Option.some.injEq] at hstep
    subst hstep
    simp only [World.relayed]
    split <;> exact h
  | take out =>
    simp only [World.step] at hstep
    split at hstep
    · simp only [Option.some.injEq] at hstep
      subst hstep
      rw [decide_eq]
      exact Front.inv_step (bridge := bridge) (config := config) (.answer out) h
    · simp at hstep
  | output out =>
    simp only [World.step] at hstep
    split at hstep
    · simp only [Option.some.injEq] at hstep
      exact hstep ▸ h
    · simp at hstep
  | restart =>
    simp only [World.step, Option.some.injEq] at hstep
    exact hstep ▸ ⟨List.nodup_nil, fun _ h => nomatch h⟩

/-- A request stops waiting only as its deadline passes, answered `504`, or as the gate takes an
output of the relay that the bridge reads as a response to it, answered with that response. -/
theorem step_leaves {w w' : World Q A} {ev : World.Event Q A} {id : ReqId}
    (hstep : w.step bridge config ev = some w') (hrestart : ev ≠ .restart)
    (hin : id ∈ w.front.pending) (hout : id ∉ w'.front.pending) :
    (ev = .expire id ∧ .inl (id, timedOut) ∈ w'.outbox)
      ∨ ∃ out response, ev = .take out ∧ out ∈ w.replies ∧ bridge.encode out = some (id, response)
        ∧ .inl (id, response) ∈ w'.outbox := by
  cases ev with
  | arrive i request =>
    simp only [World.step, Option.some.injEq] at hstep
    subst hstep
    rw [decide_pending] at hout
    rcases Gate.step_leaves hin hout with ⟨h, -⟩ | ⟨_, _, h, -⟩ <;> cases h
  | expire i =>
    simp only [World.step] at hstep
    split at hstep
    · simp only [Option.some.injEq] at hstep
      subst hstep
      rw [decide_pending] at hout
      rcases Gate.step_leaves hin hout with ⟨h, hacts⟩ | ⟨_, _, h, -⟩ <;> cases h
      exact .inl ⟨rfl, by rw [decide_eq, hacts]; simp [leaves]⟩
    · simp at hstep
  | input x =>
    simp only [World.step, Option.some.injEq] at hstep
    subst hstep
    simp only [World.relayed] at hout
    split at hout <;> exact absurd hin hout
  | take out =>
    simp only [World.step] at hstep
    split at hstep
    · next hmem =>
      simp only [Option.some.injEq] at hstep
      subst hstep
      rw [decide_pending] at hout
      rcases Gate.step_leaves hin hout with ⟨h, -⟩ | ⟨_, response, h, hencode, hacts⟩ <;> cases h
      exact .inr ⟨out, response, rfl, hmem, hencode, by rw [decide_eq, hacts]; simp [leaves]⟩
    · simp at hstep
  | output out =>
    simp only [World.step] at hstep
    split at hstep
    · simp only [Option.some.injEq] at hstep
      subst hstep
      exact absurd hin hout
    · simp at hstep
  | restart => exact absurd rfl hrestart

/-- A request starts to wait only as the gate admits it, and then its call waits to leave. -/
theorem step_enters (hreads : Reads bridge) {w w' : World Q A} {ev : World.Event Q A} {id : ReqId}
    (hstep : w.step bridge config ev = some w') (hnew : id ∉ w.front.pending)
    (hin : id ∈ w'.front.pending) : ∃ q, .inr (.call ⟨id, q⟩) ∈ w'.outbox := by
  cases ev with
  | arrive i request =>
    simp only [World.step, Option.some.injEq] at hstep
    subst hstep
    rw [decide_pending] at hin
    obtain ⟨_, x, h, hdecode, hacts⟩ := Gate.step_enters hnew hin
    cases h
    obtain ⟨q, rfl⟩ := hreads.request _ _ _ hdecode
    exact ⟨q, by rw [decide_eq, hacts]; simp [leaves, Front.responds, Relay.relay, hreads.call]⟩
  | expire i =>
    simp only [World.step] at hstep
    split at hstep
    · simp only [Option.some.injEq] at hstep
      subst hstep
      rw [decide_pending] at hin
      obtain ⟨_, _, h, -⟩ := Gate.step_enters hnew hin
      cases h
    · simp at hstep
  | input x =>
    simp only [World.step, Option.some.injEq] at hstep
    subst hstep
    simp only [World.relayed] at hin
    split at hin <;> exact absurd hin hnew
  | take out =>
    simp only [World.step] at hstep
    split at hstep
    · simp only [Option.some.injEq] at hstep
      subst hstep
      rw [decide_pending] at hin
      obtain ⟨_, _, h, -⟩ := Gate.step_enters hnew hin
      cases h
    · simp at hstep
  | output out =>
    simp only [World.step] at hstep
    split at hstep
    · simp only [Option.some.injEq] at hstep
      subst hstep
      exact absurd hin hnew
    · simp at hstep
  | restart =>
    simp only [World.step, Option.some.injEq] at hstep
    subst hstep
    exact nomatch hin

/-- With a bridge that reads the relay, the gate's own decisions leave nothing for it to take:
what it passes on is a request, whose relay is a call. -/
theorem decide_replies (hreads : Reads bridge) (w : World Q A) (msg : GateMsg (Relay.sig Q A)) :
    (w.decide bridge config msg).replies = w.replies := by
  rw [decide_eq]
  suffices h : (Gate.step bridge config Gate.acts w.front.pending msg).2.filterMap (waits bridge)
      = [] by simp [h]
  refine List.filterMap_eq_nil_iff.mpr fun a ha => ?_
  cases a with
  | forward x =>
    obtain ⟨id, request, -, hdecode⟩ := Gate.step_forwards ha
    obtain ⟨q, rfl⟩ := hreads.request _ _ _ hdecode
    simp [waits, Front.responds, Relay.relay, hreads.call]
  | _ => rfl

/-- An output of the relay that waits for the gate is the relay of a reply of the store that
came in. -/
theorem step_replies (hreads : Reads bridge) {w w' : World Q A} {ev : World.Event Q A}
    {out : Relay.Out Q A} (hstep : w.step bridge config ev = some w') (hout : out ∈ w'.replies) :
    out ∈ w.replies ∨ ∃ reply, ev = .input (.store reply) ∧ out = Relay.relay (.store reply) := by
  cases ev with
  | arrive i request =>
    simp only [World.step, Option.some.injEq] at hstep
    subst hstep
    exact .inl (decide_replies hreads w _ ▸ hout)
  | expire i =>
    simp only [World.step] at hstep
    split at hstep
    · simp only [Option.some.injEq] at hstep
      subst hstep
      rw [decide_replies hreads] at hout
      exact .inl hout
    · simp at hstep
  | input x =>
    simp only [World.step, Option.some.injEq] at hstep
    subst hstep
    simp only [World.relayed] at hout
    split at hout
    · next hresponds =>
      rcases List.mem_append.mp hout with h | h
      · exact .inl h
      · cases x with
        | request id q => simp [Front.responds, Relay.relay, hreads.call] at hresponds
        | store reply => exact .inr ⟨reply, rfl, List.mem_singleton.mp h⟩
    · exact .inl hout
  | take out' =>
    simp only [World.step] at hstep
    split at hstep
    · simp only [Option.some.injEq] at hstep
      subst hstep
      rw [decide_replies hreads] at hout
      exact .inl (List.mem_of_mem_erase hout)
    · simp at hstep
  | output out' =>
    simp only [World.step] at hstep
    split at hstep
    · simp only [Option.some.injEq] at hstep
      subst hstep
      exact .inl hout
    · simp at hstep
  | restart =>
    simp only [World.step, Option.some.injEq] at hstep
    subst hstep
    exact nomatch hout

namespace Run

variable {r : Run bridge config} {n : Nat}

theorem step_some {ev : World.Event Q A} (h : r.event n = some ev) :
    (r.state n).step bridge config ev = some (r.state (n + 1)) := by
  simpa [h] using r.exec n

theorem step_none (h : r.event n = none) : r.state (n + 1) = r.state n := by
  simpa [h] using r.exec n

/-- What holds at `n` and every event from `n` on keeps, holds from `n` on. -/
theorem kept {P : World Q A → Prop} (h : P (r.state n))
    (keep : ∀ m ev, n ≤ m → r.event m = some ev → P (r.state m) → P (r.state (m + 1)))
    (m : Nat) (hm : n ≤ m) : P (r.state m) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hm
  clear hm
  induction j with
  | zero => exact h
  | succ j ih =>
    cases hev : r.event (n + j) with
    | none => exact step_none hev ▸ ih
    | some ev => exact keep _ ev (Nat.le_add_right n j) hev ih

/-- What waits to leave leaves. -/
theorem outbox_leaves (hstays : r.Stays) (hleaves : r.Leaves)
    {out : (ReqId × Response) ⊕ Relay.Out Q A} (hout : out ∈ (r.state n).outbox) :
    ∃ m, n ≤ m ∧ r.event m = some (.output out) := by
  refine Classical.byContradiction fun hnever => hnever (hleaves n out ?_)
  exact kept (P := fun w => out ∈ w.outbox) hout fun m ev hm hev h =>
    outbox_stays (step_some hev) h (fun e => hnever ⟨m, hm, e ▸ hev⟩) fun e => hstays m (e ▸ hev)

/-- An output of the relay that waits for the gate is given to it. -/
theorem replies_taken (hstays : r.Stays) (htakes : r.Takes) {out : Relay.Out Q A}
    (hout : out ∈ (r.state n).replies) : ∃ m, n ≤ m ∧ r.event m = some (.take out) := by
  refine Classical.byContradiction fun hnever => hnever (htakes n out ?_)
  exact kept (P := fun w => out ∈ w.replies) hout fun m ev hm hev h =>
    replies_stay (step_some hev) h (fun e => hnever ⟨m, hm, e ▸ hev⟩) fun e => hstays m (e ▸ hev)

theorem inv (r : Run bridge config) (n : Nat) : (r.state n).front.Inv := by
  induction n with
  | zero => exact r.init ▸ ⟨List.nodup_nil, fun _ h => nomatch h⟩
  | succ n ih =>
    cases hev : r.event n with
    | none => exact step_none hev ▸ ih
    | some ev => exact step_inv (step_some hev) ih

/-- Every output of the relay that waits for the gate is the relay of a reply of the store that
came in before. -/
theorem replies_replied (hreads : Reads bridge) (r : Run bridge config) (n : Nat) :
    ∀ out ∈ (r.state n).replies, ∃ reply k, k < n ∧ r.event k = some (.input (.store reply))
      ∧ out = Relay.relay (.store reply) := by
  induction n with
  | zero => exact fun out hout => nomatch (r.init ▸ hout : out ∈ ({} : World Q A).replies)
  | succ n ih =>
    intro out hout
    cases hev : r.event n with
    | none =>
      obtain ⟨reply, k, hk, h⟩ := ih out (step_none hev ▸ hout)
      exact ⟨reply, k, by omega, h⟩
    | some ev =>
      rcases step_replies hreads (step_some hev) hout with h | ⟨reply, rfl, rfl⟩
      · obtain ⟨reply, k, hk, h⟩ := ih out h
        exact ⟨reply, k, by omega, h⟩
      · exact ⟨reply, n, by omega, hev, rfl⟩

/-- A request that waits stops waiting, where the ticker passes each deadline: at some later
position an event takes it off the waiting list. -/
theorem pending_leaves (hticker : r.Expires) {id : ReqId} (hid : id ∈ (r.state n).front.pending) :
    ∃ k, n ≤ k ∧ id ∈ (r.state k).front.pending ∧ id ∉ (r.state (k + 1)).front.pending := by
  refine Classical.byContradiction fun hnever => ?_
  have hwaits : ∀ m, n ≤ m → id ∈ (r.state m).front.pending :=
    kept (P := fun w => id ∈ w.front.pending) hid fun m _ hm _ h =>
      Classical.byContradiction fun hgone => hnever ⟨m, hm, h, hgone⟩
  obtain ⟨m, hm, hev⟩ := hticker n id fun m hm => (r.inv m).2 id (hwaits m hm)
  obtain ⟨w', hstep, -, hgone⟩ := World.expire_answers (bridge := bridge) (config := config)
    ((r.inv m).2 id (hwaits m hm)) (hwaits m hm) (r.inv m).1
  rw [step_some hev, Option.some.injEq] at hstep
  exact hgone (hstep ▸ hwaits (m + 1) (by omega))

/-- **A request that waits is answered, with the store's reply or with `504`.** In an endless
run of the path in which the process does not restart, the ticker passes each deadline that
stays armed and what waits to leave leaves, a request that waits has an answer handed over at a
later position. The answer is the bridge's reading of a reply of the store under the request's
id that came in before, or it is `504` and the request's deadline passed before. -/
theorem pending_answered (hreads : Reads bridge) (hstays : r.Stays) (hticker : r.Expires)
    (hleaves : r.Leaves) {id : ReqId} (hid : id ∈ (r.state n).front.pending) :
    ∃ m response, n ≤ m ∧ r.event m = some (.output (.inl (id, response))) ∧
      ((∃ reply k, k < m ∧ r.event k = some (.input (.store reply)) ∧ reply.id = id
          ∧ bridge.encode (Relay.relay (.store reply)) = some (id, response))
        ∨ (response = timedOut ∧ ∃ k, n ≤ k ∧ k < m ∧ r.event k = some (.expire id))) := by
  obtain ⟨k, hk, hin, hgone⟩ := pending_leaves hticker hid
  cases hev : r.event k with
  | none => exact absurd (step_none hev ▸ hin) hgone
  | some ev =>
    rcases step_leaves (step_some hev) (fun h => hstays k (h ▸ hev)) hin hgone with
      ⟨rfl, hout⟩ | ⟨out, response, rfl, hmem, hencode, hout⟩
    · obtain ⟨m, hm, htaken⟩ := outbox_leaves hstays hleaves hout
      exact ⟨m, timedOut, by omega, htaken, .inr ⟨rfl, k, hk, by omega, hev⟩⟩
    · obtain ⟨m, hm, htaken⟩ := outbox_leaves hstays hleaves hout
      obtain ⟨reply, j, hj, hcame, rfl⟩ := replies_replied hreads r k out hmem
      obtain ⟨response', hreply⟩ := hreads.reply reply
      have hsame : reply.id = id := by
        rw [hreply] at hencode
        exact (Prod.mk.inj (Option.some.inj hencode)).1
      exact ⟨m, response, by omega, htaken, .inl ⟨reply, j, by omega, hcame, hsame, hencode⟩⟩

/-- **The store's reply to an admitted request reaches the gate.** In an endless run of the path
in which the process does not restart, the store answers every call, the gate is given each
output of the relay that waits for it and what waits to leave leaves, a request that starts to
wait at position `n` has a reply of the store under its id come in later, and the gate takes the
relay of that reply later still. If the request still waits then, the answer handed over after
is the bridge's reading of that reply. -/
theorem admitted_replied (hreads : Reads bridge) (hstays : r.Stays) (htakes : r.Takes)
    (hleaves : r.Leaves)
    (hstore : Db.Answers (port (Q := Q) (A := A)) fun n => (r.event n).bind World.Event.visible)
    {id : ReqId} (hnew : id ∉ (r.state n).front.pending)
    (hin : id ∈ (r.state (n + 1)).front.pending) :
    ∃ reply k m, n < k ∧ k < m ∧ reply.id = id ∧ r.event k = some (.input (.store reply))
      ∧ r.event m = some (.take (Relay.relay (.store reply)))
      ∧ (id ∈ (r.state m).front.pending → ∃ response m', m < m'
        ∧ bridge.encode (Relay.relay (.store reply)) = some (id, response)
        ∧ r.event m' = some (.output (.inl (id, response)))) := by
  cases hev : r.event n with
  | none => exact absurd (step_none hev ▸ hin) hnew
  | some ev =>
    obtain ⟨q, hcall⟩ := step_enters hreads (step_some hev) hnew hin
    obtain ⟨m₁, hm₁, hleft⟩ := outbox_leaves hstays hleaves hcall
    obtain ⟨k, result, hk, hseen⟩ := hstore m₁ (.inr (.call ⟨id, q⟩)) ⟨id, q⟩
      (by simp [hleft, World.Event.visible]) rfl
    have hcame : r.event k = some (.input (.store ⟨id, result⟩)) := by
      cases hevk : r.event k with
      | none => simp [hevk] at hseen
      | some ev' => cases ev' <;> simp_all [World.Event.visible, port]
    obtain ⟨response, hread⟩ := hreads.reply ⟨id, result⟩
    have hwaits : Relay.relay (.store ⟨id, result⟩) ∈ (r.state (k + 1)).replies := by
      have hstep := step_some hcame
      simp only [World.step, Option.some.injEq] at hstep
      rw [← hstep]
      simp [World.relayed, Front.responds, hread]
    obtain ⟨m, hm, htaken⟩ := replies_taken hstays htakes hwaits
    refine ⟨⟨id, result⟩, k, m, by omega, by omega, rfl, hcame, htaken, fun hwaiting => ?_⟩
    have hstep := step_some htaken
    simp only [World.step] at hstep
    split at hstep
    · simp only [Option.some.injEq] at hstep
      have hout : .inl (id, response) ∈ (r.state (m + 1)).outbox := by
        rw [← hstep, decide_eq, Gate.step_answers hwaiting hread]
        simp [leaves]
      obtain ⟨m', hm', hleft'⟩ := outbox_leaves hstays hleaves hout
      exact ⟨response, m', by omega, hread, hleft'⟩
    · simp at hstep

end Run

end World

end Lanes.Http.Direct
