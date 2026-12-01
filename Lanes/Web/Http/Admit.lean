/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Web.Http.Front
public import Std.Data.TreeSet.Basic

/-!
The gate off the runtime's hot path. The gate's decisions are `Gate.step`, and they need
not be made by an actor: the server makes them where a request arrives, with the waiting list in
its own memory, and hands the runtime only what the gate admitted. The runtime then runs
`admitted sys bridge`: `sys` itself, with no actor that every request goes through.

`Gate.Act` is what the gate does, as data, so the server and `Loopback` perform the same
decisions. `Gate.admit` and `Gate.receive` are `Gate.step` on an arrival and on an answer with
`decode` and `encode` taken out, so that the server runs those outside its lock.
`Gate.Pending` is the waiting list as an ordered set, which the server keeps: its `admit`,
`receive` and `expire` cost time logarithmic in the requests waiting, and decide what the gate
decides on a list of the same ids (`Gate.Pending.admit_holds`, in `Lanes.Web.Http.AdmitSound`).

A request the gate admitted reaches the runtime as `(id, request)`, and is decoded again there.
A request that does not decode there goes to `.inl ()`, an actor that does nothing; the gate
admits only requests that decode, so none does.

`Lanes.Web.Http.AdmitSound` proves that a run of the server's front with the runtime is a run of
`served sys`, with the same answers, and that the gate's theorems hold of the front.
-/

@[expose] public section

namespace Lanes.Http

variable {σ : Signature}

/-- What the gate does, as data: answer a request, pass an input on, arm or disarm a request's
deadline. -/
inductive Gate.Act (σ : Signature) where
  | respond (id : ReqId) (response : Response)
  | forward (x : σ.In)
  | arm (id : ReqId)
  | disarm (id : ReqId)

def Gate.acts : Gate.Effects σ (Gate.Act σ) := ⟨.respond, .forward, .arm, .disarm⟩

/-- The gate's decision on the arrival of `id`, given what `decode` made of the request. -/
def Gate.admit {E : Type} (config : GateConfig) (does : Gate.Effects σ E) (pending : List ReqId)
    (id : ReqId) (decoded : Except Response σ.In) : List ReqId × List E :=
  if id ∈ pending then (pending, [])
  else if pending.length ≥ config.maxPending then (pending, [does.respond id busy])
  else
    match decoded with
    | .error response => (pending, [does.respond id response])
    | .ok x => (id :: pending, [does.forward x, does.arm id])

/-- The gate's decision on an answer the system gave, once `encode` has read it as a response. -/
def Gate.receive {E : Type} (does : Gate.Effects σ E) (pending : List ReqId)
    (answer : ReqId × Response) : List ReqId × List E :=
  if answer.1 ∈ pending then (pending.erase answer.1, [does.disarm answer.1, does.respond answer.1 answer.2])
  else (pending, [])

/-- An answer to an id the gate is not waiting on leaves it as it was and does nothing, so the
server may take it elsewhere: to the connection that switched protocols under that id. -/
theorem Gate.receive_absent {E : Type} (does : Gate.Effects σ E) (pending : List ReqId)
    {id : ReqId} (h : id ∉ pending) (response : Response) :
    Gate.receive does pending (id, response) = (pending, []) := by
  simp [Gate.receive, h]

theorem Gate.step_arrive_eq {E : Type} (bridge : Bridge σ) (config : GateConfig)
    (does : Gate.Effects σ E) (pending : List ReqId) (id : ReqId) (request : Request) :
    Gate.step bridge config does pending (.arrive id request)
      = Gate.admit config does pending id (bridge.decode id request) := rfl

theorem Gate.step_answer_eq {E : Type} (bridge : Bridge σ) (config : GateConfig)
    (does : Gate.Effects σ E) (pending : List ReqId) (out : σ.Out) :
    Gate.step bridge config does pending (.answer out)
      = match bridge.encode out with
        | some answer => Gate.receive does pending answer
        | none => (pending, []) := by
  simp only [Gate.step, Gate.receive]
  split <;> simp_all

/-- A request the gate does not pass on, as busy or as `decode` answers it, leaves the waiting
list as it was. -/
theorem Gate.admit_refused (config : GateConfig) (pending : List ReqId) (id : ReqId)
    (decoded : Except Response σ.In)
    (h : ∀ x, Gate.Act.forward x ∉ (Gate.admit config Gate.acts pending id decoded).2) :
    (Gate.admit config Gate.acts pending id decoded).1 = pending := by
  cases decoded with
  | error r => simp only [Gate.admit]; split <;> (try split) <;> rfl
  | ok x =>
    simp only [Gate.admit] at h ⊢
    split
    · rfl
    · split
      · rfl
      · exact absurd (by simp_all [Gate.acts]) (h x)

/-! ## The waiting list as a set -/

abbrev Gate.Pending := Std.TreeSet ReqId

def Gate.Pending.admit {E : Type} (config : GateConfig) (does : Gate.Effects σ E) (pending : Gate.Pending)
    (id : ReqId) (decoded : Except Response σ.In) : Gate.Pending × List E :=
  if id ∈ pending then (pending, [])
  else if pending.size ≥ config.maxPending then (pending, [does.respond id busy])
  else
    match decoded with
    | .error response => (pending, [does.respond id response])
    | .ok x => (pending.insert id, [does.forward x, does.arm id])

def Gate.Pending.receive {E : Type} (does : Gate.Effects σ E) (pending : Gate.Pending)
    (answer : ReqId × Response) : Gate.Pending × List E :=
  if answer.1 ∈ pending then
    (pending.erase answer.1, [does.disarm answer.1, does.respond answer.1 answer.2])
  else (pending, [])

def Gate.Pending.expire {E : Type} (does : Gate.Effects σ E) (pending : Gate.Pending) (id : ReqId) :
    Gate.Pending × List E :=
  if id ∈ pending then (pending.erase id, [does.respond id timedOut]) else (pending, [])

/-! ## The system the runtime runs -/

/-- One actor, `()`, that takes a message and does nothing. -/
abbrev sinkSig : Signature where
  Id := Unit
  Msg _ := Unit
  In := Unit
  Out := Empty

def sink : System sinkSig where
  State _ := Unit
  actor _ :=
    { init := ()
      step s _ := (s, [])
      recover s := (s, [])
      fresh _ := true
      fresh_recover _ _ _ := rfl }
  accept _ := ⟨(), ()⟩

/-- Where an input of the runtime goes: a request to the actor `decode` names, or to the sink if
it no longer decodes; any other input to `sys` as it is. -/
def admitInput (bridge : Bridge σ) : (ReqId × Request) ⊕ σ.In → Unit ⊕ σ.In
  | .inl (id, request) =>
    match bridge.decode id request with
    | .ok x => .inr x
    | .error _ => .inl ()
  | .inr x => .inr x

def admitOutput : Empty ⊕ σ.Out → Option σ.Out
  | .inl e => e.elim
  | .inr out => some out

abbrev admittedFrontedSig (σ : Signature) : Signature :=
  (joinSig sinkSig σ).withIO ((ReqId × Request) ⊕ σ.In) σ.Out

/-- What the runtime runs behind the server's front when its system also takes inputs from
outside (`serveActors`'s `onStart`): the requests the gate admitted, and inputs that are no
request, go to `sys`; every output of `sys` comes out, for the front to read. -/
abbrev admittedFronted (sys : System σ) (bridge : Bridge σ) : System (admittedFrontedSig σ) :=
  (sink.join sys).filterMapIO (admitInput bridge) admitOutput

abbrev admittedSig (σ : Signature) : Signature :=
  (admittedFrontedSig σ).withIO (ReqId × Request) σ.Out

/-- What the runtime runs behind the server's front when only requests come in. -/
abbrev admitted (sys : System σ) (bridge : Bridge σ) : System (admittedSig σ) :=
  (admittedFronted sys bridge).filterMapIO .inl some

end Lanes.Http
