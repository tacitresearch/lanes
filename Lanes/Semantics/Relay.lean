/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Proof.Outputs
public import Lanes.Semantics.Front
public import Lanes.Web.Http.DirectSound

/-!
# The relay behind the gate answers with the store's reply

An application whose logic is a handler is `fronted (Relay.system Q A) bridge config`: the gate
joined to the relay, with the store outside. `Lanes.Semantics.Front` proves that a request the
gate admits is answered, whatever is behind the gate. This file proves what the answer is, and
that the store's reply gets to the gate. Both are of fair runs (`System.Run.Fair`) in which the
process does not restart, for a bridge that reads the relay (`Direct.Reads`).

- **What the answer is** (`fronted_pending_answered`). A request that waits is answered with the
  bridge's reading of a reply of the store under its id that came in before, or with `504` after
  the timer of its deadline fired. The gate must not crash. No premise about the store is
  needed: fairness fires the deadline of a request that no reply reaches.
- **The reply gets to the gate** (`fronted_admitted_replied`). Where the store answers every
  call (`Db.Answers`), a request that starts to wait has a reply of the store under its id come
  in, and the gate is handed the relay of that reply. A request that still waits then is
  answered with the bridge's reading of it. So only a deadline that fires first makes the answer
  `504`. Neither actor may crash, and the three links on the way must lose nothing: gate to
  relay, store to relay, relay to gate.

The measure of the second is the request's place on its way: in flight to the relay, its call
waiting to leave, at the store, its reply in flight to the relay, the relay's answer in flight
to the gate. Fairness moves it on within the system (`System.Run.Fair.handled`,
`System.Run.Fair.output_taken`), and `Db.Answers` moves it on at the store.

A reply is the store's because it came in as an input: what the gate passes on is a request,
whose relay is a call, so an answer in flight to the gate is the relay of an input from outside
(`told`, by the rule of `Outside.Beside` along a run, `System.Run.beside_heard`).

The ids are the gate's: a reply under an id answers the request that waits under it. With the
server's ids, used once each, that is the reply to the request's own call.
-/

@[expose] public section

namespace Lanes.Db.Relay

open Lanes.Http

variable {Q A : Type} [DecidableEq Q] [DecidableEq A] {bridge : Bridge (sig Q A)}
  {config : GateConfig} {env : EnvModel (frontedSig (sig Q A))}

/-! ## What a step does to the gate -/

/-- `c'` is `c` after the gate handled `msg`: the waiting list is what the gate decided, its
answers wait to leave, and what it passed on is on its way to the relay. -/
private structure Decided (c c' : SysState (fronted (system Q A) bridge config))
    (msg : GateMsg (sig Q A)) : Prop where
  pending : (c'.state (.inl ()) : List ReqId)
    = (Gate.step bridge config Gate.acts (c.state (.inl ())) msg).1
  outbox : c'.outbox = c.outbox ++ Effect.emits
    ((Gate.step bridge config Gate.acts (c.state (.inl ())) msg).2.flatMap (Direct.gateEff config))
  forward : ∀ x, .forward x ∈ (Gate.step bridge config Gate.acts (c.state (.inl ())) msg).2 →
    (⟨some (.inl ()), .inr (), x⟩ : Envelope (frontedSig (sig Q A))) ∈ c'.net

private theorem decided_handle (c c₀ : SysState (fronted (system Q A) bridge config))
    (hstate : c₀.state = c.state) (houtbox : c₀.outbox = c.outbox) (msg : GateMsg (sig Q A))
    (src : Sender (Unit ⊕ Unit)) : Decided c (c₀.handle env (.inl ()) msg src) msg where
  pending := by rw [SysState.handle_state, update_self, Direct.gate_step, hstate]
  outbox := by rw [SysState.handle, SysState.settle_outbox_eq, Direct.gate_step, hstate, houtbox]
  forward x hx := by
    rw [SysState.handle, Direct.gate_step, hstate]
    exact SysState.mem_net_settle_of_sends (Effect.mem_sends.mpr ⟨rfl,
      List.mem_flatMap.mpr ⟨_, hx, by simp [Direct.gateEff]⟩⟩) (by simp)

/-- The gate handles `msg` in the event `ev` from `c`: from flight, or as a timer that fires. -/
private def Handles (c : SysState (fronted (system Q A) bridge config))
    (ev : Event (frontedSig (sig Q A))) (msg : GateMsg (sig Q A)) : Prop :=
  (∃ src, (⟨src, .inl (), msg⟩ : Envelope (frontedSig (sig Q A))) ∈ c.net
      ∧ (ev = .deliver ⟨src, .inl (), msg⟩ ∨ ev = .duplicate ⟨src, .inl (), msg⟩))
    ∨ (msg ∈ c.timers (.inl ()) ∧ ev = .timeout (.inl ()) msg)

/-- A step changes the gate's waiting list only as the gate handles a message, where the process
does not restart. -/
private theorem step_gate (hrestart : env.mayRestart = false)
    {c c' : SysState (fronted (system Q A) bridge config)} {ev : Event (frontedSig (sig Q A))}
    (hstep : c.step env ev = some c')
    (hne : (c'.state (.inl ()) : List ReqId) ≠ c.state (.inl ())) :
    ∃ msg, Handles c ev msg ∧ Decided c c' msg := by
  cases ev with
  | input x =>
    obtain rfl := SysState.step_input.mp hstep
    exact absurd rfl hne
  | deliver e | duplicate e =>
    obtain ⟨he, c₀, hstate, houtbox, rfl⟩ := SysState.step_handed (e := e) (by simp) hstep
    obtain ⟨src, ⟨⟩ | ⟨⟩, msg⟩ := e
    · exact ⟨msg, .inl ⟨src, he, by simp⟩, decided_handle c c₀ hstate houtbox msg _⟩
    · refine absurd ?_ hne
      rw [Direct.handle_relay, ← hstate]
      split <;> rfl
  | drop e =>
    obtain ⟨-, -, rfl⟩ := SysState.step_drop.mp hstep
    exact absurd rfl hne
  | timeout i msg =>
    obtain ⟨-, hmem, rfl⟩ := SysState.step_timeout.mp hstep
    rcases i with ⟨⟩ | ⟨⟩
    · exact ⟨msg, .inr ⟨hmem, rfl⟩, by apply decided_handle <;> rfl⟩
    · refine absurd ?_ hne
      rw [Direct.handle_relay]
      split <;> rfl
  | output out =>
    obtain ⟨-, rfl⟩ := SysState.step_output.mp hstep
    exact absurd rfl hne
  | crash i =>
    obtain ⟨-, -, rfl⟩ := SysState.step_crash.mp hstep
    exact absurd rfl hne
  | start i =>
    obtain ⟨-, -, rfl⟩ := SysState.step_start.mp hstep
    refine absurd ?_ hne
    rw [SysState.startActor_state]
    rcases i with ⟨⟩ | ⟨⟩
    · rw [update_self]
      rfl
    · rfl
  | restart => simp [SysState.step_restart_of_noRestarts hrestart] at hstep
  | tick m =>
    obtain rfl := SysState.step_tick.mp hstep
    exact absurd rfl hne

/-! ## Where an answer on its way to the gate comes from -/

/-- Where a message in flight comes from, `d` being the inputs so far. To the gate: an arrival,
or an answer that is the relay of a reply that came in, and never a deadline. To the relay: a
request, or an input that came in. -/
private def Flies (d : List ((ReqId × Request) ⊕ In Q A)) :
    (i : Unit ⊕ Unit) → (frontedSig (sig Q A)).Msg i → Prop
  | .inl (), .arrive _ _ => True
  | .inl (), .answer out => ∃ reply, .inr (.store reply) ∈ d ∧ out = relay (.store reply)
  | .inl (), .expire _ => False
  | .inr (), x => (∃ id q, x = In.request id q) ∨ .inr x ∈ d

/-- The gate's timers are deadlines, and the relay has none. -/
private def Ticks : (i : Unit ⊕ Unit) → (frontedSig (sig Q A)).Msg i → Prop
  | .inl (), .expire _ => True
  | _, _ => False

private def Told (c : SysState (fronted (system Q A) bridge config))
    (d : List ((ReqId × Request) ⊕ In Q A)) : Prop :=
  (∀ e ∈ c.net, Flies d e.dst e.msg) ∧ ∀ i, ∀ msg ∈ c.timers i, Ticks i msg

private theorem Flies.mono {d d' : List ((ReqId × Request) ⊕ In Q A)} (hd : ∀ x ∈ d, x ∈ d')
    {i : Unit ⊕ Unit} {msg : (frontedSig (sig Q A)).Msg i} (h : Flies d i msg) : Flies d' i msg := by
  rcases i with ⟨⟩ | ⟨⟩
  · cases msg with
    | arrive _ _ => trivial
    | answer out =>
      obtain ⟨reply, hreply, rfl⟩ := h
      exact ⟨reply, hd _ hreply, rfl⟩
    | expire _ => exact h
  · exact h.imp_right (hd _)

private theorem Told.below {c c' : SysState (fronted (system Q A) bridge config)}
    {d : List ((ReqId × Request) ⊕ In Q A)} (h : Told c d) (hbelow : c'.Below c) : Told c' d :=
  ⟨fun e he => h.1 e (hbelow.net e he), fun i msg hmsg => h.2 i msg (hbelow.timers i msg hmsg)⟩

private theorem Told.recover {c : SysState (fronted (system Q A) bridge config)}
    {d : List ((ReqId × Request) ⊕ In Q A)} (h : Told c d) (i : Unit ⊕ Unit) (t : Moment) :
    Told (c.grow i (((fronted (system Q A) bridge config).actor i).recoverAt t (c.state i))) d := by
  rcases i with ⟨⟩ | ⟨⟩
  · refine ⟨fun e he => ?_, fun j m hm => ?_⟩
    · rcases SysState.mem_grow_net.mp he with he | ⟨-, hsend⟩
      · exact h.1 e he
      · rw [Direct.gate_recover] at hsend
        simp at hsend
    · rcases SysState.mem_grow_timers.mp hm with hm | ⟨rfl, delay, hafter⟩
      · exact h.2 j m hm
      · rw [Direct.gate_recover] at hafter
        obtain ⟨id, -, hafter⟩ := List.mem_map.mp hafter
        cases hafter
        trivial
  · refine ⟨fun e he => ?_, fun j m hm => ?_⟩
    · rcases SysState.mem_grow_net.mp he with he | ⟨-, hsend⟩
      · exact h.1 e he
      · exact nomatch hsend
    · rcases SysState.mem_grow_timers.mp hm with hm | ⟨rfl, delay, hafter⟩
      · exact h.2 j m hm
      · exact nomatch hafter

/-- What the gate's step puts in flight and arms: requests to the relay, and deadlines. -/
private theorem Told.gate_step (hreads : Direct.Reads bridge)
    {c : SysState (fronted (system Q A) bridge config)} {d : List ((ReqId × Request) ⊕ In Q A)}
    (h : Told c d) (ctx : Ctx (Unit ⊕ Unit)) (msg : GateMsg (sig Q A)) :
    Told (c.grow (.inl ()) (((fronted (system Q A) bridge config).actor (.inl ())).stepAt ctx
      (c.state (.inl ())) msg)) d := by
  rw [Direct.gate_step]
  refine ⟨fun e he => ?_, fun j m hm => ?_⟩
  · rcases SysState.mem_grow_net.mp he with he | ⟨-, hsend⟩
    · exact h.1 e he
    · obtain ⟨a, ha, hsend⟩ := List.mem_flatMap.mp hsend
      obtain ⟨src, dst, m⟩ := e
      cases a with
      | forward x =>
        simp only [Direct.gateEff, List.mem_singleton] at hsend
        cases hsend
        obtain ⟨id, request, -, hdecode⟩ := Gate.step_forwards ha
        obtain ⟨q, rfl⟩ := hreads.request _ _ _ hdecode
        exact .inl ⟨_, _, rfl⟩
      | _ => simp [Direct.gateEff] at hsend
  · rcases SysState.mem_grow_timers.mp hm with hm | ⟨rfl, delay, hafter⟩
    · exact h.2 j m hm
    · obtain ⟨a, ha, hafter⟩ := List.mem_flatMap.mp hafter
      cases a with
      | arm id =>
        simp only [Direct.gateEff, List.mem_singleton] at hafter
        cases hafter
        trivial
      | _ => simp [Direct.gateEff] at hafter

/-- What the relay's step puts in flight: to the gate, its relay of a reply that came in. -/
private theorem Told.relay_step (hreads : Direct.Reads bridge)
    {c : SysState (fronted (system Q A) bridge config)} {d : List ((ReqId × Request) ⊕ In Q A)}
    (h : Told c d) (ctx : Ctx (Unit ⊕ Unit)) {x : In Q A} (hfrom : Flies d (.inr ()) x) :
    Told (c.grow (.inr ()) (((fronted (system Q A) bridge config).actor (.inr ())).stepAt ctx
      (c.state (.inr ())) x)) d := by
  rw [Direct.relay_step]
  refine ⟨fun e he => ?_, fun j m hm => ?_⟩
  · rcases SysState.mem_grow_net.mp he with he | ⟨-, hsend⟩
    · exact h.1 e he
    · obtain ⟨src, dst, m⟩ := e
      split at hsend
      · next hresponds =>
        simp only [List.mem_singleton] at hsend
        cases hsend
        rcases hfrom with ⟨id, q, rfl⟩ | hcame
        · simp [Front.responds, relay, hreads.call] at hresponds
        · cases x with
          | request id q => simp [Front.responds, relay, hreads.call] at hresponds
          | store reply => exact ⟨reply, hcame, rfl⟩
      · simp at hsend
  · rcases SysState.mem_grow_timers.mp hm with hm | ⟨rfl, delay, hafter⟩
    · exact h.2 j m hm
    · split at hafter <;> simp at hafter

/-- Every message in flight comes from where `Flies` says, beside the inputs so far. -/
private theorem told (hreads : Direct.Reads bridge) (env : EnvModel (frontedSig (sig Q A))) :
    (Outside.heard (σ := frontedSig (sig Q A))).Beside (fronted (system Q A) bridge config) env
      Told where
  blank := ⟨fun _ h => (nomatch h), fun _ _ h => (nomatch h)⟩
  below _ _ _ h hbelow := h.below hbelow
  input c d x d' h hallow := by
    obtain rfl : x :: d = d' := Option.some.inj hallow
    refine ⟨fun e he => ?_, h.2⟩
    rcases List.mem_append.mp he with he | he
    · exact (h.1 e he).mono fun _ => List.mem_cons_of_mem _
    · obtain rfl := List.mem_singleton.mp he
      rcases x with ⟨id, request⟩ | x
      · trivial
      · exact .inr List.mem_cons_self
  output c d out h _ := h
  step c d i msg _ h hmsg ctx := by
    rcases i with ⟨⟩ | ⟨⟩
    · exact h.gate_step hreads ctx msg
    · exact h.relay_step hreads ctx
        (hmsg.elim (fun ⟨src, he⟩ => h.1 ⟨src, .inr (), msg⟩ he) fun hm => (h.2 _ msg hm).elim)
  recover c d i h t := h.recover i t
  restart _ _ d _ _ :=
    SysState.init_induction (P := (Told · d)) ⟨fun _ h => (nomatch h), fun _ _ h => (nomatch h)⟩
      fun c i hc => (hc.recover i _).below (SysState.Below.startActor c env i)

/-! ## Along a fair run -/

variable {r : (fronted (system Q A) bridge config).Run env} {n : Nat} {id : ReqId}

private theorem gate_runs (ctx : Ctx (Unit ⊕ Unit)) (pending : List ReqId)
    (msg : GateMsg (sig Q A)) :
    (((fronted (system Q A) bridge config).actor (.inl ())).stepAt ctx pending msg).2.any
      Effect.isStop = false := by
  rw [Direct.gate_step]
  exact Direct.gateEff_running _

private theorem gate_recovers (t : Moment) (pending : List ReqId) :
    (((fronted (system Q A) bridge config).actor (.inl ())).recoverAt t pending).2.any
      Effect.isStop = false := by
  rw [Direct.gate_recover]
  exact List.any_eq_false.mpr fun eff h => by
    obtain ⟨id, -, rfl⟩ := List.mem_map.mp h
    simp [Effect.isStop]

private theorem relay_runs (ctx : Ctx (Unit ⊕ Unit)) (s : Unit) (x : In Q A) :
    (((fronted (system Q A) bridge config).actor (.inr ())).stepAt ctx s x).2.any
      Effect.isStop = false := by
  rw [Direct.relay_step]
  split <;> rfl

/-- The relay, handed `x` from flight, sends its relay of `x` to the gate where the bridge reads
it as a response, and puts it out where it does not. -/
private theorem relay_handed {src : Option (Unit ⊕ Unit)} {x : In Q A} {m : Nat}
    (hev : r.event m = some (.deliver ⟨src, .inr (), x⟩)
      ∨ r.event m = some (.duplicate ⟨src, .inr (), x⟩)) :
    if Front.responds bridge (relay x) then
      (⟨some (.inr ()), .inl (), GateMsg.answer (relay x)⟩ : Envelope (frontedSig (sig Q A)))
        ∈ (r.state (m + 1)).net
    else .inr (relay x) ∈ (r.state (m + 1)).outbox := by
  obtain ⟨-, c₀, -, -, hstate⟩ := System.Run.step_handed hev
  rw [hstate, Direct.handle_relay]
  split <;> simp

/-- A request that waits stops waiting at some step. -/
private theorem pending_leaves (hcrash : env.mayCrash (.inl ()) = false)
    (hrestart : env.mayRestart = false) (hfair : r.Fair)
    (hid : id ∈ ((r.state n).state (.inl ()) : List ReqId)) :
    ∃ k, n ≤ k ∧ id ∈ ((r.state k).state (.inl ()) : List ReqId)
      ∧ id ∉ ((r.state (k + 1)).state (.inl ()) : List ReqId) := by
  obtain ⟨m, hm, hgone⟩ := System.LeadsTo.iff.mp
    (Http.fronted_pending_leaves (system Q A) bridge config hcrash hrestart id) r hfair n
    ⟨Http.fronted_gate_up hcrash _ (r.reachable n), hid⟩
  induction m, hm using le_induction with
  | base => exact absurd hid hgone
  | succ m hm ih =>
    by_cases hin : id ∈ ((r.state m).state (.inl ()) : List ReqId)
    · exact ⟨m, hm, hin, hgone⟩
    · exact ih hin

/-- The step in which a request stops waiting answers it: the gate is handed the relay of a
reply that came in before, and answers with the bridge's reading of it, or the timer of the
request's deadline fires, and the gate answers `504`. -/
private theorem leaves_answered (hreads : Direct.Reads bridge) (hrestart : env.mayRestart = false)
    {k : Nat} (hin : id ∈ ((r.state k).state (.inl ()) : List ReqId))
    (hout : id ∉ ((r.state (k + 1)).state (.inl ()) : List ReqId)) :
    ∃ response, .inl (id, response) ∈ (r.state (k + 1)).outbox ∧
      ((∃ reply j, j < k ∧ r.event j = some (.input (.inr (.store reply))) ∧ reply.id = id
          ∧ bridge.encode (relay (.store reply)) = some (id, response))
        ∨ (response = timedOut ∧ r.event k = some (.timeout (.inl ()) (GateMsg.expire id)))) := by
  cases hev : r.event k with
  | none => exact absurd (System.Run.step_none hev ▸ hin) hout
  | some ev =>
    obtain ⟨msg, hhandles, hdecided⟩ := step_gate hrestart (System.Run.step_some hev)
      fun h => hout (h ▸ hin)
    have htold := System.Run.beside_heard (told hreads env) r k
    rcases Gate.step_leaves hin (hdecided.pending ▸ hout) with
      ⟨rfl, hacts⟩ | ⟨out, response, rfl, hencode, hacts⟩
    · refine ⟨timedOut, by rw [hdecided.outbox, hacts]; simp [Direct.gateEff, Effect.emits], ?_⟩
      rcases hhandles with ⟨src, he, -⟩ | ⟨-, rfl⟩
      · exact (htold.1 _ he).elim
      · exact .inr ⟨rfl, rfl⟩
    · refine ⟨response, by rw [hdecided.outbox, hacts]; simp [Direct.gateEff, Effect.emits], ?_⟩
      rcases hhandles with ⟨src, he, -⟩ | ⟨hmem, -⟩
      · obtain ⟨reply, hcame, rfl⟩ := htold.1 _ he
        obtain ⟨j, hj, hinput⟩ := System.Run.mem_heard hcame
        obtain ⟨response', hreply⟩ := hreads.reply reply
        rw [hreply] at hencode
        obtain ⟨hsame, rfl⟩ := Prod.mk.inj (Option.some.inj hencode)
        exact .inl ⟨reply, j, hj, hinput, hsame, hreply.trans (by rw [hsame])⟩
      · exact (htold.2 _ _ hmem).elim

/-- **A request that waits behind the gate is answered, with the store's reply or with `504`.**
In a fair run of the relay behind the gate, in an environment that does not crash the gate or
restart the process, a request that waits has an answer handed over at a later position. The
answer is the bridge's reading of a reply of the store under the request's id that came in
before, or it is `504` and the timer of the request's deadline fired before. -/
theorem fronted_pending_answered (hreads : Direct.Reads bridge)
    (hcrash : env.mayCrash (.inl ()) = false) (hrestart : env.mayRestart = false) (hfair : r.Fair)
    (hid : id ∈ ((r.state n).state (.inl ()) : List ReqId)) :
    ∃ m response, n ≤ m ∧ r.event m = some (.output (.inl (id, response))) ∧
      ((∃ reply k, k < m ∧ r.event k = some (.input (.inr (.store reply))) ∧ reply.id = id
          ∧ bridge.encode (relay (.store reply)) = some (id, response))
        ∨ (response = timedOut ∧ ∃ k, n ≤ k ∧ k < m
          ∧ r.event k = some (.timeout (.inl ()) (GateMsg.expire id)))) := by
  obtain ⟨k, hk, hin, hout⟩ := pending_leaves hcrash hrestart hfair hid
  obtain ⟨response, hemitted, hwhy⟩ := leaves_answered hreads hrestart hin hout
  obtain ⟨m, hm, htaken⟩ := hfair.output_taken hrestart hemitted
  refine ⟨m, response, by omega, htaken, hwhy.imp ?_ ?_⟩
  · rintro ⟨reply, j, hj, h⟩
    exact ⟨reply, j, by omega, h⟩
  · rintro ⟨rfl, hev⟩
    exact ⟨rfl, k, hk, by omega, hev⟩

/-- The call of a request the gate admits leaves: the gate passes the request on, the relay is
handed it, and the call it puts out is handed over. -/
private theorem admitted_called (hreads : Direct.Reads bridge)
    (hrelay : env.mayCrash (.inr ()) = false) (hrestart : env.mayRestart = false)
    (hforward : (env.link (some (.inl ())) (.inr ())).lossy = false) (hfair : r.Fair)
    (hnew : id ∉ ((r.state n).state (.inl ()) : List ReqId))
    (hin : id ∈ ((r.state (n + 1)).state (.inl ()) : List ReqId)) :
    ∃ q m, n < m ∧ r.event m = some (.output (.inr (.call ⟨id, q⟩))) := by
  cases hev : r.event n with
  | none => exact absurd (System.Run.step_none hev ▸ hin) hnew
  | some ev =>
    obtain ⟨msg, -, hdecided⟩ := step_gate hrestart (System.Run.step_some hev)
      fun h => hnew (h ▸ hin)
    obtain ⟨request, x, rfl, hdecode, hacts⟩ := Gate.step_enters hnew (hdecided.pending ▸ hin)
    obtain ⟨q, rfl⟩ := hreads.request _ _ _ hdecode
    obtain ⟨m₁, hm₁, hev₁⟩ := hfair.handled (e := ⟨some (.inl ()), .inr (), In.request id q⟩)
      hforward hrelay hrestart relay_runs (fun _ _ => rfl)
      (hdecided.forward _ (by rw [hacts]; simp))
    have hcall := relay_handed hev₁
    simp only [Front.responds, relay, hreads.call, Option.isSome_none, Bool.false_eq_true,
      ↓reduceIte] at hcall
    obtain ⟨m₂, hm₂, hleft⟩ := hfair.output_taken hrestart hcall
    exact ⟨q, m₂, by omega, hleft⟩

/-- A reply that comes in is handed to the relay, and the relay's answer to the gate. -/
private theorem reply_handed (hreads : Direct.Reads bridge)
    (hgate : env.mayCrash (.inl ()) = false) (hrelay : env.mayCrash (.inr ()) = false)
    (hrestart : env.mayRestart = false) (hreply : (env.link none (.inr ())).lossy = false)
    (hanswer : (env.link (some (.inr ())) (.inl ())).lossy = false) (hfair : r.Fair) {k : Nat}
    {reply : Reply A} (hcame : r.event k = some (.input (.inr (.store reply)))) :
    ∃ m, k < m
      ∧ (r.event m
          = some (.deliver ⟨some (.inr ()), .inl (), GateMsg.answer (relay (.store reply))⟩)
        ∨ r.event m
          = some (.duplicate ⟨some (.inr ()), .inl (), GateMsg.answer (relay (.store reply))⟩)) := by
  have hflies : (⟨none, .inr (), In.store reply⟩ : Envelope (frontedSig (sig Q A)))
      ∈ (r.state (k + 1)).net := by
    rw [SysState.step_input.mp (System.Run.step_some hcame)]
    exact List.mem_append_right _ (List.mem_singleton_self _)
  obtain ⟨m₁, hm₁, hev₁⟩ := hfair.handled (e := ⟨none, .inr (), In.store reply⟩) hreply hrelay
    hrestart relay_runs (fun _ _ => rfl) hflies
  obtain ⟨response, hread⟩ := hreads.reply reply
  have hback := relay_handed hev₁
  simp only [Front.responds, hread, Option.isSome_some, ↓reduceIte] at hback
  obtain ⟨m, hm, hev⟩ := hfair.handled
    (e := ⟨some (.inr ()), .inl (), GateMsg.answer (relay (.store reply))⟩) hanswer hgate
    hrestart gate_runs gate_recovers hback
  exact ⟨m, by omega, hev⟩

/-- The gate, handed an output the bridge reads as a response to a request that waits, answers
with that response, and the answer is handed over. -/
private theorem handed_answered (hrestart : env.mayRestart = false) (hfair : r.Fair) {m : Nat}
    {src : Option (Unit ⊕ Unit)} {out : Out Q A} {response : Response}
    (hev : r.event m = some (.deliver ⟨src, .inl (), GateMsg.answer out⟩)
      ∨ r.event m = some (.duplicate ⟨src, .inl (), GateMsg.answer out⟩))
    (hencode : bridge.encode out = some (id, response))
    (hwaiting : id ∈ ((r.state m).state (.inl ()) : List ReqId)) :
    ∃ m', m < m' ∧ r.event m' = some (.output (.inl (id, response))) := by
  obtain ⟨-, c₀, hstate, houtbox, hnext⟩ := System.Run.step_handed hev
  have hanswered := (hnext ▸ decided_handle (r.state m) c₀ hstate houtbox _ _).outbox
  rw [Gate.step_answers hwaiting hencode] at hanswered
  obtain ⟨m', hm', hleft⟩ := hfair.output_taken hrestart (n := m + 1)
    (out := .inl (id, response)) (by rw [hanswered]; simp [Direct.gateEff, Effect.emits])
  exact ⟨m', by omega, hleft⟩

/-- **The store's reply to an admitted request reaches the gate.** In a fair run of the relay
behind the gate in which the store answers every call, in an environment that crashes neither
the gate nor the relay, does not restart the process, and loses nothing on the links from the
gate to the relay, from the store to the relay and from the relay to the gate: a request that
starts to wait at position `n` has a reply of the store under its id come in later, and the gate
is handed the relay of that reply later still. If the request still waits then, the answer
handed over after is the bridge's reading of that reply. -/
theorem fronted_admitted_replied (hreads : Direct.Reads bridge)
    (hgate : env.mayCrash (.inl ()) = false) (hrelay : env.mayCrash (.inr ()) = false)
    (hrestart : env.mayRestart = false)
    (hforward : (env.link (some (.inl ())) (.inr ())).lossy = false)
    (hreply : (env.link none (.inr ())).lossy = false)
    (hanswer : (env.link (some (.inr ())) (.inl ())).lossy = false) (hfair : r.Fair)
    (hstore : Db.Answers (Direct.port (Q := Q) (A := A)) fun n => (r.event n).bind Event.visible)
    (hnew : id ∉ ((r.state n).state (.inl ()) : List ReqId))
    (hin : id ∈ ((r.state (n + 1)).state (.inl ()) : List ReqId)) :
    ∃ reply k m, n < k ∧ k < m ∧ reply.id = id
      ∧ r.event k = some (.input (.inr (.store reply)))
      ∧ (r.event m
          = some (.deliver ⟨some (.inr ()), .inl (), GateMsg.answer (relay (.store reply))⟩)
        ∨ r.event m
          = some (.duplicate ⟨some (.inr ()), .inl (), GateMsg.answer (relay (.store reply))⟩))
      ∧ (id ∈ ((r.state m).state (.inl ()) : List ReqId) → ∃ response m', m < m'
        ∧ bridge.encode (relay (.store reply)) = some (id, response)
        ∧ r.event m' = some (.output (.inl (id, response)))) := by
  obtain ⟨q, m₁, hm₁, hleft⟩ := admitted_called hreads hrelay hrestart hforward hfair hnew hin
  obtain ⟨k, result, hk, hseen⟩ := hstore m₁ (.inr (.call ⟨id, q⟩)) ⟨id, q⟩
    (by simp [hleft, Event.visible]) rfl
  have hcame : r.event k = some (.input (.inr (.store ⟨id, result⟩))) := by
    cases hevk : r.event k with
    | none => simp [hevk] at hseen
    | some ev => cases ev <;> simp_all [Event.visible, Direct.port]
  obtain ⟨m, hm, hev⟩ := reply_handed hreads hgate hrelay hrestart hreply hanswer hfair hcame
  obtain ⟨response, hread⟩ := hreads.reply ⟨id, result⟩
  refine ⟨⟨id, result⟩, k, m, by omega, hm, rfl, hcame, hev, fun hwaiting => ?_⟩
  obtain ⟨m', hm', hleft'⟩ := handed_answered hrestart hfair hev hread hwaiting
  exact ⟨response, m', hm', hread, hleft'⟩

end Lanes.Db.Relay
