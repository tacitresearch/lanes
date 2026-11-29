/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Db.Relay
public import Lanes.Proof.Outputs

/-!
What the relay (`Lanes/Db/Relay.lean`) does in every run, under every environment model: lost,
repeated and reordered messages, crashes of the actor, restarts of the process.

- **Every output is the relay of an input before it** (`Relay.output_relayed`). The relay hands
  over nothing of its own.
- So a call is of a request that came in, under the request's id (`Relay.call_requested`).
- An answer is the store's, for a reply that committed under that id
  (`Relay.answered_committed`).
- A failure is of a reply under that id that failed, so its call did not take effect
  (`Relay.failed_replied`).
- An unknown is of a reply under that id whose result is not known (`Relay.unknown_replied`).

An invariant of the database is proved for the relay as for any system, with its port:
`Db.invariant cfg (Relay.port Q A)`.
-/

@[expose] public section

namespace Lanes.Db.Relay

variable {Q A : Type} [DecidableEq Q] [DecidableEq A]

/-- The outside that allows every input and remembers each. -/
private def heard : Outside (sig Q A) (List (In Q A)) where
  init := []
  allow d x := some (x :: d)

private theorem heard_fold (events : List (Event (sig Q A))) (d₀ : List (In Q A)) :
    ∃ d, events.foldlM (heard (Q := Q) (A := A)).see d₀ = some d
      ∧ ∀ x, x ∈ d ↔ x ∈ d₀ ∨ Event.input x ∈ events := by
  induction events generalizing d₀ with
  | nil => exact ⟨d₀, rfl, by simp⟩
  | cons event events ih =>
    cases event with
    | input y =>
      obtain ⟨d, hd, hmem⟩ := ih (y :: d₀)
      refine ⟨d, by simpa [Outside.see, heard] using hd, fun x => ?_⟩
      rw [hmem]
      simp only [List.mem_cons, Event.input.injEq]
      constructor
      · rintro ((h | h) | h)
        · exact .inr (.inl h)
        · exact .inl h
        · exact .inr (.inr h)
      · rintro (h | h | h)
        · exact .inl (.inr h)
        · exact .inl (.inl h)
        · exact .inr h
    | _ =>
      obtain ⟨d, hd, hmem⟩ := ih d₀
      exact ⟨d, by simpa [Outside.see, heard] using hd, fun x => by simp [hmem]⟩

/-- Every message in flight is an input heard, and every output waiting is the relay of one. -/
private def Told (c : SysState (system Q A)) (d : List (In Q A)) : Prop :=
  (∀ e ∈ c.net, e.msg ∈ d) ∧ (∀ msg ∈ c.timers (), msg ∈ d)
    ∧ ∀ out ∈ c.outbox, ∃ x ∈ d, out = relay x

private theorem Told.below {c c' : SysState (system Q A)} {d : List (In Q A)} (h : Told c d)
    (hbelow : c'.Below c) : Told c' d :=
  ⟨fun e he => h.1 e (hbelow.net e he), fun msg hmsg => h.2.1 msg (hbelow.timers () msg hmsg),
    fun out hout => h.2.2 out (hbelow.outbox out hout)⟩

private theorem Told.grow {c : SysState (system Q A)} {d : List (In Q A)} (h : Told c d)
    {outs : List (Out Q A)} (houts : ∀ out ∈ outs, ∃ x ∈ d, out = relay x) :
    Told (c.grow () ((), outs.map .emit)) d := by
  refine ⟨fun e he => ?_, fun msg hmsg => ?_, fun out hout => ?_⟩
  · rcases SysState.mem_grow_net.mp he with he | ⟨-, he⟩
    · exact h.1 e he
    · simp at he
  · rcases SysState.mem_grow_timers.mp hmsg with hmsg | ⟨_, _, hmsg⟩
    · exact h.2.1 msg hmsg
    · simp at hmsg
  · simp only [SysState.grow, List.mem_append] at hout
    exact hout.elim (h.2.2 out) fun hout => houts out (by simpa using Effect.mem_emits.mp hout)

private theorem told (env : EnvModel (sig Q A)) :
    (heard (Q := Q) (A := A)).Beside (system Q A) env Told where
  blank := by simp [Told, SysState.blank]
  below _ _ _ h hbelow := h.below hbelow
  input c d x d' h hallow := by
    obtain rfl : x :: d = d' := Option.some.inj hallow
    refine ⟨fun e he => ?_, fun msg hmsg => List.mem_cons_of_mem _ (h.2.1 msg hmsg),
      fun out hout => ?_⟩
    · rcases List.mem_append.mp he with he | he
      · exact List.mem_cons_of_mem _ (h.1 e he)
      · obtain rfl := List.mem_singleton.mp he
        exact List.mem_cons_self
    · obtain ⟨y, hy, rfl⟩ := h.2.2 out hout
      exact ⟨y, List.mem_cons_of_mem _ hy, rfl⟩
  output c d out h _ :=
    ⟨h.1, h.2.1, fun out' hout' => h.2.2 out' (List.mem_of_mem_erase hout')⟩
  step c d i msg _ h hmsg ctx := by
    have hheard : msg ∈ d := hmsg.elim (fun ⟨src, he⟩ => h.1 ⟨src, i, msg⟩ he) (h.2.1 msg)
    exact h.grow (outs := [relay msg]) fun out hout => ⟨msg, hheard, List.mem_singleton.mp hout⟩
  recover c d i h t := h.grow (outs := []) (by simp)
  restart _ _ d _ _ :=
    SysState.init_induction (P := (Told · d)) (by simp [Told, SysState.blank]) fun c i hc =>
      (hc.grow (outs := []) (by simp)).below (SysState.Below.startActor c env i)

variable {env : EnvModel (sig Q A)} {before rest : List (Event (sig Q A))}
  {c : SysState (system Q A)}

/-- **Every output is the relay of an input before it**, in every run, under every environment
model. -/
theorem output_relayed {out : Out Q A}
    (hrun : (SysState.init (system Q A) env).run env (before ++ .output out :: rest) = some c) :
    ∃ x, Event.input x ∈ before ∧ out = relay x := by
  rw [SysState.run_append] at hrun
  obtain ⟨c₁, hbefore, hrest⟩ := Option.bind_eq_some_iff.mp hrun
  simp only [SysState.run] at hrest
  obtain ⟨c₂, hstep, -⟩ := Option.bind_eq_some_iff.mp hrest
  obtain ⟨d, hd, hmem⟩ := heard_fold (Q := Q) (A := A) before []
  obtain ⟨x, hx, rfl⟩ := ((told env).holds hbefore hd).2.2 out (SysState.step_output.mp hstep).1
  exact ⟨x, by simpa using (hmem x).mp hx, rfl⟩

/-- A call is of a request that came in before it, under the request's id. -/
theorem call_requested {call : Call Q}
    (hrun : (SysState.init (system Q A) env).run env (before ++ .output (.call call) :: rest)
      = some c) :
    Event.input (In.request call.id call.request) ∈ before := by
  obtain ⟨x, hx, h⟩ := output_relayed hrun
  rcases x with ⟨id, q⟩ | ⟨⟨id, a | why | _⟩⟩ <;> simp only [relay, reduceCtorEq] at h
  cases h
  exact hx

/-- An answer is the store's: a reply that committed with it, under its id, came in before. -/
theorem answered_committed {id : Nat} {a : A}
    (hrun : (SysState.init (system Q A) env).run env (before ++ .output (.answered id a) :: rest)
      = some c) :
    Event.input (In.store ⟨id, .committed a⟩) ∈ before := by
  obtain ⟨x, hx, h⟩ := output_relayed hrun
  rcases x with ⟨id, q⟩ | ⟨⟨id, a | why | _⟩⟩ <;> simp only [relay, reduceCtorEq] at h
  cases h
  exact hx

/-- A failure is of a reply under its id that came in before and failed. -/
theorem failed_replied {id : Nat}
    (hrun : (SysState.init (system Q A) env).run env (before ++ .output (.failed id) :: rest)
      = some c) :
    ∃ why, Event.input (In.store (A := A) ⟨id, .failed why⟩) ∈ before := by
  obtain ⟨x, hx, h⟩ := output_relayed hrun
  rcases x with ⟨id, q⟩ | ⟨⟨id, a | why | _⟩⟩ <;> simp only [relay, reduceCtorEq] at h
  cases h
  exact ⟨why, hx⟩

/-- An unknown is of a reply under its id that came in before, its result not known. -/
theorem unknown_replied {id : Nat}
    (hrun : (SysState.init (system Q A) env).run env (before ++ .output (.unknown id) :: rest)
      = some c) :
    Event.input (In.store (A := A) ⟨id, .unknown⟩) ∈ before := by
  obtain ⟨x, hx, h⟩ := output_relayed hrun
  rcases x with ⟨id, q⟩ | ⟨⟨id, a | why | _⟩⟩ <;> simp only [relay, reduceCtorEq] at h
  cases h
  exact hx

end Lanes.Db.Relay
