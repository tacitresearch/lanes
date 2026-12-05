/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Core.FairScheduler
public import Lanes.Core.Run
public import Lanes.Core.Step
public import Lanes.Proof.Outputs
public import Lanes.Semantics.System
public import Lanes.Semantics.Seq

/-!
# Liveness: infinite runs, fairness and leads-to

A safety property is about the states a system can reach. "Every request is eventually answered"
is about what a system does if it is left to run, so it is a property of infinite runs, and it
holds only of runs in which the system is not held back forever. This file defines those runs
and the rule that proves such properties from single steps.

A run is infinite. At each position it takes one enabled event or stutters, so a system with
nothing left to do still has runs. A run is fair when the system is not held back forever from
anything it owes: an `Obligation` that is due at every position from some point on, and whose
wait no step starts again, is taken. The obligations are the events the system itself makes
happen: delivering a message to a machine that is up, firing an armed timer of a machine that is
up, starting a stopped machine that has mail, and handing over an output. Inputs, drops,
duplicates, crashes and restarts are the choice of the environment, are not obligations, and so
no fairness can be assumed of them. Nor is restarting a machine that has no mail, even where the
environment model says it may happen. Fairness is stated for each obligation on its own (this
message, this timer). Fairness of all of them together would let one timer wait forever while
others fire. Fairness rules out no finite run: `Lanes.Semantics.FairRuns` proves that each one
extends to a fair run.

A timer is the one obligation whose wait can start again. A machine that arms a pending timer
again leaves it as it is in the semantics, and in the runtime gives it a new deadline: the
delay starts again. That is what a keep-alive is for, and a timer that every heartbeat arms
again must not be obliged to fire while heartbeats arrive. So fairness obliges a timer to fire
only if it stays pending and no step arms it again (`Obligation.Restarted`), which is what the
runtime provides. This asks less of a run than firing every timer that stays pending
(`System.Run.Impatient`). There are more fair runs, and a leads-to theorem that rests on a
timer has one more thing to show: that the timer is left alone. Fairness says "eventually" and
gives no bound.

`Lanes.Semantics.Seq` and `Lanes.Semantics.Lts` provide the infinite sequences
(`ωSequence`, functions from positions), infinite executions of a transition system
(`LTS.OmegaExecution`) and leads-to along one sequence (`ωSequence.LeadsTo`). The transition
system with stuttering and the fairness of events are defined here.

## Main definitions

- `Spec.stutter`: a spec with a step that changes nothing.
- `System.Run`: an infinite run of a system from its initial state.
- `Obligation`, `Obligation.Due`: what a system owes, and when.
- `Obligation.Restarted`: the steps that start the wait for an obligation again, which are the
  steps that arm a timer.
- `System.Run.WeakFair`, `System.Run.Fair`: weak fairness, and the runs that are fair to every
  obligation.
- `System.Run.Impatient`: the runs that also fire a timer whose machine keeps arming it.
- `System.LeadsTo`: in every fair run, a state satisfying `P` is followed by one satisfying `Q`.
- `System.Run.heard`: the inputs before a position of a run.

## Main statements

- `System.LeadsTo.ensures_of_invariant`: the proof rule (Lamport's WF1). `P` leads to `Q` when
  every step from `P` keeps `P` or reaches `Q`, some obligation is due throughout `P`, no step
  from `P` restarts it, and taking it reaches `Q`.
- `System.LeadsTo.trans`, `System.LeadsTo.mono`: leads-to is transitive and monotone.
- `Obligation.Due.enabled`: an obligation that is due can be taken, so fairness never asks for
  a step the semantics does not have.
- `System.Run.Fair.output_taken`: an emitted output is eventually handed over, where the process
  does not restart.
- `System.Run.Fair.delivered`: a message in flight on a link that loses nothing, to a machine
  that stays up, is eventually handed to it; the measure is what is ahead of it on its link.
- `System.Run.Fair.handled`: the same when the receiver is not crashed and never stops, though
  it may be down: it has mail, so it is started.
- `System.Run.Impatient.fair`: a run that fires every timer that stays pending is fair.
- `System.Run.beside_heard`: what holds of a system beside the outside that remembers every
  input (`Outside.Beside`) holds at every position of every run, of the inputs before it.
-/

@[expose] public section

namespace Lanes

variable {σ : Signature}

/-- `spec` with a stuttering step: the label `none` changes nothing. A state with nothing
enabled then still has infinite executions. -/
def Spec.stutter {State Label : Type _} (spec : Spec State Label) : LTS State (Option Label) where
  Tr s μ s' :=
    match μ with
    | none => s' = s
    | some μ => spec.Tr s μ s'

/-- What a system owes: the events it makes happen itself. The environment's events (inputs,
drops, duplicates, crashes, restarts) have no obligation, so fairness cannot be assumed of them. -/
inductive Obligation (σ : Signature) : Type where
  /-- Deliver a message in flight. -/
  | deliver (e : Envelope σ)
  /-- Fire a timer. -/
  | timeout (i : σ.Id) (msg : σ.Msg i)
  /-- Start a stopped machine. -/
  | start (i : σ.Id)
  /-- Hand an emitted output to the outside world. -/
  | output (out : σ.Out)

namespace Obligation

variable {sys : System σ} {env : EnvModel σ} {c : SysState sys} {ob : Obligation σ}

/-- The event that meets an obligation. -/
def event : Obligation σ → Event σ
  | .deliver e => .deliver e
  | .timeout i msg => .timeout i msg
  | .start i => .start i
  | .output out => .output out

/-- When an obligation is due: the message is deliverable and its receiver is up, the timer is
armed and its machine is up, the machine is stopped and has mail, the output is waiting. -/
def Due (env : EnvModel σ) (c : SysState sys) : Obligation σ → Prop
  | .deliver e => c.up e.dst = true ∧ c.deliverable env e = true
  | .timeout i msg => c.up i = true ∧ msg ∈ c.timers i
  | .start i => c.up i = false ∧ c.hasMail i = true
  | .output out => out ∈ c.outbox

/-- An obligation that is due can be taken. -/
theorem Due.enabled (h : ob.Due env c) : ∃ c', c.step env ob.event = some c' := by
  cases ob with
  | deliver e => exact ⟨_, SysState.step_deliver.mpr ⟨h.1, h.2, rfl⟩⟩
  | timeout i msg => exact ⟨_, SysState.step_timeout.mpr ⟨h.1, h.2, rfl⟩⟩
  | start i => exact ⟨_, SysState.step_start.mpr ⟨h.1, .inl h.2, rfl⟩⟩
  | output out => exact ⟨_, SysState.step_output.mpr ⟨h, rfl⟩⟩

/-- Whether taking `ev` from `c` starts the wait for an obligation again. Only a timer waits
again, when a step of its machine arms it: the runtime then gives it a new deadline. Nothing
starts the wait for a delivery, a start or an output again. -/
def Restarted (c : SysState sys) (ev : Event σ) : Obligation σ → Prop
  | .timeout i msg => .timeout i msg ∈ c.arms ev
  | .deliver _ | .start _ | .output _ => False

end Obligation

namespace Effect

variable {i : σ.Id} {effs : List (Effect σ i)}

/-- Effects arm a timer when `after` with its message is among them. -/
theorem mem_timeouts {msg : σ.Msg i} :
    Event.timeout i msg ∈ timeouts i effs ↔ ∃ delay_ms, after delay_ms msg ∈ effs := by
  simp only [timeouts, List.mem_filterMap]
  constructor
  · rintro ⟨eff, heff, h⟩
    cases eff <;> simp_all
    exact ⟨_, heff⟩
  · rintro ⟨delay_ms, h⟩
    exact ⟨_, h, rfl⟩

/-- The effects of a machine arm that machine's timers. -/
theorem eq_of_mem_timeouts {e : Event σ} (h : e ∈ timeouts i effs) : ∃ msg, e = .timeout i msg := by
  obtain ⟨eff, -, heff⟩ := List.mem_filterMap.mp h
  cases eff <;> simp_all [eq_comm]

end Effect

/-- An event arms timers of the machine that takes the step, and of no other. -/
theorem SysState.machine?_of_mem_arms {sys : System σ} {c : SysState sys} {ev e : Event σ}
    (h : e ∈ c.arms ev) : ∃ i msg, e = .timeout i msg ∧ ev.machine? = some i := by
  cases ev with
  | deliver _ | duplicate _ | timeout _ _ | start _ =>
    obtain ⟨msg, rfl⟩ := Effect.eq_of_mem_timeouts h
    exact ⟨_, msg, rfl, rfl⟩
  | input _ | drop _ | output _ | crash _ | restart | tick _ => exact absurd h List.not_mem_nil

/-- A step restarts an obligation exactly when it arms the timer that the obligation fires. -/
theorem Obligation.restarted_iff_mem_arms {sys : System σ} {c : SysState sys} {ev : Event σ}
    {ob : Obligation σ} : ob.Restarted c ev ↔ ob.event ∈ c.arms ev := by
  cases ob with
  | timeout i msg => rfl
  | deliver _ | start _ | output _ =>
    refine iff_of_false id fun h => ?_
    obtain ⟨_, _, h, -⟩ := SysState.machine?_of_mem_arms h
    cases h

/-- Fills in the premise `quiet` of the leads-to rule for an obligation that is not a timer:
no step restarts it. -/
macro "never_restarted" : tactic =>
  `(tactic| first
    | (intros; exact False.elim (by assumption))
    | fail "a step that arms this timer restarts it: give the premise `quiet`")

namespace System

variable {sys : System σ} {env : EnvModel σ}

/-- An infinite run of `sys` under `env`, from the initial state. -/
structure Run (sys : System σ) (env : EnvModel σ) where
  /-- The state at each position. -/
  state : ωSequence (SysState sys)
  /-- The event taken at each position, or `none` where the run stutters. -/
  event : ωSequence (Option (Event σ))
  /-- The run starts in the freshly booted state. -/
  init : state 0 = SysState.init sys env
  /-- Each position takes an enabled event or stutters. -/
  exec : (sys.sem env).stutter.OmegaExecution state event

namespace Run

variable {r : sys.Run env} {n : Nat}

/-- The run that stutters forever. -/
def idle (sys : System σ) (env : EnvModel σ) : sys.Run env where
  state := .const (SysState.init sys env)
  event := .const none
  init := rfl
  exec _ := rfl

/-- Every system has a run, whether or not anything is enabled. -/
instance : Nonempty (sys.Run env) := ⟨idle sys env⟩

/-- A position that takes an event steps by it. -/
theorem step_some {ev : Event σ} (h : r.event n = some ev) :
    (r.state n).step env ev = some (r.state (n + 1)) := by
  simpa [Spec.stutter, System.sem, h] using r.exec n

/-- A position that stutters keeps the state. -/
theorem step_none (h : r.event n = none) : r.state (n + 1) = r.state n := by
  simpa [Spec.stutter, h] using r.exec n

/-- Every state of a run is reachable, so invariants hold along runs. -/
theorem reachable (r : sys.Run env) (n : Nat) : sys.Reachable env (r.state n) := by
  induction n with
  | zero => exact r.init ▸ .init
  | succ n ih =>
    cases h : r.event n with
    | none => exact step_none h ▸ ih
    | some ev => exact .step ev ih (step_some h)

/-- A position that hands a message to its receiver, delivered or duplicated: the receiver
handles it in the state before, with or without the message still in flight. -/
theorem step_handed {e : Envelope σ}
    (hev : r.event n = some (.deliver e) ∨ r.event n = some (.duplicate e)) :
    e ∈ (r.state n).net ∧ ∃ c₀ : SysState sys, c₀.state = (r.state n).state
      ∧ c₀.outbox = (r.state n).outbox
      ∧ r.state (n + 1) = c₀.handle env e.dst e.msg (.ofSrc e.src) :=
  hev.elim (fun h => SysState.step_handed (.inl rfl) (step_some h))
    fun h => SysState.step_handed (.inr rfl) (step_some h)

/-- The inputs before position `n`, the latest first. -/
def heard (r : sys.Run env) : Nat → List σ.In
  | 0 => []
  | n + 1 =>
    match r.event n with
    | some (.input x) => x :: heard r n
    | _ => heard r n

theorem mem_heard {x : σ.In} (h : x ∈ r.heard n) : ∃ k, k < n ∧ r.event k = some (.input x) := by
  induction n with
  | zero => exact nomatch h
  | succ n ih =>
    have hold (h : x ∈ r.heard n) : ∃ k, k < n + 1 ∧ r.event k = some (.input x) := by
      obtain ⟨k, hk, hev⟩ := ih h
      exact ⟨k, by omega, hev⟩
    simp only [heard] at h
    split at h
    · next y hev =>
      rcases List.mem_cons.mp h with rfl | h
      · exact ⟨n, by omega, hev⟩
      · exact hold h
    · exact hold h

/-- What holds of a system beside the outside that remembers every input holds at every position
of every run, of the inputs before it. -/
theorem beside_heard {P : SysState sys → List σ.In → Prop}
    (h : (Outside.heard (σ := σ)).Beside sys env P) (r : sys.Run env) (n : Nat) :
    P (r.state n) (r.heard n) := by
  induction n with
  | zero => exact r.init ▸ h.init
  | succ n ih =>
    cases hev : r.event n with
    | none =>
      rw [step_none hev]
      simpa only [heard, hev] using ih
    | some ev =>
      refine h.keeps (r.reachable n) ih (step_some hev) ?_
      cases ev <;> simp [heard, hev, Outside.see, Outside.heard]

/-- The step taken at position `n` starts the wait for `ob` again. -/
def Restarts (r : sys.Run env) (n : Nat) (ob : Obligation σ) : Prop :=
  ∃ ev, r.event n = some ev ∧ ob.Restarted (r.state n) ev

/-- Weak fairness of a set of obligations: if from some position on, at every position one of
them is due and the step taken there does not restart it, then one of them is taken at that
position or a later one. -/
def WeakFair (r : sys.Run env) (obs : Obligation σ → Prop) : Prop :=
  ∀ n, (∀ m, n ≤ m → ∃ ob, obs ob ∧ ob.Due env (r.state m) ∧ ¬r.Restarts m ob) →
    ∃ m, n ≤ m ∧ ∃ ob, obs ob ∧ r.event m = some ob.event

/-- A fair run is weakly fair to each obligation on its own. -/
def Fair (r : sys.Run env) : Prop :=
  ∀ ob : Obligation σ, r.WeakFair (· = ob)

/-- Fairness, without the sets: an obligation that stays due and is not restarted is taken. -/
theorem fair_iff : r.Fair ↔ ∀ (ob : Obligation σ) (n : Nat),
    (∀ m, n ≤ m → ob.Due env (r.state m) ∧ ¬r.Restarts m ob) →
      ∃ m, n ≤ m ∧ r.event m = some ob.event := by
  simp [Fair, WeakFair]

/-- In a fair run, an obligation that stays due and is not restarted is taken. -/
theorem Fair.taken (hfair : r.Fair) {ob : Obligation σ}
    (hdue : ∀ m, n ≤ m → ob.Due env (r.state m)) (hquiet : ∀ m, n ≤ m → ¬r.Restarts m ob) :
    ∃ m, n ≤ m ∧ r.event m = some ob.event :=
  fair_iff.mp hfair ob n fun m hm => ⟨hdue m hm, hquiet m hm⟩

/-- A run that takes every obligation that stays due, a timer that is armed again and again
included. The runtime's runs are not like this: a machine that keeps arming a timer again keeps
it from firing. -/
def Impatient (r : sys.Run env) : Prop :=
  ∀ (ob : Obligation σ) (n : Nat), (∀ m, n ≤ m → ob.Due env (r.state m)) →
    ∃ m, n ≤ m ∧ r.event m = some ob.event

/-- Fairness asks less than firing every timer that stays pending. -/
theorem Impatient.fair (h : r.Impatient) : r.Fair :=
  fair_iff.mpr fun ob n hdue => h ob n fun m hm => (hdue m hm).1

/-- In a fair run, an emitted output is eventually handed over, when the process does not
restart: a restart loses it. -/
theorem Fair.output_taken (hfair : r.Fair) (hrestart : env.mayRestart = false) {out : σ.Out}
    (hout : out ∈ (r.state n).outbox) :
    ∃ m, n ≤ m ∧ r.event m = some (.output out) := by
  refine Classical.byContradiction fun hnever => ?_
  refine hnever (hfair.taken (ob := .output out) (fun m hm => ?_) fun _ _ ⟨_, _, h⟩ => h)
  induction m, hm using le_induction with
  | base => exact hout
  | succ m hm ih =>
    cases hev : r.event m with
    | none => exact step_none hev ▸ ih
    | some ev =>
      refine SysState.mem_outbox_of_step ih hrestart (step_some hev) ?_
      rintro rfl
      exact hnever ⟨m, hm, hev⟩

/-- In a fair run, a message in flight on a link that does not lose it, to a machine that stays
up, is handed to it, when the process does not restart: the message to deliver next on its link
stays due while nothing ahead of it changes, and each delivery ahead of it brings it nearer. -/
theorem Fair.delivered (hfair : r.Fair) {e : Envelope σ}
    (hlossless : (env.link e.src e.dst).lossy = false) (hrestart : env.mayRestart = false)
    (hup : ∀ m, n ≤ m → (r.state m).up e.dst = true) (he : e ∈ (r.state n).net) :
    ∃ m, n ≤ m ∧ (r.event m = some (.deliver e) ∨ r.event m = some (.duplicate e)) := by
  induction hk : (beforeFirst e (r.state n).net).length using Nat.strongRecOn
    generalizing n with
  | _ k ih =>
  refine Classical.byContradiction fun hnever => ?_
  have hnot (m : Nat) (hm : n ≤ m) :
      r.event m ≠ some (.deliver e) ∧ r.event m ≠ some (.duplicate e) :=
    ⟨fun h => hnever ⟨m, hm, .inl h⟩, fun h => hnever ⟨m, hm, .inr h⟩⟩
  have hkeep (m : Nat) (hm : n ≤ m) : e ∈ (r.state m).net ∧
      (beforeFirst e (r.state m).net).Sublist (beforeFirst e (r.state n).net) := by
    induction m, hm using le_induction with
    | base => exact ⟨he, List.Sublist.refl _⟩
    | succ m hm ih =>
      cases hev : r.event m with
      | none => exact step_none hev ▸ ih
      | some ev =>
        obtain ⟨hmem, hsub⟩ := SysState.step_ahead (step_some hev) ih.1 hlossless hrestart
          (hup (m + 1) (by omega)) (fun h => (hnot m hm).1 (h ▸ hev))
          (fun h => (hnot m hm).2 (h ▸ hev))
        exact ⟨hmem, hsub.trans ih.2⟩
  have hsame (m : Nat) (hm : n ≤ m) : beforeFirst e (r.state m).net = beforeFirst e (r.state n).net := by
    refine (hkeep m hm).2.eq_of_length ?_
    refine Classical.byContradiction fun hlen => ?_
    have hlt := Nat.lt_of_le_of_ne (hkeep m hm).2.length_le hlen
    obtain ⟨m', hm', h⟩ :=
      ih _ (hk ▸ hlt) (fun m'' hm'' => hup m'' (by omega)) (hkeep m hm).1 rfl
    exact hnever ⟨m', by omega, h⟩
  have hnext (m : Nat) (hm : n ≤ m) : (r.state m).nextOnLink env e = (r.state n).nextOnLink env e := by
    simp only [SysState.nextOnLink, hsame m hm]
  obtain ⟨hwhere, hdst, -⟩ := SysState.nextOnLink_spec (env := env) he
  obtain ⟨m, hm, hev⟩ := hfair.taken (ob := .deliver ((r.state n).nextOnLink env e))
    (fun m hm => by
      obtain ⟨-, hdst', hdel⟩ := SysState.nextOnLink_spec (env := env) (hkeep m hm).1
      rw [hnext m hm] at hdst' hdel
      exact ⟨hdst' ▸ hup m hm, hdel⟩)
    (fun _ _ ⟨_, _, h⟩ => h)
  rcases hwhere with heq | hahead
  · exact (hnot m hm).1 (heq ▸ hev)
  · have hx : (r.state n).nextOnLink env e ≠ e := fun h =>
      not_mem_beforeFirst _ (h ▸ hahead)
    obtain ⟨-, hsub⟩ := SysState.deliver_ahead (step_some hev) hx (hkeep m hm).1
      (hup (m + 1) (by omega))
    rw [hsame m hm, hsame (m + 1) (by omega)] at hsub
    have := hsub.length_le
    rw [List.length_erase_of_mem hahead] at this
    have hpos := List.length_pos_of_mem hahead
    omega

/-- In a fair run, a message in flight on a link that does not lose it is handed to its
receiver, when the environment neither crashes the receiver nor restarts the process and the
receiver never stops. A receiver that is down has mail, so fairness starts it, and then it stays
up. -/
theorem Fair.handled (hfair : r.Fair) {e : Envelope σ}
    (hlossless : (env.link e.src e.dst).lossy = false) (hcrash : env.mayCrash e.dst = false)
    (hrestart : env.mayRestart = false)
    (hruns : ∀ ctx s msg, ((sys.machine e.dst).stepAt ctx s msg).2.any Effect.isStop = false)
    (hrecovers : ∀ t s, ((sys.machine e.dst).recoverAt t s).2.any Effect.isStop = false)
    (he : e ∈ (r.state n).net) :
    ∃ m, n ≤ m ∧ (r.event m = some (.deliver e) ∨ r.event m = some (.duplicate e)) := by
  refine Classical.byContradiction fun hnever => ?_
  have hnot (m : Nat) (hm : n ≤ m) :
      r.event m ≠ some (.deliver e) ∧ r.event m ≠ some (.duplicate e) :=
    ⟨fun h => hnever ⟨m, hm, .inl h⟩, fun h => hnever ⟨m, hm, .inr h⟩⟩
  have hkeep (m : Nat) (hm : n ≤ m) : e ∈ (r.state m).net := by
    induction m, hm using le_induction with
    | base => exact he
    | succ m hm ih =>
      cases hev : r.event m with
      | none => exact step_none hev ▸ ih
      | some ev =>
        exact SysState.mem_net_of_step ih (step_some hev) hlossless hcrash hrestart hruns hrecovers
          (fun h => (hnot m hm).1 (h ▸ hev)) (fun h => (hnot m hm).2 (h ▸ hev))
  have hstays (k : Nat) (hk : (r.state k).up e.dst = true) (m : Nat) (hm : k ≤ m) :
      (r.state m).up e.dst = true := by
    induction m, hm using le_induction with
    | base => exact hk
    | succ m hm ih =>
      cases hev : r.event m with
      | none => exact step_none hev ▸ ih
      | some ev => exact SysState.up_of_step hcrash hrestart hruns ih (step_some hev)
  by_cases hup : ∃ k, n ≤ k ∧ (r.state k).up e.dst = true
  · obtain ⟨k, hk, hupk⟩ := hup
    obtain ⟨m, hm, h⟩ := hfair.delivered hlossless hrestart (hstays k hupk) (hkeep k hk)
    exact hnever ⟨m, by omega, h⟩
  · have hdown (m : Nat) (hm : n ≤ m) : (r.state m).up e.dst = false := by
      simpa using fun h => hup ⟨m, hm, h⟩
    obtain ⟨m, hm, hev⟩ := hfair.taken (ob := .start e.dst)
      (fun m hm => ⟨hdown m hm, List.any_eq_true.mpr ⟨e, hkeep m hm, by simp⟩⟩)
      (fun _ _ ⟨_, _, h⟩ => h)
    obtain ⟨-, -, hc'⟩ := SysState.step_start.mp (step_some hev)
    have hup' : (r.state (m + 1)).up e.dst = true := by
      rw [hc', SysState.startMachine, SysState.settle_up_of_running (hrecovers _ _)]
      simp
    simp [hdown (m + 1) (by omega)] at hup'

end Run

/-- `P` leads to `Q`: in every fair run, at every position where `P` holds, `Q` holds at that
position or a later one. -/
def LeadsTo (sys : System σ) (env : EnvModel σ) (P Q : SysState sys → Prop) : Prop :=
  ∀ r : sys.Run env, r.Fair → r.state.LeadsTo P Q

namespace LeadsTo

variable {I P P' Q Q' R : SysState sys → Prop}

/-- The definition of leads-to, without the sets. -/
theorem iff : sys.LeadsTo env P Q ↔
    ∀ r : sys.Run env, r.Fair → ∀ n, P (r.state n) → ∃ m, n ≤ m ∧ Q (r.state m) :=
  Iff.rfl

/--
The proof rule for leads-to (Lamport's WF1), for states that satisfy an invariant `I`. From a
state satisfying `P` and not yet `Q`:

- `step`: every step keeps `P` or reaches `Q`;
- `due`: the obligation `ob` is due;
- `progress`: taking `ob` reaches `Q`;
- `quiet`: no step restarts `ob`, unless it reaches `Q`. Only a timer can be restarted, by a
  step of its machine that arms it, so for any other obligation there is nothing to show and
  the premise is filled in.

Then `P` leads to `Q`: `P` holds until `Q` does, so `ob` stays due and is left to wait, so a
fair run takes it.
-/
theorem ensures_of_invariant (hI : sys.Invariant env I) (ob : Obligation σ)
    (step : ∀ c ev c', I c → P c → ¬Q c → c.step env ev = some c' → P c' ∨ Q c')
    (due : ∀ c, I c → P c → ¬Q c → ob.Due env c)
    (progress : ∀ c c', I c → P c → ¬Q c → c.step env ob.event = some c' → Q c')
    (quiet : ∀ c ev c', I c → P c → ¬Q c → c.step env ev = some c' → ob.Restarted c ev → Q c' := by
      never_restarted) :
    sys.LeadsTo env P Q := by
  intro r hfair n hP
  refine Classical.byContradiction fun hnever => ?_
  have hQ (m : Nat) (hm : n ≤ m) : ¬Q (r.state m) := fun h => hnever ⟨m, hm, h⟩
  have hP (m : Nat) (hm : n ≤ m) : P (r.state m) := by
    induction m, hm using le_induction with
    | base => exact hP
    | succ m hm ih =>
      cases hev : r.event m with
      | none => exact Run.step_none hev ▸ ih
      | some ev =>
        exact (step _ ev _ (hI _ (r.reachable m)) ih (hQ m hm) (Run.step_some hev)).resolve_right
          (hQ (m + 1) (by omega))
  have hquiet (m : Nat) (hm : n ≤ m) : ¬r.Restarts m ob := fun ⟨ev, hev, hrestarted⟩ =>
    hQ (m + 1) (by omega)
      (quiet _ ev _ (hI _ (r.reachable m)) (hP m hm) (hQ m hm) (Run.step_some hev) hrestarted)
  obtain ⟨m, hm, hev⟩ := hfair.taken
    (fun m hm => due _ (hI _ (r.reachable m)) (hP m hm) (hQ m hm)) hquiet
  exact hQ (m + 1) (by omega)
    (progress _ _ (hI _ (r.reachable m)) (hP m hm) (hQ m hm) (Run.step_some hev))

/-- The proof rule for leads-to, with no invariant. -/
theorem ensures (ob : Obligation σ)
    (step : ∀ c ev c', P c → ¬Q c → c.step env ev = some c' → P c' ∨ Q c')
    (due : ∀ c, P c → ¬Q c → ob.Due env c)
    (progress : ∀ c c', P c → ¬Q c → c.step env ob.event = some c' → Q c')
    (quiet : ∀ c ev c', P c → ¬Q c → c.step env ev = some c' → ob.Restarted c ev → Q c' := by
      never_restarted) :
    sys.LeadsTo env P Q :=
  ensures_of_invariant (I := fun _ => True) (fun _ _ => trivial) ob
    (fun c ev c' _ => step c ev c') (fun c _ => due c) (fun c c' _ => progress c c')
    (fun c ev c' _ => quiet c ev c')

/-- What already holds is reached at once. -/
theorem of_imp (h : ∀ c, P c → Q c) : sys.LeadsTo env P Q :=
  fun r _ n hP => ⟨n, Nat.le_refl n, h (r.state n) hP⟩

/-- Leads-to is transitive. -/
theorem trans (h₁ : sys.LeadsTo env P Q) (h₂ : sys.LeadsTo env Q R) : sys.LeadsTo env P R :=
  fun r hfair => ωSequence.leadsTo_trans (h₁ r hfair) (h₂ r hfair)

/-- Leads-to is monotone: it survives a stronger start and a weaker goal. Both may assume an
invariant. -/
theorem mono_of_invariant (hI : sys.Invariant env I) (hP : ∀ c, I c → P' c → P c)
    (hQ : ∀ c, I c → Q c → Q' c) (h : sys.LeadsTo env P Q) : sys.LeadsTo env P' Q' := by
  intro r hfair n hP'
  obtain ⟨m, hm, hQm⟩ := h r hfair n (hP _ (hI _ (r.reachable n)) hP')
  exact ⟨m, hm, hQ _ (hI _ (r.reachable m)) hQm⟩

/-- Leads-to is monotone: it survives a stronger start and a weaker goal. -/
theorem mono (hP : ∀ c, P' c → P c) (hQ : ∀ c, Q c → Q' c) (h : sys.LeadsTo env P Q) :
    sys.LeadsTo env P' Q' :=
  mono_of_invariant (I := fun _ => True) (fun _ _ => trivial) (fun c _ => hP c) (fun c _ => hQ c) h

/-- What each of a family of starts leads to, their union leads to. -/
theorem exists_left {α : Type _} {P : α → SysState sys → Prop}
    (h : ∀ x, sys.LeadsTo env (P x) Q) : sys.LeadsTo env (fun c => ∃ x, P x c) Q :=
  iff.mpr fun r hfair n ⟨x, hx⟩ => iff.mp (h x) r hfair n hx

/-- Leads-to by a measure that goes down: if `P` with measure `n` leads to `Q`, or to `P` with
a smaller measure, then `P` leads to `Q`. -/
theorem induction (f : SysState sys → Nat)
    (h : ∀ n, sys.LeadsTo env (fun c => P c ∧ f c = n) fun c => Q c ∨ (P c ∧ f c < n)) :
    sys.LeadsTo env P Q := by
  refine iff.mpr fun r hfair n hP => ?_
  suffices hk : ∀ k n, P (r.state n) → f (r.state n) = k → ∃ m, n ≤ m ∧ Q (r.state m) from
    hk _ n hP rfl
  intro k
  induction k using Nat.strongRecOn with
  | _ k ih =>
    intro n hP hf
    obtain ⟨m, hm, hQ | ⟨hP', hlt⟩⟩ := iff.mp (h k) r hfair n ⟨hP, hf⟩
    · exact ⟨m, hm, hQ⟩
    · obtain ⟨m', hm', hQ'⟩ := ih _ hlt m hP' rfl
      exact ⟨m', Nat.le_trans hm hm', hQ'⟩

end LeadsTo

end System

end Lanes
