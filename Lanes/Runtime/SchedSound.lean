/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Runtime.Sched
public import Lanes.Runtime.KernelSound
public import Lanes.Proof.Equiv

/-!
What a slot's step does, stated over the semantics. `Sched.Model` is a set of slots with two
ghosts, the messages in flight in the order the semantics sent them and the outputs not yet
handed over; `Model.commit` is one step of one actor. Under an environment whose links are
reliable (`Reliable`, which `Kernel.env` is), a step on the message at the head of a mailbox
coherent with the messages in flight (`Model.Coherent`) is one event of `SysState.step`
(`Model.step_event_of_head`). `Lanes.Runtime.CoresSound` builds the cores' proof on these.

A push to a slot meanwhile commutes with `take` and `put` (`Slot.take_push`, `Slot.put_push`).
-/
@[expose] public section

namespace Lanes.Sched

variable {σ : Signature} {sys : System σ} {env : EnvModel σ}

/-- Every link of `env` is reliable: ordered, and losing and duplicating nothing, as inside one
process. Whether actors crash, start on their own or the process restarts, it may say. -/
def Reliable (env : EnvModel σ) : Prop :=
  ∀ src dst, env.link src dst = Link.reliable

theorem kernel_reliable : Reliable (Kernel.env : EnvModel σ) := fun _ _ => rfl

/-- Every actor's slot, what its last step sent, and the ghosts. -/
structure Model (sys : System σ) where
  slot : (i : σ.Id) → Slot sys i
  /-- The messages of each actor's last step not yet pushed to their receivers' mailboxes. -/
  out : σ.Id → List (Envelope σ)
  /-- Ghost: the messages in flight, oldest first. -/
  net : List (Envelope σ)
  /-- Ghost: the outputs put out and not yet handed over. -/
  outbox : List σ.Out
  /-- The moment the last step was told. -/
  clock : Moment

namespace Model

def blank (sys : System σ) : Model sys where
  slot i := Slot.fresh sys i
  out _ := []
  net := []
  outbox := []
  clock := {}

/-- The system state the scheduler stands for. -/
def abs (m : Model sys) : SysState sys where
  state i := (m.slot i).cell.state
  up i := (m.slot i).cell.up
  net := m.net
  timers i := (m.slot i).cell.timers.map (·.1)
  outbox := m.outbox
  clock := m.clock

def setSlot (m : Model sys) (i : σ.Id) (s : Slot sys i) : Model sys :=
  { m with slot := update m.slot i s }

/-- The messages in flight that the semantics keeps when actor `i` stops: none to `i`, since
every link of `Kernel.env` is reliable. -/
def keep (i : σ.Id) (e : Envelope σ) : Bool :=
  decide (e.dst ≠ i)

theorem keep_eq (i : σ.Id) : keep i = fun e => !decide (e.dst = i) := by
  funext e
  simp [keep]

/-- The messages in flight once the item of a step is taken: a message delivered is no longer. -/
def base (m : Model sys) (i : σ.Id) : Work σ i → List (Envelope σ)
  | .deliver src msg => m.net.erase ⟨src, i, msg⟩
  | _ => m.net

/-- The step of `i` that `j` is, with its item and state taken out of the slot, leaving `s`,
at `now_ms`: the result written back, its messages left to push, and the ghosts updated. -/
def commit (m : Model sys) (i : σ.Id) (s : Slot sys i) (j : Job sys i) (now_ms : Nat) :
    Model sys :=
  { m with
    slot := update m.slot i (s.put now_ms (j.run m.clock)).1
    out := update m.out i (s.put now_ms (j.run m.clock)).2.sends
    net := (if (j.run m.clock).2.any Effect.isStop then (m.base i j.work).filter (keep i)
      else m.base i j.work) ++ (s.put now_ms (j.run m.clock)).2.sends
    outbox := m.outbox ++ (s.put now_ms (j.run m.clock)).2.outputs }

end Model

/-! What a slot's step does, as the semantics' `settle` does it. -/

namespace Slot

variable {i : σ.Id}

@[simp] theorem Commit.reverse_reverse (c : Commit σ i) : c.reverse.reverse = c := by
  simp [Commit.reverse]

theorem performRev_eq (now_ms : Nat) (eff : Effect σ i) (s : Slot sys i) (c : Commit σ i) :
    performRev now_ms (s, c) eff
      = ((perform now_ms (s, c.reverse) eff).1, (perform now_ms (s, c.reverse) eff).2.reverse) := by
  cases eff <;> simp [performRev, perform, Commit.reverse]

theorem foldl_performRev (now_ms : Nat) (effs : List (Effect σ i)) :
    ∀ (s : Slot sys i) (c : Commit σ i), effs.foldl (performRev now_ms) (s, c)
      = ((effs.foldl (perform now_ms) (s, c.reverse)).1,
          (effs.foldl (perform now_ms) (s, c.reverse)).2.reverse) := by
  induction effs with
  | nil => intro s c; simp
  | cons eff effs ih => intro s c; simp only [List.foldl_cons, performRev_eq, ih, Commit.reverse_reverse]

/-- `put` gathers the step's sends, outputs and timers newest first and turns them round once:
it is the fold of `perform`, which appends each, and costs time linear in the effects. -/
theorem put_eq (now_ms : Nat) (r : sys.State i × List (Effect σ i)) (s : Slot sys i) :
    s.put now_ms r =
      match r.2.foldl (perform now_ms) ({ s with cell := { s.cell with state := r.1 } }, {}) with
      | (s, c) => if r.2.any Effect.isStop then down s c else (s, c) := by
  unfold put
  rw [foldl_performRev, show ({} : Commit σ i).reverse = {} from rfl]
  generalize r.2.foldl (perform now_ms) _ = f
  rcases f with ⟨s', c'⟩
  simp

theorem mem_arm {α β : Type} [DecidableEq α] {timers : List (α × β)} {msg : α} {due : β}
    {t : α × β} (h : t ∈ arm timers msg due) : t ∈ timers ∨ t = (msg, due) := by
  unfold arm at h
  split at h
  · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp h
    split
    · exact .inr rfl
    · exact .inl hu
  · simpa using h

theorem arm_mem {α β : Type} [DecidableEq α] (timers : List (α × β)) (msg : α) (due : β) :
    (msg, due) ∈ arm timers msg due := by
  unfold arm
  split
  · rename_i h
    obtain ⟨u, hu, hmsg⟩ := List.any_eq_true.mp h
    have hmsg : u.1 = msg := by simpa using hmsg
    exact List.mem_map.mpr ⟨u, hu, by simp [hmsg]⟩
  · simp

/-- A timer `(msg, due)` is one the slot had, or one an effect arms at `now_ms`. -/
def Timed (now_ms : Nat) (s : Slot sys i) (effs : List (Effect σ i))
    (t : σ.Msg i × Kernel.Due) : Prop :=
  t ∈ s.cell.timers ∨ ∃ delay_ms, Effect.after delay_ms t.1 ∈ effs ∧ t.2.deadline_ms = now_ms + delay_ms

theorem perform_fold_timed (now_ms : Nat) (effs : List (Effect σ i)) :
    ∀ (s : Slot sys i) (c : Commit σ i), ∀ t ∈ (effs.foldl (perform now_ms) (s, c)).1.cell.timers,
      Timed now_ms s effs t := by
  induction effs with
  | nil => intro s c t ht; exact .inl ht
  | cons eff effs ih =>
    intro s c t ht
    rw [List.foldl_cons] at ht
    have later : ∀ {s' : Slot sys i}, Timed now_ms s' effs t →
        (t ∈ s'.cell.timers → Timed now_ms s (eff :: effs) t) → Timed now_ms s (eff :: effs) t :=
      fun h hs => h.elim hs fun ⟨d, hd, e⟩ => .inr ⟨d, List.mem_cons_of_mem _ hd, e⟩
    cases eff with
    | send to msg => exact later (ih _ _ t ht) .inl
    | emit out => exact later (ih _ _ t ht) .inl
    | stop => exact later (ih _ _ t ht) .inl
    | cancel msg => exact later (ih _ _ t ht) fun h => .inl (List.mem_of_mem_eraseP h)
    | after delay_ms msg =>
      refine later (ih _ _ t ht) fun h => ?_
      rcases mem_arm h with h | rfl
      · exact .inl h
      · exact .inr ⟨delay_ms, List.mem_cons_self, rfl⟩

theorem put_timers (now_ms : Nat) (r : sys.State i × List (Effect σ i)) (s : Slot sys i) :
    ∀ t ∈ (s.put now_ms r).1.cell.timers, Timed now_ms s r.2 t := by
  intro t ht
  rw [put_eq] at ht
  have := perform_fold_timed now_ms r.2 { s with cell := { s.cell with state := r.1 } } {} t
  split at ht
  rename_i s' c heq
  rw [heq] at this
  split at ht
  · simp [down] at ht
  · exact this ht

theorem put_arms_last (now_ms delay_ms : Nat) (msg : σ.Msg i) (state : sys.State i)
    (effs : List (Effect σ i))
    (hstop : (effs ++ [Effect.after delay_ms msg]).any Effect.isStop = false) (s : Slot sys i) :
    ∃ token, (msg, ⟨now_ms + delay_ms, token⟩) ∈
      (s.put now_ms (state, effs ++ [Effect.after delay_ms msg])).1.cell.timers := by
  rw [put_eq]
  dsimp only
  rw [hstop, List.foldl_append]
  generalize effs.foldl (perform now_ms) _ = f
  obtain ⟨s', c⟩ := f
  exact ⟨s'.nextToken, by simpa [perform] using arm_mem _ _ _⟩

theorem boot_timers (now_ms : Nat) (s : Slot sys i) :
    ∀ t ∈ (s.boot now_ms).1.cell.timers,
      Timed now_ms s ((sys.actor i).recoverAt {} s.cell.state).2 t :=
  put_timers now_ms _ _

theorem boot_eq (now_ms : Nat) (s : Slot sys i) :
    s.boot now_ms = ({ s with cell := { s.cell with up := true } } : Slot sys i).put now_ms
      ((⟨.start, s.cell.state⟩ : Job sys i).run {}) := rfl

theorem perform_fold (now_ms : Nat) (effs : List (Effect σ i)) :
    ∀ (s : Slot sys i) (cm : Commit σ i) (c : SysState sys),
      c.timers i = s.cell.timers.map (·.1) →
      ({ c with net := c.net ++ cm.sends, outbox := c.outbox ++ cm.outputs }).performAll i effs
        = { c with net := c.net ++ (effs.foldl (perform now_ms) (s, cm)).2.sends
                   outbox := c.outbox ++ (effs.foldl (perform now_ms) (s, cm)).2.outputs
                   timers := update c.timers i
                     ((effs.foldl (perform now_ms) (s, cm)).1.cell.timers.map (·.1)) }
      ∧ (effs.foldl (perform now_ms) (s, cm)).1.cell.state = s.cell.state
      ∧ (effs.foldl (perform now_ms) (s, cm)).1.cell.up = s.cell.up
      ∧ (effs.foldl (perform now_ms) (s, cm)).1.mail = s.mail
      ∧ (effs.foldl (perform now_ms) (s, cm)).1.status = s.status
      ∧ (∀ e ∈ (effs.foldl (perform now_ms) (s, cm)).2.sends, e ∈ cm.sends ∨ e.src = some i) := by
  induction effs with
  | nil =>
    intro s cm c ht
    refine ⟨?_, rfl, rfl, rfl, rfl, fun e he => .inl he⟩
    apply SysState.ext' <;> simp [← ht]
  | cons eff effs ih =>
    intro s cm c ht
    cases eff with
    | send to msg =>
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := ih s { cm with sends := cm.sends ++ [⟨some i, to, msg⟩] } c ht
      refine ⟨?_, h2, h3, h4, h5, fun e he => ?_⟩
      · simp only [SysState.performAll_cons, List.foldl_cons, perform]
        rw [← h1]
        congr 1
        simp [SysState.perform, List.append_assoc]
      · rcases h6 e he with h | h
        · simp only [List.mem_append, List.mem_singleton] at h
          rcases h with h | rfl
          · exact .inl h
          · exact .inr rfl
        · exact .inr h
    | emit out =>
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := ih s { cm with outputs := cm.outputs ++ [out] } c ht
      refine ⟨?_, h2, h3, h4, h5, h6⟩
      simp only [SysState.performAll_cons, List.foldl_cons, perform]
      rw [← h1]
      congr 1
      simp [SysState.perform, List.append_assoc]
    | after delay_ms msg =>
      let due : Kernel.Due := ⟨now_ms + delay_ms, s.nextToken⟩
      let s' : Slot sys i := { s with nextToken := s.nextToken + 1,
                                      cell := { s.cell with timers := arm s.cell.timers msg due } }
      let c' : SysState sys :=
        { c with timers := update c.timers i ((arm s.cell.timers msg due).map (·.1)) }
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ :=
        ih s' { cm with armed := cm.armed ++ [(msg, due)] } c' (by simp [c', s'])
      refine ⟨?_, h2, h3, h4, h5, h6⟩
      simp only [SysState.performAll_cons, List.foldl_cons, perform]
      refine Eq.trans ?_ (h1.trans ?_)
      · congr 1
        apply SysState.ext' <;> simp only [c', SysState.perform, arm, Kernel.map_fst_arm]
        rw [ht]
      · apply SysState.ext' <;> simp only [c', update_update] <;> rfl
    | cancel msg =>
      let s' : Slot sys i :=
        { s with cell := { s.cell with timers := s.cell.timers.eraseP (·.1 = msg) } }
      let c' : SysState sys :=
        { c with timers := update c.timers i ((s.cell.timers.eraseP (·.1 = msg)).map (·.1)) }
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := ih s' cm c' (by simp [c', s'])
      refine ⟨?_, h2, h3, h4, h5, h6⟩
      simp only [SysState.performAll_cons, List.foldl_cons, perform]
      refine Eq.trans ?_ (h1.trans ?_)
      · congr 1
        apply SysState.ext' <;> simp only [c', SysState.perform, map_fst_eraseP]
        rw [ht]
      · apply SysState.ext' <;> simp only [c', update_update] <;> rfl
    | stop =>
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := ih s cm c ht
      refine ⟨?_, h2, h3, h4, h5, h6⟩
      simp only [SysState.performAll_cons, List.foldl_cons, perform]
      rw [← h1]
      rfl

theorem put_settle (now_ms : Nat) (r : sys.State i × List (Effect σ i)) (s : Slot sys i)
    (c : SysState sys) (ht : c.timers i = s.cell.timers.map (·.1)) (hup : c.up i = s.cell.up)
    (henv : Reliable env) :
    c.settle env i r =
      { c with
        state := update c.state i (s.put now_ms r).1.cell.state
        up := update c.up i (s.put now_ms r).1.cell.up
        timers := update c.timers i ((s.put now_ms r).1.cell.timers.map (·.1))
        net := (if r.2.any Effect.isStop then c.net.filter (Model.keep i) else c.net)
          ++ (s.put now_ms r).2.sends
        outbox := c.outbox ++ (s.put now_ms r).2.outputs }
    ∧ (if r.2.any Effect.isStop then (s.put now_ms r).1.cell.up = false
        else (s.put now_ms r).1.cell.up = s.cell.up)
    ∧ (s.put now_ms r).1.status = s.status
    ∧ (s.put now_ms r).1.mail = (if r.2.any Effect.isStop then {} else s.mail)
    ∧ ∀ e ∈ (s.put now_ms r).2.sends, e.src = some i
        ∧ (r.2.any Effect.isStop = true → e.dst ≠ i) := by
  let s0 : Slot sys i := { s with cell := { s.cell with state := r.1 } }
  let c0 : SysState sys := { c with state := update c.state i r.1 }
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := perform_fold now_ms r.2 s0 {} c0 (by simpa [c0, s0] using ht)
  simp only [List.append_nil] at h1
  have hc0 : ({ c0 with net := c0.net, outbox := c0.outbox } : SysState sys) = c0 := rfl
  rw [hc0] at h1
  unfold SysState.settle
  rw [put_eq]
  rcases hf : r.2.foldl (perform now_ms) (s0, {}) with ⟨s', cm⟩
  rw [hf] at h1 h2 h3 h4 h5 h6
  simp only at h1 h2 h3 h4 h5 h6
  have h6' : ∀ e ∈ cm.sends, e.src = some i := fun e he => (h6 e he).resolve_left (by simp)
  change c0.performAll i r.2 = _ at h1
  by_cases hstop : r.2.any Effect.isStop = true
  · simp only [hstop, ite_true, down]
    refine ⟨?_, trivial, h5, trivial, fun e he => ?_⟩
    · rw [h1]
      apply SysState.ext' <;> simp [SysState.down, c0, s0, h2, show ∀ a b, env.link a b = Link.reliable from henv, Link.reliable,
        Model.keep_eq, List.filter_append, update_update]
    · simp only [List.mem_filter, decide_eq_true_eq] at he
      exact ⟨h6' e he.1, fun _ => he.2⟩
  · simp only [hstop, Bool.false_eq_true, ite_false]
    refine ⟨?_, by simpa [s0] using h3, h5, h4, fun e he => ⟨h6' e he, fun h => absurd h (by simp)⟩⟩
    rw [h1]
    apply SysState.ext' <;> simp [c0, s0, h2, h3, ← hup]

@[simp] theorem push_mail (x : Item σ i) (s : Slot sys i) :
    (s.push x).2.mail.toList = s.mail.toList ++ [x] := by
  unfold push; split <;> simp

@[simp] theorem push_cell (x : Item σ i) (s : Slot sys i) : (s.push x).2.cell = s.cell := by
  unfold push; split <;> rfl

theorem push_status (x : Item σ i) (s : Slot sys i) :
    (s.push x).2.status = (if s.status = .idle then .queued else s.status) := by
  unfold push; split <;> simp_all

@[simp] theorem begin_cell (s : Slot sys i) : s.begin.2.cell = s.cell := by
  unfold begin; split <;> rfl
@[simp] theorem begin_mail (s : Slot sys i) : s.begin.2.mail = s.mail := by
  unfold begin; split <;> rfl
@[simp] theorem release_cell (s : Slot sys i) : s.release.2.cell = s.cell := by
  unfold release; split <;> rfl
@[simp] theorem release_mail (s : Slot sys i) : s.release.2.mail = s.mail := by
  unfold release; split <;> rfl

theorem push_fst (x : Item σ i) (s : Slot sys i) : (s.push x).1 = decide (s.status = .idle) := by
  unfold push; split <;> simp_all

/-- What `take` leaves when it gives a step: the state taken out, the status as it was, and the
mailbox and the actor as the step's kind says. -/
theorem take_eq_job {s s' : Slot sys i} {j : Job sys i} (h : s.take = (.job j, s')) :
    j.state = s.cell.state ∧ s'.status = s.status ∧
    ((∃ src msg rest, j.work = .deliver src msg ∧ s.mail.pop? = some (.msg src msg, rest)
        ∧ s.cell.up = true ∧ s'.mail = rest ∧ s'.cell.up = true ∧ s'.cell.timers = s.cell.timers)
     ∨ (∃ src msg rest, j.work = .start ∧ s.mail.pop? = some (.msg src msg, rest)
        ∧ s.cell.up = false ∧ s'.mail = s.mail ∧ s'.cell.up = true
        ∧ s'.cell.timers = s.cell.timers)
     ∨ (∃ msg due rest, j.work = .timeout msg ∧ s.mail.pop? = some (.timer msg due, rest)
        ∧ s.cell.up = true ∧ (msg, due) ∈ s.cell.timers ∧ s'.mail = rest ∧ s'.cell.up = true
        ∧ s'.cell.timers = s.cell.timers.eraseP (·.1 = msg))) := by
  unfold take at h
  split at h
  · cases h
  · next src msg rest hpop =>
    by_cases hup : s.cell.up = true
    · simp only [hup, ite_true, Prod.mk.injEq, Taken.job.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨rfl, rfl, .inl ⟨src, msg, rest, rfl, hpop, hup, rfl, rfl, rfl⟩⟩
    · simp only [hup, Bool.false_eq_true, ite_false, Prod.mk.injEq, Taken.job.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨rfl, rfl, .inr (.inl ⟨src, msg, rest, rfl, hpop, by simpa using hup, rfl, rfl, rfl⟩)⟩
  · next msg due rest hpop =>
    split at h
    · next hok =>
      simp only [Prod.mk.injEq, Taken.job.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp only [Bool.and_eq_true, List.contains_iff_mem] at hok
      exact ⟨rfl, rfl, .inr (.inr ⟨msg, due, rest, rfl, hpop, hok.1, hok.2, rfl, by simp [hok.1], rfl⟩)⟩
    · cases h

theorem take_eq_stale {s s' : Slot sys i} (h : s.take = (.stale, s')) :
    ∃ msg due, s.mail.toList = .timer msg due :: s'.mail.toList ∧ s'.cell = s.cell
      ∧ s'.status = s.status := by
  unfold take at h
  split at h
  · cases h
  · split at h <;> cases h
  · next msg due rest hpop =>
    split at h
    · cases h
    · simp only [Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      exact ⟨msg, due, Fifo.toList_of_pop? hpop, rfl, rfl⟩

end Slot

/-! The messages in flight are in the mailboxes and the messages not yet pushed, link by link in
order. -/

/-- The messages from `src` among the items of a mailbox of `dst`. -/
def mailEnvs (dst : σ.Id) (src : Option σ.Id) (items : List (Item σ dst)) : List (Envelope σ) :=
  items.filterMap fun
    | .msg s m => if s = src then some ⟨s, dst, m⟩ else none
    | .timer _ _ => none

namespace Model

/-- The messages a sender's step sent and not yet pushed: none from outside. -/
def pend (out : σ.Id → List (Envelope σ)) : Option σ.Id → List (Envelope σ)
  | none => []
  | some j => out j

/-- On every link, the messages in flight are those in the receiver's mailbox, then those the
sender has not pushed yet, in order. -/
def Coherent (m : Model sys) : Prop :=
  ∀ src dst, m.net.filter (onLink src dst)
    = mailEnvs dst src (m.slot dst).mail.toList ++ (pend m.out src).filter (onLink src dst)

end Model

@[simp] theorem mailEnvs_nil (dst : σ.Id) (src : Option σ.Id) : mailEnvs dst src [] = [] := rfl

theorem mailEnvs_append (dst : σ.Id) (src : Option σ.Id) (a b : List (Item σ dst)) :
    mailEnvs dst src (a ++ b) = mailEnvs dst src a ++ mailEnvs dst src b := by
  simp [mailEnvs, List.filterMap_append]

@[simp] theorem mailEnvs_timer (dst : σ.Id) (src : Option σ.Id) (msg : σ.Msg dst) (due : Kernel.Due)
    (l : List (Item σ dst)) : mailEnvs dst src (.timer msg due :: l) = mailEnvs dst src l := by
  simp [mailEnvs]

theorem mailEnvs_msg (dst : σ.Id) (src s : Option σ.Id) (msg : σ.Msg dst) (l : List (Item σ dst)) :
    mailEnvs dst src (.msg s msg :: l)
      = (if s = src then [⟨s, dst, msg⟩] else []) ++ mailEnvs dst src l := by
  by_cases h : s = src <;> simp [mailEnvs, h]

theorem mem_mailEnvs {dst : σ.Id} {src : Option σ.Id} {l : List (Item σ dst)} {e : Envelope σ}
    (h : e ∈ mailEnvs dst src l) : e.src = src ∧ e.dst = dst := by
  simp only [mailEnvs, List.mem_filterMap] at h
  obtain ⟨x, -, hx⟩ := h
  cases x with
  | msg s m =>
    simp only at hx
    split at hx
    · cases hx; simp_all
    · cases hx
  | timer _ _ => cases hx

theorem filter_onLink_eq_nil {src : Option σ.Id} {dst : σ.Id} {l : List (Envelope σ)}
    (h : ∀ e ∈ l, e.src ≠ src ∨ e.dst ≠ dst) : l.filter (onLink src dst) = [] := by
  rw [List.filter_eq_nil_iff]
  intro e he
  rcases h e he with h | h <;> simp [onLink, h]


namespace Model

variable {m : Model sys}

@[simp] theorem setSlot_slot (m : Model sys) (i : σ.Id) (s : Slot sys i) :
    (m.setSlot i s).slot = update m.slot i s := rfl

@[simp] theorem abs_clock (m : Model sys) : m.abs.clock = m.clock := rfl
@[simp] theorem commit_clock (m : Model sys) (i : σ.Id) (s : Slot sys i) (j : Job sys i) (n : Nat) :
    (m.commit i s j n).clock = m.clock := rfl
@[simp] theorem setSlot_out (m : Model sys) (i : σ.Id) (s : Slot sys i) :
    (m.setSlot i s).out = m.out := rfl
@[simp] theorem setSlot_net (m : Model sys) (i : σ.Id) (s : Slot sys i) :
    (m.setSlot i s).net = m.net := rfl
@[simp] theorem setSlot_outbox (m : Model sys) (i : σ.Id) (s : Slot sys i) :
    (m.setSlot i s).outbox = m.outbox := rfl
@[simp] theorem setSlot_clock (m : Model sys) (i : σ.Id) (s : Slot sys i) :
    (m.setSlot i s).clock = m.clock := rfl
theorem slot_update_apply {i k : σ.Id} {s : Slot sys i} {f : (j : σ.Id) → Slot sys j}
    (P : (j : σ.Id) → Slot sys j → Prop) (hi : P i s) (hk : k ≠ i → P k (f k)) :
    P k (update f i s k) := by
  by_cases h : k = i
  · subst h; simpa using hi
  · simpa [h] using hk h

/-- Only the mailboxes' messages, the messages not pushed and the ghost of the messages in
flight matter to coherence. -/
theorem Coherent.of_mail {m' : Model sys} (h : m.Coherent) (hnet : m'.net = m.net)
    (hout : m'.out = m.out)
    (hmail : ∀ k src, mailEnvs k src (m'.slot k).mail.toList = mailEnvs k src (m.slot k).mail.toList) :
    m'.Coherent := by
  intro src dst
  rw [hnet, hmail, hout]
  exact h src dst

theorem Coherent.setSlot (h : m.Coherent) {i : σ.Id} {s : Slot sys i}
    (hs : s.mail.toList = (m.slot i).mail.toList) : (m.setSlot i s).Coherent := by
  refine h.of_mail rfl rfl fun k src => ?_
  by_cases hk : k = i
  · subst hk; simp [hs]
  · simp [hk]

end Model


namespace Model

variable {m : Model sys}

theorem filter_keep_onLink (i : σ.Id) (src : Option σ.Id) (dst : σ.Id) (l : List (Envelope σ)) :
    (l.filter (keep i)).filter (onLink src dst)
      = if dst = i then [] else l.filter (onLink src dst) := by
  rw [List.filter_filter]
  split
  · next h =>
    subst h
    rw [List.filter_eq_nil_iff]
    intro e _
    simp_all [onLink, keep_eq]
  · next h =>
    congr 1
    funext e
    by_cases hon : onLink src dst e = true
    · have hd : e.dst = dst := by simp [onLink] at hon; exact hon.2
      simp [hon, keep, hd, h]
    · simp [hon]

/-- Taking the next item out keeps the mailboxes coherent with the messages in flight once the
message delivered, if any, is no longer. -/
theorem Coherent.take (h : m.Coherent) {i : σ.Id} {j : Job sys i} {s : Slot sys i}
    (htake : (m.slot i).take = (.job j, s)) :
    ({ m.setSlot i s with net := m.base i j.work } : Model sys).Coherent := by
  obtain ⟨-, -, hcase⟩ := Slot.take_eq_job htake
  rcases hcase with ⟨src₀, msg, rest, hw, hpop, -, hmail, -, -⟩
      | ⟨src₀, msg, rest, hw, hpop, -, hmail, -, -⟩ | ⟨msg, due, rest, hw, hpop, -, -, hmail, -, -⟩
  · have hlist := Fifo.toList_of_pop? hpop
    intro src dst
    simp only [hw, base, setSlot_slot]
    by_cases hq : onLink src dst ⟨src₀, i, msg⟩ = true
    · have hs : src₀ = src ∧ i = dst := by simpa [onLink] using hq
      obtain ⟨rfl, rfl⟩ := hs
      rw [filter_erase_of_pos _ _ hq, h src₀ i, hlist, mailEnvs_msg]
      simp [hmail]
    · have hq' : onLink src dst ⟨src₀, i, msg⟩ = false := by simpa using hq
      rw [filter_erase_of_neg _ _ hq', h src dst]
      by_cases hd : dst = i
      · subst hd
        have : ¬ src₀ = src := fun hs => hq (by simp [onLink, hs])
        simp [hlist, mailEnvs_msg, this, hmail]
      · simp [hd]
  · refine h.of_mail (by simp [hw, base]) rfl fun k src => ?_
    by_cases hk : k = i
    · subst hk; simp [hmail]
    · simp [hk]
  · refine h.of_mail (by simp [hw, base]) rfl fun k src => ?_
    by_cases hk : k = i
    · subst hk; simp [hmail, Fifo.toList_of_pop? hpop]
    · simp [hk]

theorem Coherent.stale (h : m.Coherent) {i : σ.Id} {s : Slot sys i}
    (htake : (m.slot i).take = (.stale, s)) : (m.setSlot i s).Coherent := by
  obtain ⟨msg, due, hmail, -, -⟩ := Slot.take_eq_stale htake
  refine h.of_mail rfl rfl fun k src => ?_
  by_cases hk : k = i
  · subst hk; simp [hmail]
  · simp [hk]

/-- A step written back keeps the mailboxes coherent: its messages are those not yet pushed,
and if it stopped the actor, nothing in flight is for it any more. -/
theorem coherent_commit {i : σ.Id} {j : Job sys i} {s : Slot sys i}
    (h1 : ({ m.setSlot i s with net := m.base i j.work } : Model sys).Coherent)
    (now_ms : Nat) (hout : m.out i = [])
    (hstop : (j.run m.clock).2.any Effect.isStop = true → ∀ k, ∀ e ∈ m.out k, e.dst ≠ i) :
    (m.commit i s j now_ms).Coherent := by
  obtain ⟨-, -, -, hmail', hsends⟩ :=
    Slot.put_settle now_ms (j.run m.clock) s (m.setSlot i s).abs (by simp [abs]) (by simp [abs]) kernel_reliable
  have hpend : ∀ src, pend (m.commit i s j now_ms).out src
      = if src = some i then (s.put now_ms (j.run m.clock)).2.sends else pend m.out src := by
    intro src
    cases src with
    | none => simp [pend]
    | some k =>
      by_cases hk : k = i
      · subst hk; simp [pend, Model.commit]
      · simp [pend, Model.commit, hk]
  have hnil : ∀ src dst, src ≠ some i →
      (s.put now_ms (j.run m.clock)).2.sends.filter (onLink src dst) = [] := fun src dst hs =>
    filter_onLink_eq_nil fun e he => .inl ((hsends e he).1 ▸ fun h' => hs h'.symm)
  intro src dst
  have h1' := h1 src dst
  simp only [setSlot_slot, setSlot_out] at h1'
  rw [hpend]
  simp only [Model.commit, List.filter_append]
  by_cases hstop' : (j.run m.clock).2.any Effect.isStop = true
  · simp only [hstop', ite_true, filter_keep_onLink] at hmail' ⊢
    by_cases hd : dst = i
    · subst hd
      have hsnil : (s.put now_ms (j.run m.clock)).2.sends.filter (onLink src dst) = [] :=
        filter_onLink_eq_nil fun e he => .inr ((hsends e he).2 hstop')
      simp only [ite_true, List.nil_append, hsnil, update_self, hmail', Fifo.toList_empty,
        mailEnvs_nil]
      split
      · exact hsnil.symm
      · cases src with
        | none => rfl
        | some k =>
          exact (filter_onLink_eq_nil fun e he => .inr (hstop hstop' k e he)).symm
    · simp only [hd, ite_false, ne_eq, not_false_eq_true, update_of_ne, h1']
      split
      · next hs => subst hs; simp [pend, hout]
      · next hs => simp [hnil src dst hs]
  · simp only [hstop', Bool.false_eq_true, ite_false] at hmail' ⊢
    rw [h1']
    have hm : mailEnvs dst src (update m.slot i (s.put now_ms (j.run m.clock)).1 dst).mail.toList
        = mailEnvs dst src (update m.slot i s dst).mail.toList := by
      by_cases hd : dst = i
      · subst hd; simp [hmail']
      · simp [hd]
    rw [hm]
    split
    · next hs => subst hs; simp [pend, hout]
    · next hs => simp [hnil src dst hs]

end Model




namespace Model

variable {m : Model sys}

theorem abs_setSlot {i : σ.Id} {s : Slot sys i} (h : s.cell = (m.slot i).cell) :
    (m.setSlot i s).abs = m.abs := by
  refine SysState.ext' ?_ ?_ ?_ ?_ ?_
  · funext k; by_cases hk : k = i
    · subst hk; simp [abs, h]
    · simp [abs, hk]
  · funext k; by_cases hk : k = i
    · subst hk; simp [abs, h]
    · simp [abs, hk]
  · rfl
  · funext k; by_cases hk : k = i
    · subst hk; simp [abs, h]
    · simp [abs, hk]
  · rfl

theorem abs_commit (m : Model sys) (i : σ.Id) (s : Slot sys i) (j : Job sys i) (now_ms : Nat) :
    (m.commit i s j now_ms).abs =
      { m.abs with
        state := update m.abs.state i (s.put now_ms (j.run m.clock)).1.cell.state
        up := update m.abs.up i (s.put now_ms (j.run m.clock)).1.cell.up
        timers := update m.abs.timers i ((s.put now_ms (j.run m.clock)).1.cell.timers.map (·.1))
        net := (if (j.run m.clock).2.any Effect.isStop then (m.base i j.work).filter (keep i)
          else m.base i j.work) ++ (s.put now_ms (j.run m.clock)).2.sends
        outbox := m.abs.outbox ++ (s.put now_ms (j.run m.clock)).2.outputs } := by
  refine SysState.ext' ?_ ?_ ?_ ?_ ?_
  · exact apply_update (fun _ (c : Slot sys _) => c.cell.state) m.slot i _
  · exact apply_update (fun _ (c : Slot sys _) => c.cell.up) m.slot i _
  · rfl
  · exact apply_update (fun _ (c : Slot sys _) => c.cell.timers.map (·.1)) m.slot i _
  · rfl

/-- The head of a mailbox is the oldest message on its link, so the semantics may deliver it. -/
theorem deliverable_head (h : m.Coherent) {i : σ.Id} {src : Option σ.Id} {msg : σ.Msg i}
    {rest : Fifo (Item σ i)} (hpop : (m.slot i).mail.pop? = some (.msg src msg, rest)) :
    m.net.filter (onLink src i) = ⟨src, i, msg⟩ :: (mailEnvs i src rest.toList
      ++ (pend m.out src).filter (onLink src i)) := by
  rw [h src i, Fifo.toList_of_pop? hpop, mailEnvs_msg]
  simp

/-- One step of an actor is the semantics' event for it: a delivery, a start or a timer, given
that a message at the head of the actor's mailbox is the oldest in flight on its link. -/
theorem step_event_of_head (henv : Reliable env) {i : σ.Id} {j : Job sys i} {s : Slot sys i}
    (hhead : ∀ src msg rest, (m.slot i).mail.pop? = some (.msg src msg, rest) →
      ∃ tail, m.net.filter (onLink src i) = ⟨src, i, msg⟩ :: tail)
    (now_ms : Nat) (htake : (m.slot i).take = (.job j, s)) :
    m.abs.step env j.work.event = some (m.commit i s j now_ms).abs := by
  obtain ⟨hstate, -, hcase⟩ := Slot.take_eq_job htake
  rcases hcase with ⟨src, msg, rest, hw, hpop, hup, -, hup', htimers⟩
      | ⟨src, msg, rest, hw, hpop, hup, -, hup', htimers⟩
      | ⟨msg, due, rest, hw, hpop, hup, hmem, -, hup', htimers⟩
  · obtain ⟨tail, hhead⟩ := hhead src msg rest hpop
    rw [hw]
    apply SysState.step_deliver.mpr
    refine ⟨by simpa [abs] using hup, ?_, ?_⟩
    · have hlink : (⟨src, i, msg⟩ : Envelope σ).sameLink = onLink src i := by
        funext x
        simp only [Envelope.sameLink, onLink]
        congr 1 <;> exact decide_eq_decide.mpr eq_comm
      simp [SysState.deliverable, show ∀ a b, env.link a b = Link.reliable from henv, Link.reliable, abs, hlink, ← List.head?_filter,
        hhead]
    · have hrun : (sys.actor i).stepAt { toMoment := m.abs.clock, src := .ofSrc src }
          (m.abs.state i) msg = (j.run m.clock) := by
        simp [Job.run, hw, hstate, abs]
      rw [abs_commit, SysState.handle]
      obtain ⟨hset, -⟩ := Slot.put_settle now_ms (j.run m.clock) s { m.abs with net := m.abs.net.erase ⟨src, i, msg⟩ }
        (by simp [abs, htimers]) (by simp [abs, hup, hup']) henv
      simp only at hset ⊢
      rw [hrun, hset]
      simp [base, hw, abs]
  · rw [hw]
    apply SysState.step_start.mpr
    refine ⟨by simpa [abs] using hup, .inl ?_, ?_⟩
    · obtain ⟨tail, hhead⟩ := hhead src msg rest hpop
      have hmem : (⟨src, i, msg⟩ : Envelope σ) ∈ m.net := by
        have : (⟨src, i, msg⟩ : Envelope σ) ∈ m.net.filter (onLink src i) := by simp [hhead]
        exact (List.mem_filter.mp this).1
      simp only [SysState.hasMail, abs, List.any_eq_true, decide_eq_true_eq]
      exact ⟨_, hmem, rfl⟩
    · have hrun : (sys.actor i).recoverAt m.abs.clock (m.abs.state i) = (j.run m.clock) := by
        simp [Job.run, hw, hstate, abs]
      rw [abs_commit, SysState.startActor]
      obtain ⟨hset, -⟩ := Slot.put_settle now_ms (j.run m.clock) s { m.abs with up := update m.abs.up i true }
        (by simp [abs, htimers]) (by simp [abs, hup']) henv
      simp only at hset ⊢
      rw [hrun, hset]
      apply SysState.ext' <;> simp [base, hw, abs, update_update]
  · rw [hw]
    apply SysState.step_timeout.mpr
    refine ⟨by simpa [abs] using hup, ?_, ?_⟩
    · simp only [abs, List.mem_map]
      exact ⟨(msg, due), hmem, rfl⟩
    · have hrun : (sys.actor i).stepAt { toMoment := m.abs.clock, src := .timer }
          (m.abs.state i) msg = (j.run m.clock) := by
        simp [Job.run, hw, hstate, abs]
      rw [abs_commit, SysState.handle]
      obtain ⟨hset, -⟩ := Slot.put_settle now_ms (j.run m.clock) s
        { m.abs with timers := update m.abs.timers i ((m.abs.timers i).erase msg) }
        (by simp [abs, htimers, map_fst_eraseP]) (by simp [abs, hup, hup']) henv
      simp only at hset ⊢
      rw [hrun, hset]
      apply SysState.ext' <;> simp [base, hw, abs, update_update]

/-- One step of an actor is the semantics' event for it: a delivery, a start or a timer. -/
theorem step_event (henv : Reliable env) (h : m.Coherent) {i : σ.Id} {j : Job sys i}
    {s : Slot sys i} (now_ms : Nat) (htake : (m.slot i).take = (.job j, s)) :
    m.abs.step env j.work.event = some (m.commit i s j now_ms).abs :=
  step_event_of_head henv (fun _ _ _ hpop => ⟨_, deliverable_head h hpop⟩) now_ms htake

end Model


/-! The step function runs outside the slot's lock: between `take` and `put` only pushes reach
the slot, and they commute with both. -/

namespace Slot

variable {i : σ.Id}

/-- Two slots that differ at most in how their mailboxes' queues are laid out. -/
def Same (a b : Slot sys i) : Prop :=
  a.cell = b.cell ∧ a.status = b.status ∧ a.nextToken = b.nextToken
    ∧ a.mail.toList = b.mail.toList

theorem push_of_ne_idle {s : Slot sys i} (x : Item σ i) (hst : s.status ≠ .idle) :
    (s.push x).2 = { s with mail := s.mail.push x } := by
  simp [push, hst]

/-- A push to the actor while its core steps it does not change what the step took. -/
theorem take_push {s : Slot sys i} (x : Item σ i) (hst : s.status ≠ .idle)
    (hne : s.mail.toList ≠ []) :
    ((s.push x).2.take).1 = (s.take).1 ∧ Same ((s.push x).2.take).2 ((s.take).2.push x).2 := by
  rw [push_of_ne_idle x hst]
  cases hpop : s.mail.pop? with
  | none => exact absurd (Fifo.pop?_eq_none.mp hpop) hne
  | some p =>
    obtain ⟨a, rest⟩ := p
    have hl := Fifo.toList_of_pop? hpop
    cases hpop' : (s.mail.push x).pop? with
    | none =>
      have := Fifo.pop?_eq_none.mp hpop'
      simp [hl] at this
    | some p' =>
      obtain ⟨a', rest'⟩ := p'
      have hl' := Fifo.toList_of_pop? hpop'
      rw [Fifo.toList_push, hl] at hl'
      simp only [List.cons_append, List.cons.injEq] at hl'
      obtain ⟨rfl, hrest⟩ := hl'
      cases a with
      | msg src m =>
        by_cases hup : s.cell.up = true
        · simp only [take, hpop, hpop', hup, ite_true]
          exact ⟨by simp, by simp [Same, push, hst, hrest]⟩
        · simp only [take, hpop, hpop', hup, Bool.false_eq_true, ite_false]
          exact ⟨by simp, by simp [Same, push, hst]⟩
      | timer m due =>
        by_cases hok : (s.cell.up && s.cell.timers.contains (m, due)) = true
        · simp only [take, hpop, hpop', hok, ite_true]
          exact ⟨by simp, by simp [Same, push, hst, hrest]⟩
        · simp only [take, hpop, hpop', hok, Bool.false_eq_true, ite_false]
          exact ⟨by simp, by simp [Same, push, hst, hrest]⟩

theorem perform_fold_mail (now_ms : Nat) (effs : List (Effect σ i)) :
    ∀ (s : Slot sys i) (c : Commit σ i) (q : Fifo (Item σ i)),
      effs.foldl (perform now_ms) ({ s with mail := q }, c)
        = ({ (effs.foldl (perform now_ms) (s, c)).1 with mail := q },
            (effs.foldl (perform now_ms) (s, c)).2) := by
  induction effs with
  | nil => intro s c q; rfl
  | cons eff effs ih =>
    intro s c q
    cases eff <;> simp only [List.foldl_cons, perform] <;> rw [← ih] <;> rfl

/-- A push to the actor while its core steps it is as if it came before the step: kept, or
dropped with the actor's mail if the step stops it. -/
theorem put_push (now_ms : Nat) (r : sys.State i × List (Effect σ i)) {s : Slot sys i}
    (x : Item σ i) (hst : s.status ≠ .idle) :
    ((s.push x).2.put now_ms r).1
      = if r.2.any Effect.isStop then (s.put now_ms r).1 else ((s.put now_ms r).1.push x).2 := by
  rw [push_of_ne_idle x hst, put_eq, put_eq]
  let s0 : Slot sys i := { s with cell := { s.cell with state := r.1 } }
  have h := perform_fold_mail now_ms r.2 s0 {} (s.mail.push x)
  let t0 := update (SysState.blank sys).timers i (s0.cell.timers.map (·.1))
  let c0 : SysState sys := { SysState.blank sys with timers := t0 }
  obtain ⟨-, -, -, hmail, hstatus, -⟩ :=
    perform_fold now_ms r.2 s0 {} c0 (by simp [c0, t0])
  rw [show ({ ({ s with mail := s.mail.push x } : Slot sys i) with
      cell := { s.cell with state := r.1 } } : Slot sys i) = { s0 with mail := s.mail.push x }
      from rfl, h]
  rcases hf : r.2.foldl (perform now_ms) (s0, {}) with ⟨s1, c⟩
  rw [hf] at hmail hstatus
  simp only at hmail hstatus ⊢
  by_cases hstop : r.2.any Effect.isStop = true
  · simp [hstop, down]
  · simp only [hstop, Bool.false_eq_true, ite_false]
    have hst1 : s1.status ≠ .idle := by rw [hstatus]; exact hst
    rw [push_of_ne_idle x hst1, hmail]

end Slot

end Lanes.Sched
