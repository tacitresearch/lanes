/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Runtime.Plan
public import Lanes.Runtime.SchedSound
public import Lanes.Proof.List.Basic

/-!
The spec of a loop a core (issue #415): what the loops of a process do, as one value and its
transitions, each labelled with the events of the semantics it is. It is written before the
code (rule 1.2). `Refines` is its promise, proved in `Lanes/Runtime/CoresSound.lean`
(`Cores.refines`) as `Sched.Run.reachable` is of the free-running scheduler;
`Tests/Cores.lean` checks it on small bounds, through `successors`, whose every transition is a
`Step` (`successors_step`).

An actor lives on one core for its life (`Plan.home`), and only that core's thread touches its
state and its mailbox. A message crosses a thread in one place: from the core that sent it to
the inbox of the receiver's core, a `Mailbox.Box` that any thread posts to and its core drains.

- The process starts every actor of `sys.boot` in order (`Sched.Slot.boot`) before any core
  runs, and puts what each sent in its receiver's mailbox.
- A core steps one of its actors on the next item of that actor's mailbox, as the scheduler
  does (`Sched.Slot.take`, `Sched.Slot.put`).
- What the step sent to actors of its own core is in their mailboxes when the step is done.
- What it sent to other cores the core posts, one message at a time and in order, to the
  inbox of each receiver's core, before it steps again. A message that finds `mail_max` in the
  inbox is not posted (`Mailbox.post` overflows): the process restarts, as it does today past
  `mailCapacity` (rule 3.8).
- A core drains its inbox into its actors' mailboxes, oldest first, all at once.
- The mailboxes of one core's actors hold at most `held_max` items between them (`Within`): a
  transition that would put more there is not taken, and the process restarts, as it does past
  `mail_max`.
- An input comes to any core. For an actor of another core it goes through that core's
  inbox, and is refused while `inbox_max` inputs wait there. It arrives, as the semantics
  counts it, when its core drains it: inputs to one actor that came to different cores are
  then handled in the order they were posted.
- A timer rings once while it is pending and not yet in its actor's mailbox: a core checks the
  actor's pending timers before it rings one.
- Which core a connection of a client goes to is no event of the semantics: its spec is
  `Http.Acceptor.step` (`Lanes/Web/Http/Accept.lean`).
- A step that stops its actor is taken only when no message to that actor waits in a core's
  hands or in its core's inbox (`Model.Clear`), since the semantics drops every message to it at
  once. One way a core knows it is a lock of the process: a core holds it shared from a step
  that sends to another core to its last post, and a step that stops takes it alone and then
  drains its core's inbox, so that no core has a message left to post.
-/

@[expose] public section

namespace Lanes.Cores

open Lanes.Sched (Slot Item Job Work Reliable)

variable {σ : Signature} {sys : System σ} {env : EnvModel σ}

/-- The state of every core of a process. -/
structure Model (sys : System σ) where
  slot : (i : σ.Id) → Slot sys i
  /-- What reached each core from the others and is not yet in its actors' mailboxes. -/
  inbox : Nat → Mailbox.Box (Post σ)
  /-- The messages of each core's last step to other cores, not yet in their inboxes. -/
  out : Nat → List (Envelope σ)
  /-- Ghost: the messages in flight, oldest first. -/
  net : List (Envelope σ)
  /-- Ghost: the outputs put out and not yet handed over. -/
  outbox : List σ.Out
  /-- The moment the last step was told. -/
  clock : Moment

namespace Model

def blank (sys : System σ) : Model sys where
  slot i := Slot.fresh sys i
  inbox _ := {}
  out _ := []
  net := []
  outbox := []
  clock := {}

/-- The system state the cores stand for. -/
def abs (m : Model sys) : SysState sys where
  state i := (m.slot i).cell.state
  up i := (m.slot i).cell.up
  net := m.net
  timers i := (m.slot i).cell.timers.map (·.1)
  outbox := m.outbox
  clock := m.clock

def setSlot (m : Model sys) (i : σ.Id) (s : Slot sys i) : Model sys :=
  { m with slot := update m.slot i s }

/-- Put `x` in `i`'s mailbox: what `i`'s core does, and no other. -/
def deliverTo (m : Model sys) (i : σ.Id) (x : Item σ i) : Model sys :=
  m.setSlot i ((m.slot i).push x).2

/-- What posting `x` to core `c`'s inbox answers. -/
def offer (p : Plan σ) (m : Model sys) (c : Nat) (x : Post σ) : Mailbox.Posted × Mailbox.Box (Post σ) :=
  Mailbox.post p.bounds x.kind x (m.inbox c)

/-- An input arrives: it is in its actor's mailbox and in flight. -/
def arrive (m : Model sys) (x : σ.In) : Model sys :=
  match sys.accept x with
  | ⟨i, msg⟩ => { m.deliverTo i (.msg none msg) with net := m.net ++ [⟨none, i, msg⟩] }

/-- What a core does with a post it drained: an input arrives, and a message is delivered to the
mailbox. -/
def land (m : Model sys) : Post σ → Model sys
  | .input x => m.arrive x
  | .mail e => m.deliverTo e.dst (.msg e.src e.msg)

/-- Core `c` drains its inbox (`Mailbox.drain`) into its actors' mailboxes, oldest first. -/
def drain (m : Model sys) (c : Nat) : Model sys :=
  match Mailbox.drain (m.inbox c) with
  | (posts, box) => posts.foldl land { m with inbox := update m.inbox c box }

/-- The events of core `c`'s drain: each input it drains arrives. -/
def drained (m : Model sys) (c : Nat) : List (Event σ) :=
  (Mailbox.drain (m.inbox c)).1.filterMap Post.event?

/-- The messages in flight once the item of a step is taken: a message delivered is no longer. -/
def base (m : Model sys) (i : σ.Id) : Work σ i → List (Envelope σ)
  | .deliver src msg => m.net.erase ⟨src, i, msg⟩
  | _ => m.net

/-- The step of `i` that `j` is, with its item and state taken out of the slot, leaving `s`, at
`now_ms`. The result is written back, what it sent to its own core is in the mailboxes, what it
sent to other cores is left to post, and the ghosts are updated. -/
def commit (p : Plan σ) (m : Model sys) (i : σ.Id) (s : Slot sys i) (j : Job sys i)
    (now_ms : Nat) : Model sys :=
  let put := s.put now_ms (j.run m.clock)
  let (here, away) := p.split i put.2.sends
  let m' := here.foldl (fun m e => m.deliverTo e.dst (.msg e.src e.msg)) (m.setSlot i put.1)
  { m' with
    out := update m.out (p.home i) away
    net := (if (j.run m.clock).2.any Effect.isStop then (m.base i j.work).filter (Sched.Model.keep i)
      else m.base i j.work) ++ put.2.sends
    outbox := m.outbox ++ put.2.outputs }

/-- Start `i` (`Sched.Slot.boot`), and put what it sent in its receivers' mailboxes. -/
def bootOne (m : Model sys) (i : σ.Id) : Model sys :=
  let booted := (m.slot i).boot 0
  let m' := booted.2.sends.foldl (fun m e => m.deliverTo e.dst (.msg e.src e.msg)) (m.setSlot i booted.1)
  { m' with
    net := (if !booted.1.cell.up then m.net.filter (Sched.Model.keep i) else m.net)
      ++ booted.2.sends
    outbox := m.outbox ++ booted.2.outputs }

/-- The cores as the process starts them: every actor of `sys.boot` started, in order. -/
def init (sys : System σ) : Model sys :=
  sys.boot.foldl bootOne (blank sys)

/-- The mailboxes of core `c`'s actors hold at most `held_max` items between them. -/
def Holds (p : Plan σ) (m : Model sys) (c : Nat) : Prop :=
  ∀ ids : List σ.Id, ids.Nodup → (∀ i ∈ ids, p.home i = c) →
    (ids.map fun i => (m.slot i).mail.toList.length).sum ≤ p.held_max

/-- Every core's actors' mailboxes are within `held_max`. -/
def Within (p : Plan σ) (m : Model sys) : Prop := ∀ c, m.Holds p c

/-- No message to `i` waits in a core's hands or in its core's inbox: a step that stops `i` may
be taken. -/
def Clear (p : Plan σ) (m : Model sys) (i : σ.Id) : Prop :=
  (∀ j, ∀ e ∈ m.out (p.home j), e.dst ≠ i) ∧ ∀ e, .mail e ∈ (m.inbox (p.home i)).toList → e.dst ≠ i

end Model

/-- One transition of the cores, and the events of the semantics it is: none, one, or for a
step the moment it is told and the step. -/
inductive Step (p : Plan σ) : Model sys → List (Event σ) → Model sys → Prop
  /-- An input comes to the core its actor lives on, and arrives. -/
  | input (m : Model sys) (x : σ.In) (hheld : (m.arrive x).Within p) : Step p m [.input x] (m.arrive x)
  /-- An input comes to core `c`, where its actor does not live, and the inbox of its actor's
  core takes it. -/
  | forward (m : Model sys) (x : σ.In) (c : Nat) (haway : p.home (sys.accept x).1 ≠ c)
    (w : Bool) (box : Mailbox.Box (Post σ))
    (hpost : m.offer p (p.home (sys.accept x).1) (.input x) = (.taken w, box)) :
    Step p m [] { m with inbox := update m.inbox (p.home (sys.accept x).1) box }
  /-- A timer of `i` that is pending and not in its mailbox goes off, whenever its core's clock
  says, or not at all: whether it is still pending is checked again when it is taken. A core
  whose agenda keeps entries for timers cancelled since looks at the actor's pending timers
  before it rings one. -/
  | ring (m : Model sys) (i : σ.Id) (msg : σ.Msg i) (due : Kernel.Due)
    (hpending : (msg, due) ∈ (m.slot i).cell.timers)
    (hfresh : Item.timer msg due ∉ (m.slot i).mail.toList)
    (hheld : (m.deliverTo i (.timer msg due)).Within p) :
    Step p m [] (m.deliverTo i (.timer msg due))
  /-- Core `c` drains its inbox into its actors' mailboxes: each input arrives then. -/
  | drain (m : Model sys) (c : Nat) (hheld : (m.drain c).Within p) : Step p m (m.drained c) (m.drain c)
  /-- The core of `i`, with nothing left to post, steps `i` on the next item of its mailbox,
  told the moment `t`. A step that stops `i` is taken only when `Clear`. -/
  | step (m : Model sys) (i : σ.Id) (t : Moment) (j : Job sys i) (s : Slot sys i)
    (hout : m.out (p.home i) = []) (htake : (m.slot i).take = (.job j, s))
    (hstop : (j.run t).2.any Effect.isStop = true → m.Clear p i)
    (hheld : ((({ m with clock := t } : Model sys).commit p i s j t.now_ms)).Within p) :
    Step p m [.tick t, j.work.event] (({ m with clock := t } : Model sys).commit p i s j t.now_ms)
  /-- The next item is a timer no longer pending: it is dropped. -/
  | stale (m : Model sys) (i : σ.Id) (s : Slot sys i) (hout : m.out (p.home i) = [])
    (htake : (m.slot i).take = (.stale, s)) :
    Step p m [] (m.setSlot i s)
  /-- Core `c` posts the first message it has left to post, if its receiver's core has room. -/
  | push (m : Model sys) (c : Nat) (e : Envelope σ) (rest : List (Envelope σ))
    (hout : m.out c = e :: rest) (w : Bool) (box : Mailbox.Box (Post σ))
    (hpost : m.offer p (p.home e.dst) (.mail e) = (.taken w, box)) :
    Step p m [] { m with out := update m.out c rest, inbox := update m.inbox (p.home e.dst) box }
  /-- An output put out is handed over, in any order. -/
  | handOver (m : Model sys) (out : σ.Out) (h : out ∈ m.outbox) :
    Step p m [.output out] { m with outbox := m.outbox.erase out }
  /-- The process restarts: the next process's cores start afresh. -/
  | restart (m : Model sys) : Step p m [.restart] (Model.init sys)

/-- Transitions one after another, and the events they are. -/
inductive Run (p : Plan σ) : Model sys → List (Event σ) → Model sys → Prop
  | refl (m : Model sys) : Run p m [] m
  | step {m m' m'' : Model sys} {ev evs : List (Event σ)} :
    Step p m ev m' → Run p m' evs m'' → Run p m (ev ++ evs) m''

/-- **The refinement.** Every run of the cores from their start is a run of the
semantics under an environment whose links are reliable and which allows process restarts if
the run has one: the events its transitions are, in order, lead from `SysState.init` to the
state the cores stand for. -/
def Refines (p : Plan σ) (sys : System σ) (env : EnvModel σ) : Prop :=
  Reliable env → ∀ (m : Model sys) (evs : List (Event σ)),
    (.restart ∈ evs → env.mayRestart = true) → Run p (Model.init sys) evs m →
      (SysState.init sys env).run env evs = some m.abs

/-! ## The transitions a checker explores -/

/-- Which transition it was. -/
inductive Label where
  | input | forward | ring | drain | step | stale | push | handOver | restart
  deriving DecidableEq, Repr, Hashable

section Successors

namespace Model

/-- `Clear`, as the actors `ids` show it. -/
def clear (p : Plan σ) (ids : List σ.Id) (m : Model sys) (i : σ.Id) : Bool :=
  ids.all (fun j => (m.out (p.home j)).all fun e => decide (e.dst ≠ i))
    && (m.inbox (p.home i)).toList.all fun
      | .mail e => decide (e.dst ≠ i)
      | .input _ => true

theorem clear_sound {p : Plan σ} {ids : List σ.Id} (hids : ∀ j, j ∈ ids) {m : Model sys}
    {i : σ.Id} (h : m.clear p ids i = true) : m.Clear p i := by
  simp only [clear, Bool.and_eq_true, List.all_eq_true] at h
  refine ⟨fun j e he => ?_, fun e he => ?_⟩
  · simpa using h.1 j (hids j) e he
  · simpa using h.2 _ he

/-- `Within`, as the actors `ids` show it. -/
def within (p : Plan σ) (ids : List σ.Id) (m : Model sys) : Bool :=
  (ids.eraseDups.map p.home).all fun c =>
    decide (((ids.eraseDups.filter (p.home · == c)).map fun i => (m.slot i).mail.toList.length).sum
      ≤ p.held_max)

theorem within_sound {p : Plan σ} {ids : List σ.Id} (hids : ∀ j, j ∈ ids) {m : Model sys}
    (h : m.within p ids = true) : m.Within p := by
  intro c l hnd hhome
  cases l with
  | nil => exact Nat.zero_le _
  | cons i rest =>
    have hc : p.home i = c := hhome i (List.mem_cons_self ..)
    simp only [within, List.all_eq_true, List.mem_map, decide_eq_true_eq] at h
    have hsum := h c ⟨i, List.mem_eraseDups.mpr (hids i), hc⟩
    refine Nat.le_trans (sum_map_le_of_subset _ hnd fun k hk => ?_) hsum
    simp only [List.mem_filter, List.mem_eraseDups, beq_iff_eq]
    exact ⟨hids k, hhome k hk⟩

end Model

/-- The inputs of `arrivals`, each at the core it comes to, as `input` or `forward`, where the
inbox takes it. -/
def arrivals (p : Plan σ) (ids : List σ.Id) (m : Model sys) (xs : List (σ.In × Nat)) :
    List (Label × List (Event σ) × Model sys) :=
  xs.filterMap fun (x, c) =>
    if p.home (sys.accept x).1 = c then
      if (m.arrive x).within p ids then some (.input, [.input x], m.arrive x) else none
    else match m.offer p (p.home (sys.accept x).1) (.input x) with
      | (.taken _, box) => some (.forward, [], { m with inbox := update m.inbox (p.home (sys.accept x).1) box })
      | _ => none

def rings (p : Plan σ) (ids : List σ.Id) (m : Model sys) : List (Label × List (Event σ) × Model sys) :=
  ids.flatMap fun i =>
    ((m.slot i).cell.timers.filter fun (msg, due) =>
      !(m.slot i).mail.toList.contains (.timer msg due)
        && (m.deliverTo i (.timer msg due)).within p ids).map fun (msg, due) =>
        (.ring, [], m.deliverTo i (.timer msg due))

def drains (p : Plan σ) (ids : List σ.Id) (cores : List Nat) (m : Model sys) :
    List (Label × List (Event σ) × Model sys) :=
  cores.filterMap fun c =>
    if (m.inbox c).toList.isEmpty || !(m.drain c).within p ids then none
    else some (.drain, m.drained c, m.drain c)

/-- The steps of the actors `ids` told one of `times`, each where `Clear` allows it. -/
def steps (p : Plan σ) (ids : List σ.Id) (times : List Moment) (m : Model sys) :
    List (Label × List (Event σ) × Model sys) :=
  ids.flatMap fun i =>
    if !(m.out (p.home i)).isEmpty then [] else
      match (m.slot i).take with
      | (.job j, s) =>
        times.filterMap fun t =>
          if (j.run t).2.any Effect.isStop && !m.clear p ids i then none
          else if !((({ m with clock := t } : Model sys).commit p i s j t.now_ms)).within p ids then none
          else some (.step, [.tick t, j.work.event],
            (({ m with clock := t } : Model sys).commit p i s j t.now_ms))
      | (.stale, s) => [(.stale, [], m.setSlot i s)]
      | (.empty, _) => []

def pushes (p : Plan σ) (cores : List Nat) (m : Model sys) :
    List (Label × List (Event σ) × Model sys) :=
  cores.filterMap fun c =>
    match m.out c with
    | e :: rest =>
      match m.offer p (p.home e.dst) (.mail e) with
      | (.taken _, box) =>
        some (.push, [], { m with out := update m.out c rest, inbox := update m.inbox (p.home e.dst) box })
      | _ => none
    | [] => none

def handOvers (m : Model sys) : List (Label × List (Event σ) × Model sys) :=
  m.outbox.eraseDups.map fun out => (.handOver, [.output out], { m with outbox := m.outbox.erase out })

/-- The transitions from `m` with the inputs `xs`, the actors `ids`, the cores `cores` and the
moments `times`, and a restart if `restarts`. -/
def successors (p : Plan σ) (ids : List σ.Id) (cores : List Nat) (xs : List (σ.In × Nat))
    (times : List Moment) (restarts : Bool) (m : Model sys) :
    List (Label × List (Event σ) × Model sys) :=
  arrivals p ids m xs ++ rings p ids m ++ drains p ids cores m ++ steps p ids times m ++ pushes p cores m
    ++ handOvers m ++ (if restarts then [(.restart, [.restart], Model.init sys)] else [])

theorem arrivals_step {p : Plan σ} {ids : List σ.Id} (hids : ∀ j, j ∈ ids) {m m' : Model sys}
    {xs : List (σ.In × Nat)} {l : Label}
    {ev : List (Event σ)} (h : (l, ev, m') ∈ arrivals p ids m xs) : Step p m ev m' := by
  simp only [arrivals, List.mem_filterMap] at h
  obtain ⟨⟨x, c⟩, -, h⟩ := h
  split at h
  · split at h
    · rename_i hw; cases h; exact .input m x (Model.within_sound hids hw)
    · cases h
  · rename_i haway
    split at h
    · rename_i w box hpost; cases h; exact .forward m x c haway w box hpost
    · cases h

theorem rings_step {ids : List σ.Id} (hids : ∀ j, j ∈ ids) {m m' : Model sys} {l : Label}
    {ev : List (Event σ)} (p : Plan σ) (h : (l, ev, m') ∈ rings p ids m) : Step p m ev m' := by
  simp only [rings, List.mem_flatMap, List.mem_map, List.mem_filter, Bool.and_eq_true] at h
  obtain ⟨i, -, ⟨msg, due⟩, ⟨hpending, hfresh, hw⟩, h⟩ := h
  cases h
  exact .ring m i msg due hpending (by simpa using hfresh) (Model.within_sound hids hw)

theorem drains_step {ids : List σ.Id} (hids : ∀ j, j ∈ ids) {cores : List Nat} {m m' : Model sys}
    {l : Label} {ev : List (Event σ)} (p : Plan σ) (h : (l, ev, m') ∈ drains p ids cores m) :
    Step p m ev m' := by
  simp only [drains, List.mem_filterMap] at h
  obtain ⟨c, -, h⟩ := h
  split at h
  · cases h
  · rename_i hw
    cases h
    simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false] at hw
    exact .drain m c (Model.within_sound hids hw.2)

theorem steps_step {p : Plan σ} {ids : List σ.Id} (hids : ∀ j, j ∈ ids) {times : List Moment}
    {m m' : Model sys} {l : Label} {ev : List (Event σ)} (h : (l, ev, m') ∈ steps p ids times m) :
    Step p m ev m' := by
  simp only [steps, List.mem_flatMap] at h
  obtain ⟨i, -, h⟩ := h
  split at h
  · simp at h
  · rename_i hout
    have hout : m.out (p.home i) = [] := by simpa using hout
    split at h
    · rename_i j s htake
      simp only [List.mem_filterMap] at h
      obtain ⟨t, -, h⟩ := h
      split at h
      · cases h
      · rename_i hclear
        split at h
        · cases h
        · rename_i hw
          cases h
          refine .step m i t j s hout htake (fun hstop => Model.clear_sound hids ?_)
            (Model.within_sound hids (by simpa using hw))
          simpa [hstop] using hclear
    · rename_i s htake
      simp only [List.mem_singleton] at h
      cases h
      exact .stale m i s hout htake
    · simp at h

theorem pushes_step {p : Plan σ} {cores : List Nat} {m m' : Model sys} {l : Label}
    {ev : List (Event σ)} (h : (l, ev, m') ∈ pushes p cores m) : Step p m ev m' := by
  simp only [pushes, List.mem_filterMap] at h
  obtain ⟨c, -, h⟩ := h
  split at h
  · rename_i e rest hout
    split at h
    · rename_i w box hpost; cases h; exact .push m c e rest hout w box hpost
    · cases h
  · cases h

theorem handOvers_step {m m' : Model sys} {l : Label} {ev : List (Event σ)} (p : Plan σ)
    (h : (l, ev, m') ∈ handOvers m) : Step p m ev m' := by
  simp only [handOvers, List.mem_map] at h
  obtain ⟨out, hout, h⟩ := h
  cases h
  exact .handOver m out (List.mem_eraseDups.mp hout)

/-- Every transition `successors` gives is a transition of the cores, given every actor. -/
theorem successors_step {p : Plan σ} {ids : List σ.Id} (hids : ∀ j, j ∈ ids) {cores : List Nat}
    {xs : List (σ.In × Nat)} {times : List Moment} {restarts : Bool} {m m' : Model sys}
    {l : Label} {ev : List (Event σ)}
    (h : (l, ev, m') ∈ successors p ids cores xs times restarts m) : Step p m ev m' := by
  simp only [successors, List.mem_append] at h
  rcases h with (((((h | h) | h) | h) | h) | h) | h
  · exact arrivals_step hids h
  · exact rings_step hids p h
  · exact drains_step hids p h
  · exact steps_step hids h
  · exact pushes_step h
  · exact handOvers_step p h
  · split at h
    · simp only [List.mem_singleton] at h; cases h; exact .restart m
    · simp at h

end Successors

end Lanes.Cores
