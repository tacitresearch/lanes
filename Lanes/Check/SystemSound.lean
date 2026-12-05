/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Check.DstSound
public import Lanes.Check.EquivDecide
public import Lanes.Check.FingerprintSound
public import Lanes.Check.LassoSound
public import Lanes.Check.SearchSound
public import Lanes.Check.System
public import Lanes.Check.WorldEquiv

/-!
# A PASS from `Check.system` is sound

`Scenario.Reachable` says which worlds a check covers, in terms of `SysState.step` alone: the
semantics, with inputs chosen by the driver, crashes and restarts within their budgets and every
world within
the constraint. `Check.system_sound` says that a complete PASS means every `always` property
holds in all of them.

The checker merges worlds that differ only in message order no machine can see, and in the driver's
state up to `==` (`World.Equiv`), so the properties and the constraint must not see either.
`World.Equiv.eq_of_quiet` and `World.Equiv.eq_of_perm` discharge that for properties that ignore
messages in flight and pending outputs, or look at them only up to order, when `==` on the
driver's state is equality; `World.Equiv.congr` is the general form.

`Check.system_sound_of_respects` is the theorem for a driver whose `==` is only an equivalence
that the driver respects (`Driver.Respects`), such as a monitored driver.
-/

@[expose] public section

namespace Lanes

variable {σ : Signature} {sys : System σ} {D : Type}

/-- The events that involve neither the driver nor a budget. -/
def Event.isInternal : Event σ → Bool
  | .drop _ | .start _ => true
  | .input _ | .output _ | .timeout .. | .deliver _ | .duplicate _ | .crash _ | .restart
  | .tick _ => false

/--
The instance a check covers: the worlds the semantics reaches when the driver chooses the
inputs and sees the outputs, at most `maxCrashes` crashes and `maxRestarts` restarts happen,
the clock moves only forward along `moments`, and no world violates the constraint.
-/
inductive Scenario.Reachable (sys : System σ) (sc : Scenario σ D)
    (constraint : World sys D → Bool) : World sys D → Prop
  | init : constraint (World.init sys sc) = true → Reachable sys sc constraint (World.init sys sc)
  | input {w : World sys D} {x : σ.In} {d : D} {c : SysState sys} :
    Reachable sys sc constraint w → (x, d) ∈ sc.driver.inputs w.driver →
    w.state.step sc.env (.input x) = some c →
    constraint { w with state := c, driver := d } = true →
    Reachable sys sc constraint { w with state := c, driver := d }
  | output {w : World sys D} {out : σ.Out} {c : SysState sys} :
    Reachable sys sc constraint w → w.state.step sc.env (.output out) = some c →
    constraint { w with state := c, driver := sc.driver.observe w.driver out } = true →
    Reachable sys sc constraint { w with state := c, driver := sc.driver.observe w.driver out }
  | timeout {w : World sys D} {i : σ.Id} {msg : σ.Msg i} {c : SysState sys} :
    Reachable sys sc constraint w → w.state.step sc.env (.timeout i msg) = some c →
    constraint { w with state := c, driver := sc.driver.timeout w.driver i msg } = true →
    Reachable sys sc constraint { w with state := c, driver := sc.driver.timeout w.driver i msg }
  /-- A message handed to its receiver, once or a second time: the driver sees it. -/
  | deliver {w : World sys D} {e : Envelope σ} {ev : Event σ} {c : SysState sys} :
    Reachable sys sc constraint w → (ev = .deliver e ∨ ev = .duplicate e) →
    w.state.step sc.env ev = some c →
    constraint { w with state := c, driver := sc.driver.deliver w.driver e.dst e.msg } = true →
    Reachable sys sc constraint
      { w with state := c, driver := sc.driver.deliver w.driver e.dst e.msg }
  | crash {w : World sys D} {i : σ.Id} {c : SysState sys} :
    Reachable sys sc constraint w → w.crashes < sc.maxCrashes →
    w.state.step sc.env (.crash i) = some c →
    constraint { w with state := c, crashes := w.crashes + 1 } = true →
    Reachable sys sc constraint { w with state := c, crashes := w.crashes + 1 }
  | restart {w : World sys D} {c : SysState sys} :
    Reachable sys sc constraint w → w.restarts < sc.maxRestarts →
    w.state.step sc.env .restart = some c →
    constraint { w with state := c, restarts := w.restarts + 1 } = true →
    Reachable sys sc constraint { w with state := c, restarts := w.restarts + 1 }
  /-- The clock moves forward to one of the scenario's moments. -/
  | tick {w : World sys D} {m : Moment} {c : SysState sys} :
    Reachable sys sc constraint w → m ∈ sc.moments → w.state.clock.later m = true →
    w.state.step sc.env (.tick m) = some c →
    constraint { w with state := c } = true → Reachable sys sc constraint { w with state := c }
  | internal {w : World sys D} {ev : Event σ} {c : SysState sys} :
    Reachable sys sc constraint w → ev.isInternal = true → w.state.step sc.env ev = some c →
    constraint { w with state := c } = true → Reachable sys sc constraint { w with state := c }

theorem Scenario.Reachable.system {sc : Scenario σ D} {constraint : World sys D → Bool}
    {w : World sys D} (h : sc.Reachable sys constraint w) : sys.Reachable sc.env w.state := by
  induction h with
  | init => exact .init
  | input _ _ hstep _ ih | output _ hstep _ ih | timeout _ hstep _ ih | deliver _ _ hstep _ ih
  | crash _ _ hstep _ ih | restart _ _ hstep _ ih | internal _ _ hstep _ ih
  | tick _ _ _ hstep _ ih =>
    exact .step _ ih hstep

theorem World.mem_next_iff [Enum σ.Id] {sc : Scenario σ D} {w w' : World sys D} {ev : Event σ} :
    (ev, w') ∈ w.next sc ↔ ∃ c, w.state.step sc.env ev = some c ∧
      match ev with
      | .input x =>
        ∃ d, (x, d) ∈ sc.driver.inputs w.driver ∧ w' = { w with state := c, driver := d }
      | .output out => w' = { w with state := c, driver := sc.driver.observe w.driver out }
      | .timeout i msg => w' = { w with state := c, driver := sc.driver.timeout w.driver i msg }
      | .deliver e | .duplicate e =>
        w' = { w with state := c, driver := sc.driver.deliver w.driver e.dst e.msg }
      | .crash _ =>
        w.crashes < sc.maxCrashes ∧ w' = { w with state := c, crashes := w.crashes + 1 }
      | .restart =>
        w.restarts < sc.maxRestarts ∧ w' = { w with state := c, restarts := w.restarts + 1 }
      | .tick m => m ∈ sc.moments ∧ w.state.clock.later m = true ∧ w' = { w with state := c }
      | _ => w' = { w with state := c } := by
  simp only [World.next, List.mem_append, List.mem_filterMap, List.mem_map, List.mem_filter]
  constructor
  · rintro ((⟨⟨ev₀, c⟩, hsucc, hsome⟩ | ⟨⟨x, d⟩, hinput, hsome⟩) | ⟨m, ⟨hm, hlater⟩, hsome⟩)
    · obtain ⟨hstep, hnotInput, hnotTick⟩ := SysState.mem_successors_iff.mp hsucc
      cases ev₀ with
      | input x => exact absurd rfl (hnotInput x)
      | tick m => exact absurd rfl (hnotTick m)
      | crash i =>
        by_cases hbudget : w.crashes < sc.maxCrashes
        · simp only [hbudget, ite_true, Option.some.injEq, Prod.mk.injEq] at hsome
          obtain ⟨rfl, rfl⟩ := hsome
          exact ⟨c, hstep, hbudget, rfl⟩
        · simp [hbudget] at hsome
      | restart =>
        by_cases hbudget : w.restarts < sc.maxRestarts
        · simp only [hbudget, ite_true, Option.some.injEq, Prod.mk.injEq] at hsome
          obtain ⟨rfl, rfl⟩ := hsome
          exact ⟨c, hstep, hbudget, rfl⟩
        · simp [hbudget] at hsome
      | output out | deliver e | duplicate e | drop e | timeout i msg | start i =>
        simp only [Option.some.injEq, Prod.mk.injEq] at hsome
        obtain ⟨rfl, rfl⟩ := hsome
        exact ⟨c, hstep, rfl⟩
    · simp only [Option.map_eq_some_iff, Prod.mk.injEq] at hsome
      obtain ⟨c, hstep, rfl, rfl⟩ := hsome
      exact ⟨c, hstep, d, hinput, rfl⟩
    · simp only [Prod.mk.injEq] at hsome
      obtain ⟨rfl, rfl⟩ := hsome
      exact ⟨_, SysState.step_tick.mpr rfl, hm, hlater, rfl⟩
  · rintro ⟨c, hstep, hw'⟩
    cases ev with
    | input x =>
      obtain ⟨d, hinput, rfl⟩ := hw'
      exact .inl (.inr ⟨(x, d), hinput, by simp [hstep]⟩)
    | crash i =>
      obtain ⟨hbudget, rfl⟩ := hw'
      exact .inl (.inl ⟨(_, c), SysState.mem_successors_iff.mpr ⟨hstep, by simp, by simp⟩,
        by simp [hbudget]⟩)
    | restart =>
      obtain ⟨hbudget, rfl⟩ := hw'
      exact .inl (.inl ⟨(_, c), SysState.mem_successors_iff.mpr ⟨hstep, by simp, by simp⟩,
        by simp [hbudget]⟩)
    | tick m =>
      obtain ⟨hm, hlater, rfl⟩ := hw'
      obtain rfl := SysState.step_tick.mp hstep
      exact .inr ⟨m, ⟨hm, hlater⟩, rfl⟩
    | output out | deliver e | duplicate e | drop e | timeout i msg | start i =>
      subst hw'
      exact .inl (.inl ⟨(_, c), SysState.mem_successors_iff.mpr ⟨hstep, by simp, by simp⟩, rfl⟩)

namespace Check

@[simp] theorem Node.of_world [Enum σ.Id] {env : EnvModel σ} (w : World sys D) :
    (Node.of w : Node sys env D).world = w := by
  simp [Node.of]

/-- A node is its world: the slots are computed from it. -/
theorem Node.eq_of_world [Enum σ.Id] {env : EnvModel σ} {a b : Node sys env D}
    (h : a.world = b.world) : a = b := by
  obtain ⟨_, _, ha⟩ := a
  obtain ⟨_, _, hb⟩ := b
  subst h ha hb
  rfl

theorem mem_model_init [Enum σ.Id] {sc : Scenario σ D} {n : Node sys sc.env D} :
    n ∈ (model sys sc).init ↔ n.world = World.init sys sc := by
  simp only [model, List.mem_singleton]
  exact ⟨fun h => h ▸ Node.of_world _, fun h => Node.eq_of_world (h.trans (Node.of_world _).symm)⟩

/-- The model's steps are the world's. -/
theorem mem_model_next [Enum σ.Id] {sc : Scenario σ D} {n n' : Node sys sc.env D}
    {ev : Event σ} : (ev, n') ∈ (model sys sc).next n ↔ (ev, n'.world) ∈ n.world.next sc := by
  simp only [model, List.mem_map]
  constructor
  · rintro ⟨⟨ev', w'⟩, hmem, heq⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    simpa using hmem
  · exact fun h => ⟨_, h, Prod.ext rfl (Node.eq_of_world (Node.of_world _))⟩

end Check

theorem Scenario.Reachable.model_step [Enum σ.Id] {sc : Scenario σ D}
    {constraint : World sys D → Bool} {w w' : World sys D} {ev : Event σ}
    (h : (Check.model sys sc).Reachable (fun n => constraint n.world) (.of w))
    (hnext : (ev, w') ∈ w.next sc) (hc : constraint w' = true) :
    (Check.model sys sc).Reachable (fun n => constraint n.world) (.of w') :=
  .step h (Check.mem_model_next.mpr (by simpa using hnext)) (by simpa using hc)

theorem Scenario.Reachable.model [Enum σ.Id] {sc : Scenario σ D}
    {constraint : World sys D → Bool} {w : World sys D} (h : sc.Reachable sys constraint w) :
    (Check.model sys sc).Reachable (fun n => constraint n.world) (.of w) := by
  induction h with
  | init hc => exact .init (Check.mem_model_init.mpr (Check.Node.of_world _)) (by simpa using hc)
  | @input _ x d _ _ hinput hstep hc ih =>
    exact model_step ih ((World.mem_next_iff (ev := .input x)).mpr ⟨_, hstep, d, hinput, rfl⟩) hc
  | @output _ out _ _ hstep hc ih =>
    exact model_step ih ((World.mem_next_iff (ev := .output out)).mpr ⟨_, hstep, rfl⟩) hc
  | @timeout _ i msg _ _ hstep hc ih =>
    exact model_step ih ((World.mem_next_iff (ev := .timeout i msg)).mpr ⟨_, hstep, rfl⟩) hc
  | @deliver _ e ev _ _ hev hstep hc ih =>
    rcases hev with rfl | rfl
    · exact model_step ih ((World.mem_next_iff (ev := .deliver e)).mpr ⟨_, hstep, rfl⟩) hc
    · exact model_step ih ((World.mem_next_iff (ev := .duplicate e)).mpr ⟨_, hstep, rfl⟩) hc
  | @crash _ i _ _ hbudget hstep hc ih =>
    exact model_step ih ((World.mem_next_iff (ev := .crash i)).mpr ⟨_, hstep, hbudget, rfl⟩) hc
  | @restart _ _ _ hbudget hstep hc ih =>
    exact model_step ih ((World.mem_next_iff (ev := .restart)).mpr ⟨_, hstep, hbudget, rfl⟩) hc
  | @tick _ m _ _ hm hlater hstep hc ih =>
    exact model_step ih ((World.mem_next_iff (ev := .tick m)).mpr ⟨_, hstep, hm, hlater, rfl⟩) hc
  | @internal _ ev _ _ hev hstep hc ih =>
    exact model_step ih ((World.mem_next_iff (ev := ev)).mpr ⟨_, hstep, by
      cases ev <;> first | rfl | exact absurd hev (by simp [Event.isInternal])⟩) hc

theorem Scenario.Reachable.of_model [Enum σ.Id] {sc : Scenario σ D}
    {constraint : World sys D → Bool} {n : Check.Node sys sc.env D}
    (h : (Check.model sys sc).Reachable (fun n => constraint n.world) n) :
    sc.Reachable sys constraint n.world := by
  induction h with
  | init hinit hc =>
    rw [Check.mem_model_init.mp hinit] at hc ⊢
    exact .init hc
  | @step n n' ev _ hnext hc ih =>
    obtain ⟨c, hstep, hw'⟩ := World.mem_next_iff.mp (Check.mem_model_next.mp hnext)
    cases ev with
    | input x =>
      obtain ⟨d, hinput, hw'⟩ := hw'
      simp only [hw'] at hc ⊢
      exact .input ih hinput hstep hc
    | output out =>
      simp only [hw'] at hc ⊢
      exact .output ih hstep hc
    | timeout i msg =>
      simp only [hw'] at hc ⊢
      exact .timeout ih hstep hc
    | crash i =>
      obtain ⟨hbudget, hw'⟩ := hw'
      simp only [hw'] at hc ⊢
      exact .crash ih hbudget hstep hc
    | restart =>
      obtain ⟨hbudget, hw'⟩ := hw'
      simp only [hw'] at hc ⊢
      exact .restart ih hbudget hstep hc
    | deliver e =>
      simp only [hw'] at hc ⊢
      exact .deliver ih (.inl rfl) hstep hc
    | duplicate e =>
      simp only [hw'] at hc ⊢
      exact .deliver ih (.inr rfl) hstep hc
    | tick m =>
      obtain ⟨hm, hlater, hw'⟩ := hw'
      simp only [hw'] at hc ⊢
      exact .tick ih hm hlater hstep hc
    | drop e | start i =>
      simp only [hw'] at hc ⊢
      exact .internal ih rfl hstep hc

/-- `Scenario.Reachable` is exactly what the checker's model reaches. -/
theorem Scenario.reachable_iff [Enum σ.Id] {sc : Scenario σ D} {constraint : World sys D → Bool}
    {w : World sys D} : sc.Reachable sys constraint w ↔
      (Check.model sys sc).Reachable (fun n => constraint n.world) (.of w) :=
  ⟨Reachable.model, fun h => by simpa using Reachable.of_model h⟩

theorem SysState.Equiv.trafficHash_eq [σ.Inspect] {env : EnvModel σ} {a b : SysState sys}
    (h : SysState.Equiv env a b) : a.trafficHash = b.trafficHash := by
  have hnet := h.net.toPerm.foldl_eq'
    (f := fun (h : UInt64) e => h + mixHash 11 (Hashable.hash e))
    (fun _ _ _ _ z => by rw [UInt64.add_assoc, UInt64.add_comm (mixHash _ _), UInt64.add_assoc]) 0
  have hout := h.outbox.foldl_eq'
    (f := fun (h : UInt64) o => h + mixHash 13 (Hashable.hash o))
    (fun _ _ _ _ z => by rw [UInt64.add_assoc, UInt64.add_comm (mixHash _ _), UInt64.add_assoc]) 0
  simp only [SysState.trafficHash, hnet, hout]

namespace Check

theorem Node.tagged_filter (env : EnvModel σ) (s : Option σ.Id) (d : σ.Id) :
    ∀ (before a : List (Envelope σ)),
      Node.tagged env (before.filter (onLink s d)) (a.filter (onLink s d)) =
        (Node.tagged env before a).filter (fun p => onLink s d p.1)
  | _, [] => by simp [Node.tagged]
  | before, e :: rest => by
    by_cases he : onLink s d e = true
    · have hcount : (before.filter (onLink s d)).countP e.sameLink = before.countP e.sameLink := by
        rw [List.countP_filter]
        congr 1
        funext x
        simp only [onLink, Bool.and_eq_true, decide_eq_true_eq] at he
        cases hx : e.sameLink x
        · rfl
        · simp only [Envelope.sameLink, Bool.and_eq_true, decide_eq_true_eq] at hx
          simp [onLink, ← hx.1, ← hx.2, he.1, he.2]
      rw [List.filter_cons_of_pos he, Node.tagged, Node.tagged,
        List.filter_cons_of_pos (by simpa using he), hcount, ← List.filter_cons_of_pos he,
        tagged_filter env s d (e :: before) rest]
    · have he' : onLink s d e = false := by simpa using he
      rw [List.filter_cons_of_neg (by simpa using he), Node.tagged,
        List.filter_cons_of_neg (by simpa using he), ← tagged_filter env s d (e :: before) rest,
        List.filter_cons_of_neg (by simpa using he)]

theorem Node.tagged_unordered (env : EnvModel σ) :
    ∀ (before l : List (Envelope σ)), (∀ x ∈ l, (env.link x.src x.dst).ordered = false) →
      Node.tagged env before l = l.map (·, 0)
  | _, [], _ => rfl
  | before, e :: rest, h => by
    simp only [Node.tagged, h e (.head _), Bool.false_eq_true, ↓reduceIte, List.map_cons,
      tagged_unordered env _ rest fun x hx => h x (.tail _ hx)]

theorem Node.tagged_perm {env : EnvModel σ} {a b : List (Envelope σ)} (h : NetEquiv env a b) :
    (Node.tagged env [] a).Perm (Node.tagged env [] b) := by
  rw [List.perm_iff_count]
  rintro ⟨e, k⟩
  have hself : onLink e.src e.dst (e, k).1 = true := by simp [onLink]
  rw [← List.count_filter (p := fun p : Envelope σ × Nat => onLink e.src e.dst p.1)
      (l := Node.tagged env [] a) hself,
    ← List.count_filter (p := fun p : Envelope σ × Nat => onLink e.src e.dst p.1)
      (l := Node.tagged env [] b) hself,
    ← Node.tagged_filter env e.src e.dst [] a, ← Node.tagged_filter env e.src e.dst [] b]
  cases hord : (env.link e.src e.dst).ordered
  · have hon : ∀ (l : List (Envelope σ)), ∀ x ∈ l.filter (onLink e.src e.dst),
        (env.link x.src x.dst).ordered = false := by
      intro l x hx
      have := (List.mem_filter.mp hx).2
      simp only [onLink, Bool.and_eq_true, decide_eq_true_eq] at this
      rw [this.1, this.2, hord]
    rw [List.filter_nil, Node.tagged_unordered env [] _ (hon a),
      Node.tagged_unordered env [] _ (hon b)]
    exact ((h.perm e.src e.dst).map _).count_eq _
  · rw [h.ordered e.src e.dst hord]

/-- Equivalent states have the same traffic hash, so `Node`'s hash agrees with its equality. -/
theorem Node.trafficHash_eq [σ.Inspect] {env : EnvModel σ} {a b : SysState sys}
    (h : SysState.Equiv env a b) : Node.trafficHash env a = Node.trafficHash env b := by
  have hnet := (Node.tagged_perm h.net).foldl_eq'
    (f := fun (h : UInt64) (p : Envelope σ × Nat) =>
      h + mixHash 11 (mixHash (Hashable.hash p.1) (Hashable.hash p.2)))
    (fun _ _ _ _ z => by rw [UInt64.add_assoc, UInt64.add_comm (mixHash _ _), UInt64.add_assoc]) 0
  have hout := h.outbox.foldl_eq'
    (f := fun (h : UInt64) o => h + mixHash 13 (Hashable.hash o))
    (fun _ _ _ _ z => by rw [UInt64.add_assoc, UInt64.add_comm (mixHash _ _), UInt64.add_assoc]) 0
  simp only [Node.trafficHash, hnet, hout]

end Check

theorem SysState.Equiv.hash_eq [σ.Inspect] [sys.Inspect] {env : EnvModel σ} {a b : SysState sys}
    (h : SysState.Equiv env a b) : a.hash = b.hash := by
  simp only [SysState.hash, h.state, h.up, h.timers, h.clock, h.trafficHash_eq]

namespace World.Equiv

variable [BEq D] {env : EnvModel σ} {a b : World sys D} {α : Type}

theorem net_perm (h : World.Equiv env a b) : a.state.net.Perm b.state.net :=
  h.state.net.toPerm

/-- Merged worlds differ only in the order of messages in flight and of pending outputs, and in
the driver's state up to `==`. -/
theorem congr {p : World sys D → α}
    (hp : ∀ (w : World sys D) (net : List (Envelope σ)) (outbox : List σ.Out) (driver : D),
      w.state.net.Perm net → w.state.outbox.Perm outbox → (w.driver == driver) = true →
      p w = p { w with state := { w.state with net, outbox }, driver })
    (h : World.Equiv env a b) : p a = p b := by
  have hb : b = { a with state := { a.state with net := b.state.net, outbox := b.state.outbox },
                         driver := b.driver } := by
    obtain ⟨⟨hstate, hup, htimers, _, _, hclock⟩, _, hcrashes, hrestarts⟩ := h
    obtain ⟨⟨_, _, _, _, _, _⟩, _, _, _⟩ := a
    obtain ⟨⟨_, _, _, _, _, _⟩, _, _, _⟩ := b
    simp only at hstate hup htimers hclock hcrashes hrestarts
    simp [hstate, hup, htimers, hclock, hcrashes, hrestarts]
  rw [hb]
  exact hp a _ _ _ h.net_perm h.state.outbox h.driver

/-- A property that looks at messages in flight and pending outputs only up to their order
cannot tell merged worlds apart. -/
theorem eq_of_perm [LawfulBEq D] {p : World sys D → α}
    (hp : ∀ (w : World sys D) (net : List (Envelope σ)) (outbox : List σ.Out),
      w.state.net.Perm net → w.state.outbox.Perm outbox →
      p w = p { w with state := { w.state with net, outbox } })
    (h : World.Equiv env a b) : p a = p b :=
  h.congr fun w net outbox _ hnet houtbox hdriver =>
    eq_of_beq hdriver ▸ hp w net outbox hnet houtbox

/-- A property that ignores messages in flight and pending outputs cannot tell merged worlds
apart. For a property of machine states, timers, the driver and the counts of crashes and
restarts, `hp` is
`fun _ => rfl`. -/
theorem eq_of_quiet [LawfulBEq D] {p : World sys D → α} (hp : ∀ w, p w = p w.quiet)
    (h : World.Equiv env a b) : p a = p b := by
  have hquiet : a.quiet = b.quiet := by
    simp only [World.quiet, h.state.state, h.state.up, h.state.timers, h.state.clock,
      eq_of_beq h.driver, h.crashes, h.restarts]
  rw [hp a, hp b, hquiet]

end World.Equiv

private theorem perm_filter_partition {α : Type} (p : α → Bool) (xs : List α) :
    xs.Perm (xs.filter p ++ xs.filter (!p ·)) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    cases hp : p x with
    | true => simpa [hp] using ih.cons x
    | false =>
      simp only [List.filter_cons, hp, Bool.false_eq_true, ↓reduceIte, Bool.not_false]
      exact (ih.cons x).trans List.perm_middle.symm

/-- Reversing unordered-link messages and pending outputs always yields a `World.Equiv` world. -/
theorem World.equiv_flipUnordered [BEq D] [ReflBEq D] (env : EnvModel σ) (w : World sys D) :
    World.Equiv env w (w.flipUnordered env) := by
  refine ⟨⟨rfl, rfl, rfl, ?_, (List.reverse_perm _).symm, rfl⟩, BEq.rfl, rfl, rfl⟩
  let ord := fun e : Envelope σ => (env.link e.src e.dst).ordered
  have hperm : w.state.net.Perm
      (w.state.net.filter ord ++ (w.state.net.filter (!ord ·)).reverse) :=
    (perm_filter_partition ord w.state.net).trans
      (List.Perm.append_left _ (List.reverse_perm _).symm)
  refine ⟨fun src dst => hperm.filter (onLink src dst), fun src dst ho => ?_⟩
  simp only [World.flipUnordered, List.filter_append]
  have h1 : (w.state.net.filter ord).filter (onLink src dst) =
      w.state.net.filter (onLink src dst) := by
    rw [List.filter_filter]
    congr 1; funext e
    cases hon : onLink src dst e with
    | false => simp
    | true =>
      simp only [onLink, Bool.and_eq_true, decide_eq_true_eq] at hon
      simp [ord, hon.1, hon.2, ho]
  have h2 : ((w.state.net.filter (!ord ·)).reverse).filter (onLink src dst) = [] := by
    rw [List.filter_eq_nil_iff]
    intro e he
    have hmem := List.mem_reverse.mp he
    have hnot : (env.link e.src e.dst).ordered = false := by
      simpa [ord] using (List.mem_filter.mp hmem).2
    cases hon : onLink src dst e with
    | false => simp
    | true =>
      simp only [onLink, Bool.and_eq_true, decide_eq_true_eq] at hon
      rw [hon.1, hon.2, ho] at hnot
      cases hnot
  rw [h1, h2, List.append_nil]

namespace Check

variable [σ.Inspect] [sys.Inspect] {env : EnvModel σ}

omit [σ.Inspect] [sys.Inspect] in
theorem Slot.same_of [∀ i, BEq (sys.State i)] (a b : SysState sys) (i : σ.Id) :
    (Slot.of a i).same (Slot.of b i) =
      (a.state i == b.state i && a.up i == b.up i && a.timers i == b.timers i) := by
  unfold Slot.same
  split
  · rfl
  · next h => exact absurd rfl h

omit [σ.Inspect] in
theorem Slot.allSame_iff [∀ i, LawfulBEq (sys.State i)] (a b : SysState sys) (l : List σ.Id) :
    Slot.allSame (l.map (Slot.of a)) (l.map (Slot.of b)) = true ↔
      ∀ i ∈ l, a.state i = b.state i ∧ a.up i = b.up i ∧ a.timers i = b.timers i := by
  induction l with
  | nil => simp [Slot.allSame]
  | cons i l ih => simp [Slot.allSame, Slot.same_of, ih, and_assoc]

theorem Node.beq_iff [BEq D] [∀ i, LawfulBEq (sys.State i)] {a b : Node sys env D} :
    (a == b) = true ↔ a.world.crashes = b.world.crashes ∧ a.world.restarts = b.world.restarts
      ∧ (a.world.driver == b.world.driver) = true
      ∧ SysState.Equiv env a.world.state b.world.state := by
  change (a.world.crashes == b.world.crashes && a.world.restarts == b.world.restarts
    && a.world.state.clock == b.world.state.clock && Slot.allSame a.slots b.slots
    && SysState.netEquiv env a.world.state.net b.world.state.net
    && a.world.state.outbox.isPerm b.world.state.outbox
    && a.world.driver == b.world.driver) = true ↔ _
  rw [a.slots_eq, b.slots_eq]
  simp only [Bool.and_eq_true, beq_iff_eq, Slot.allSame_iff, netEquiv_iff, List.isPerm_iff,
    and_assoc]
  constructor
  · rintro ⟨hc, hr, hclock, hall, hnet, hout, hd⟩
    exact ⟨hc, hr, hd, funext fun i => (hall i (Enum.complete i)).1,
      funext fun i => (hall i (Enum.complete i)).2.1,
      funext fun i => (hall i (Enum.complete i)).2.2, hnet, hout, hclock⟩
  · rintro ⟨hc, hr, hd, h⟩
    exact ⟨hc, hr, h.clock, fun i _ => ⟨congrFun h.state i, congrFun h.up i, congrFun h.timers i⟩,
      h.net, h.outbox, hd⟩

theorem Node.beq_iff_equiv [BEq D] [∀ i, LawfulBEq (sys.State i)] {a b : Node sys env D} :
    (a == b) = true ↔ World.Equiv env a.world b.world := by
  rw [Node.beq_iff]
  exact ⟨fun ⟨hc, hr, hd, hs⟩ => ⟨hs, hd, hc, hr⟩, fun ⟨hs, hd, hc, hr⟩ => ⟨hc, hr, hd, hs⟩⟩

instance [BEq D] [EquivBEq D] [∀ i, LawfulBEq (sys.State i)] : EquivBEq (Node sys env D) where
  rfl := Node.beq_iff.mpr ⟨rfl, rfl, BEq.rfl, .refl env _⟩
  symm h :=
    have ⟨hc, hr, hd, hs⟩ := Node.beq_iff.mp h
    Node.beq_iff.mpr ⟨hc.symm, hr.symm, BEq.symm hd, hs.symm⟩
  trans h₁ h₂ :=
    have ⟨hc₁, hr₁, hd₁, hs₁⟩ := Node.beq_iff.mp h₁
    have ⟨hc₂, hr₂, hd₂, hs₂⟩ := Node.beq_iff.mp h₂
    Node.beq_iff.mpr ⟨hc₁.trans hc₂, hr₁.trans hr₂, BEq.trans hd₁ hd₂, hs₁.trans hs₂⟩

/-- Nodes the checker merges have the same hash, so each is stored once and the count of
states is the count of worlds up to `World.Equiv`. Soundness does not need this. -/
instance [BEq D] [Hashable D] [LawfulHashable D] [∀ i, LawfulBEq (sys.State i)] :
    LawfulHashable (Node sys env D) where
  hash_eq a b h := by
    obtain ⟨hc, hr, hd, hs⟩ := Node.beq_iff.mp h
    have hslots : a.slots = b.slots := by
      rw [a.slots_eq, b.slots_eq]
      congr 1
      funext i
      simp only [Slot.of, hs.state, hs.up, hs.timers]
    simp only [hash, hslots, Node.trafficHash_eq hs, hs.clock, hc, hr, LawfulHashable.hash_eq _ _ hd]

variable [BEq D] [Hashable D] [∀ i, LawfulBEq (sys.State i)]

omit [Hashable D] in
/-- The checker's model respects the nodes' equality when the driver, the properties and the
constraint do. -/
theorem model_respects [EquivBEq D] (sc : Scenario σ D) (hdriver : sc.driver.Respects)
    (props : List (Property (World sys D))) (opts : Options (World sys D))
    (hprops : ∀ p ∈ props, ∀ a b, World.Equiv sc.env a b → p.holds a = p.holds b)
    (hconstraint : ∀ a b, World.Equiv sc.env a b → opts.constraint a = opts.constraint b) :
    (model sys sc).Respects (fun n => opts.constraint n.world) (Node.props props) := by
  refine ⟨fun a b hab l a' ha' => ?_, fun a b hab => hconstraint _ _ (Node.beq_iff_equiv.mp hab),
    fun q hq a b hab => ?_⟩
  · obtain ⟨b', hb', hequiv⟩ := (Node.beq_iff_equiv.mp hab).next hdriver (mem_model_next.mp ha')
    exact ⟨l, .of b', mem_model_next.mpr (by simpa using hb'),
      Node.beq_iff_equiv.mpr (by simpa using hequiv)⟩
  · obtain ⟨q', hq', rfl⟩ := List.mem_map.mp hq
    cases q' <;> exact hprops _ hq' _ _ (Node.beq_iff_equiv.mp hab)

/--
A complete PASS from `Check.system` is sound: every `always` property holds in every world of
the checked instance.

Machine states must compare with `==` exactly when they are equal. On the driver's state `==` need
only be an equivalence that the driver respects. The properties and the constraint must not tell
merged worlds apart.
-/
theorem system_sound_of_respects [EquivBEq D] (sc : Scenario σ D)
    (hdriver : sc.driver.Respects) (props : List (Property (World sys D)))
    (opts : Options (World sys D))
    (hprops : ∀ p ∈ props, ∀ a b, World.Equiv sc.env a b → p.holds a = p.holds b)
    (hconstraint : ∀ a b, World.Equiv sc.env a b → opts.constraint a = opts.constraint b)
    (hfailure : (system sys sc props opts).failure = none)
    (hcomplete : (system sys sc props opts).complete = true)
    {name : String} {p : World sys D → Bool} (hp : .always name p ∈ props)
    {w : World sys D} (hw : sc.Reachable sys opts.constraint w) : p w = true := by
  simp only [system, Report.map, Option.map_eq_none_iff] at hfailure hcomplete
  have hsound := search_sound (s := (.of w : Node sys sc.env D)) (p := fun n => p n.world)
    (model_respects sc hdriver props opts hprops hconstraint) hfailure hcomplete
    (List.mem_map.mpr ⟨_, hp, rfl⟩) hw.model
  simpa using hsound

/-- `system_sound_of_respects` for a driver whose state compares with `==` exactly when it is
equal, which every driver respects. -/
theorem system_sound [LawfulBEq D] (sc : Scenario σ D) (props : List (Property (World sys D)))
    (opts : Options (World sys D))
    (hprops : ∀ p ∈ props, ∀ a b, World.Equiv sc.env a b → p.holds a = p.holds b)
    (hconstraint : ∀ a b, World.Equiv sc.env a b → opts.constraint a = opts.constraint b)
    (hfailure : (system sys sc props opts).failure = none)
    (hcomplete : (system sys sc props opts).complete = true)
    {name : String} {p : World sys D → Bool} (hp : .always name p ∈ props)
    {w : World sys D} (hw : sc.Reachable sys opts.constraint w) : p w = true :=
  system_sound_of_respects sc (.of_lawful _) props opts hprops hconstraint hfailure hcomplete hp hw

end Check

/-! Reported traces are runs of the semantics. -/

theorem World.step_of_mem_next [Enum σ.Id] {sc : Scenario σ D} {w w' : World sys D}
    {ev : Event σ} (h : (ev, w') ∈ w.next sc) : w.state.step sc.env ev = some w'.state := by
  obtain ⟨c, hstep, hw⟩ := World.mem_next_iff.mp h
  rw [hstep]
  cases ev with
  | input x => obtain ⟨d, _, rfl⟩ := hw; rfl
  | crash i => obtain ⟨_, rfl⟩ := hw; rfl
  | restart => obtain ⟨_, rfl⟩ := hw; rfl
  | tick m => obtain ⟨_, _, rfl⟩ := hw; rfl
  | output out | deliver e | duplicate e | drop e | timeout i msg | start i => subst hw; rfl

namespace Check

theorem run_of_steps [Enum σ.Id] {sc : Scenario σ D} (n : Node sys sc.env D)
    (steps : List (Event σ × Node sys sc.env D)) (h : (model sys sc).Steps n steps) :
    n.world.state.run sc.env (steps.map (·.1)) = some (Trace.mk n steps).last.world.state := by
  induction steps generalizing n with
  | nil => rfl
  | cons step rest ih =>
    obtain ⟨hmem, hrest⟩ := h
    rw [Trace.last_cons, List.map_cons, SysState.run,
      World.step_of_mem_next (mem_model_next.mp hmem)]
    exact ih _ hrest

/--
A violation `Check.system` reports is real: the events of its trace are a run of the semantics
from the initial state, and the named property is false in the state they reach. Nothing is
assumed about the equality or the hashes used to merge states.
-/
theorem system_violated [σ.Inspect] [sys.Inspect] [BEq D] [Hashable D] (sc : Scenario σ D)
    (props : List (Property (World sys D))) (opts : Options (World sys D)) {name : String}
    {t : Trace (World sys D) (Event σ)}
    (h : (system sys sc props opts).failure = some (.violated name t)) :
    (SysState.init sys sc.env).run sc.env t.labels = some t.last.state ∧
      ∃ p, .always name p ∈ props ∧ p t.last = false := by
  simp only [system, Report.map, Option.map_eq_some_iff] at h
  obtain ⟨failure, hsearch, hmap⟩ := h
  cases failure with
  | deadlock t₀ => simp at hmap
  | unreached names => simp at hmap
  | violated name₀ t₀ =>
    simp only [Failure.violated.injEq] at hmap
    obtain ⟨rfl, rfl⟩ := hmap
    obtain ⟨⟨hinit, hsteps⟩, _, p', hp', hfalse⟩ := search_violated hsearch
    obtain ⟨prop, hprop, hprop'⟩ := List.mem_map.mp hp'
    rw [Trace.last_map, Trace.labels_map]
    have hstart : t₀.init.world.state = SysState.init sys sc.env := by
      rw [mem_model_init.mp hinit]
      rfl
    refine ⟨?_, ?_⟩
    · rw [← hstart]
      exact run_of_steps t₀.init t₀.steps hsteps
    · cases prop with
      | sometimes n q => simp at hprop'
      | always n q =>
        simp only [Property.always.injEq] at hprop'
        obtain ⟨rfl, rfl⟩ := hprop'
        exact ⟨q, hprop, hfalse⟩

end Check

/-! The runs of an instance, with their events: what a refinement check is about. -/

/-- `Scenario.Reachable` with the events kept: the runs a check covers, each with the world it
ends in. -/
inductive Scenario.Run [Enum σ.Id] (sys : System σ) (sc : Scenario σ D)
    (constraint : World sys D → Bool) : List (Event σ) → World sys D → Prop
  | init : constraint (World.init sys sc) = true → Run sys sc constraint [] (World.init sys sc)
  | step {events : List (Event σ)} {w w' : World sys D} {ev : Event σ} :
    Run sys sc constraint events w → (ev, w') ∈ w.next sc → constraint w' = true →
    Run sys sc constraint (events ++ [ev]) w'

namespace Scenario

variable [Enum σ.Id] {sc : Scenario σ D} {constraint : World sys D → Bool} {w : World sys D}
  {events : List (Event σ)}

theorem Run.reachable (h : sc.Run sys constraint events w) : sc.Reachable sys constraint w := by
  induction h with
  | init hc => exact .init hc
  | step _ hnext hc ih =>
    simpa using Reachable.of_model (Reachable.model_step ih.model hnext hc)

/-- The events of a run are a run of the semantics from the initial state. -/
theorem Run.run (h : sc.Run sys constraint events w) :
    (SysState.init sys sc.env).run sc.env events = some w.state := by
  induction h with
  | init => rfl
  | step _ hnext _ ih =>
    rw [SysState.run_append, ih]
    simp [SysState.run, World.step_of_mem_next hnext]

theorem reachable_iff_exists_run :
    sc.Reachable sys constraint w ↔ ∃ events, sc.Run sys constraint events w := by
  refine ⟨fun h => ?_, fun ⟨_, h⟩ => h.reachable⟩
  suffices hmodel : ∀ n, (Check.model sys sc).Reachable (fun n => constraint n.world) n →
      ∃ events, sc.Run sys constraint events n.world from by simpa using hmodel (.of w) h.model
  intro n hn
  induction hn with
  | init hinit hc =>
    rw [Check.mem_model_init.mp hinit] at hc ⊢
    exact ⟨[], .init hc⟩
  | step _ hnext hc ih =>
    obtain ⟨events, hrun⟩ := ih
    exact ⟨_, .step hrun (Check.mem_model_next.mp hnext) hc⟩

end Scenario

namespace Check

theorem Property.alwaysQuiet_equiv [BEq D] [LawfulBEq D] {env : EnvModel σ} (name : String)
    (p : World sys D → Bool) {a b : World sys D} (h : World.Equiv env a b) :
    (Property.alwaysQuiet name p).holds a = (Property.alwaysQuiet name p).holds b :=
  h.eq_of_quiet fun _ => rfl

theorem Property.sometimesQuiet_equiv [BEq D] [LawfulBEq D] {env : EnvModel σ} (name : String)
    (p : World sys D → Bool) {a b : World sys D} (h : World.Equiv env a b) :
    (Property.sometimesQuiet name p).holds a = (Property.sometimesQuiet name p).holds b :=
  h.eq_of_quiet fun _ => rfl

theorem LeadsTo.quiet_equiv [BEq D] [LawfulBEq D] {env : EnvModel σ} (name : String)
    (p q : World sys D → Bool) {a b : World sys D} (h : World.Equiv env a b) :
    (LeadsTo.quiet name p q).p a = (LeadsTo.quiet name p q).p b ∧
      (LeadsTo.quiet name p q).q a = (LeadsTo.quiet name p q).q b :=
  ⟨h.eq_of_quiet fun _ => rfl, h.eq_of_quiet fun _ => rfl⟩

private theorem equiv_deliverable {env : EnvModel σ} {a b : SysState sys}
    (h : SysState.Equiv env a b) (e : Envelope σ) :
    a.deliverable env e = b.deliverable env e := by
  unfold SysState.deliverable
  split
  · next ho =>
    have hlink : e.sameLink = onLink e.src e.dst := by
      funext x; simp [Envelope.sameLink, onLink, eq_comm]
    have hf := h.net.ordered e.src e.dst ho
    rw [hlink, ← List.head?_filter, ← List.head?_filter, hf]
  · simp [h.net.mem_iff]

private theorem equiv_hasMail {env : EnvModel σ} {a b : SysState sys}
    (h : SysState.Equiv env a b) (i : σ.Id) : a.hasMail i = b.hasMail i := by
  apply Bool.eq_iff_iff.mpr
  simp only [SysState.hasMail, List.any_eq_true, decide_eq_true_eq]
  exact ⟨fun ⟨e, he, hd⟩ => ⟨e, (h.net.mem_iff e).mp he, hd⟩,
    fun ⟨e, he, hd⟩ => ⟨e, (h.net.mem_iff e).mpr he, hd⟩⟩

private theorem equiv_owed {env : EnvModel σ} {a b : SysState sys}
    (h : SysState.Equiv env a b) (ev : Event σ) : a.owed env ev = b.owed env ev := by
  cases ev with
  | deliver e => simp [SysState.owed, h.up, equiv_deliverable h e]
  | timeout i msg => simp [SysState.owed, h.up, h.timers]
  | start i => simp [SysState.owed, h.up, equiv_hasMail h i]
  | output out =>
    apply Bool.eq_iff_iff.mpr
    simp only [SysState.owed, List.contains_iff_mem]
    exact h.outbox.mem_iff
  | input _ | duplicate _ | drop _ | crash _ | restart | tick _ => rfl

private theorem equiv_arms {env : EnvModel σ} {a b : SysState sys}
    (h : SysState.Equiv env a b) (ev : Event σ) : a.arms ev = b.arms ev := by
  cases ev <;> simp [SysState.arms, h.state, h.clock]

private theorem mem_due_systemFairness [Enum σ.Id] {env : EnvModel σ} {n : Node sys env D}
    {o : Event σ} : o ∈ (systemFairness env).due n ↔ n.world.state.owed env o = true := by
  simp only [systemFairness, List.mem_eraseDups, List.mem_filter]
  refine ⟨fun h => h.2, fun ho => ⟨?_, ho⟩⟩
  cases o with
  | deliver e =>
    simp only [SysState.owed, Bool.and_eq_true] at ho
    simp only [SysState.maybeOwed, List.mem_append, List.mem_map]
    exact .inl (.inl (.inl ⟨e, SysState.mem_of_deliverable ho.2, rfl⟩))
  | timeout i msg =>
    simp only [SysState.owed, Bool.and_eq_true, List.contains_iff_mem] at ho
    simp only [SysState.maybeOwed, List.mem_append, List.mem_flatMap, List.mem_map]
    exact .inr ⟨i, Enum.complete i, msg, ho.2, rfl⟩
  | start i =>
    simp only [SysState.owed, SysState.hasMail, Bool.and_eq_true, List.any_eq_true,
      decide_eq_true_eq] at ho
    obtain ⟨_, e, he, hd⟩ := ho
    simp only [SysState.maybeOwed, List.mem_append, List.mem_map]
    exact .inl (.inl (.inr ⟨e, he, by simp [hd]⟩))
  | output out =>
    simp only [SysState.owed, List.contains_iff_mem] at ho
    simp only [SysState.maybeOwed, List.mem_append, List.mem_map]
    exact .inl (.inr ⟨out, ho, rfl⟩)
  | input _ | duplicate _ | drop _ | crash _ | restart | tick _ => simp [SysState.owed] at ho

theorem model_liveRespects [σ.Inspect] [sys.Inspect] [BEq D] [EquivBEq D]
    [∀ i, LawfulBEq (sys.State i)] (sc : Scenario σ D) (hdriver : sc.driver.Respects)
    (props : List (LeadsTo (World sys D))) (opts : Options (World sys D))
    (hprops : ∀ prop ∈ props, ∀ a b, World.Equiv sc.env a b →
      prop.p a = prop.p b ∧ prop.q a = prop.q b)
    (hconstraint : ∀ a b, World.Equiv sc.env a b → opts.constraint a = opts.constraint b) :
    (model sys sc).LiveRespects (systemFairness sc.env) (fun n => opts.constraint n.world)
      (Node.leadsTo props) where
  next a b hab l a' ha' := by
    have heq := Node.beq_iff_equiv.mp hab
    obtain ⟨b', hb', hequiv⟩ := heq.next hdriver (mem_model_next.mp ha')
    exact ⟨l, .of b', mem_model_next.mpr (by simpa using hb'),
      Node.beq_iff_equiv.mpr (by simpa using hequiv), fun _ => rfl,
      fun o => by simp [systemFairness, equiv_arms heq.state l]⟩
  due a b hab o := by
    rw [mem_due_systemFairness, mem_due_systemFairness]
    simp [equiv_owed (Node.beq_iff_equiv.mp hab).state o]
  constraint a b hab := hconstraint _ _ (Node.beq_iff_equiv.mp hab)
  prop q hq a b hab := by
    obtain ⟨q', hq', rfl⟩ := List.mem_map.mp hq
    exact hprops q' hq' _ _ (Node.beq_iff_equiv.mp hab)

/-- A complete PASS of `Check.liveSystem` means no constrained weakly-fair run of the checked
instance violates any of its `LeadsTo` properties. -/
theorem liveSystem_sound_of_respects [σ.Inspect] [sys.Inspect] [BEq D] [EquivBEq D] [Hashable D]
    [∀ i, LawfulBEq (sys.State i)] (sc : Scenario σ D) (hdriver : sc.driver.Respects)
    (props : List (LeadsTo (World sys D))) (opts : Options (World sys D))
    (hprops : ∀ prop ∈ props, ∀ a b, World.Equiv sc.env a b →
      prop.p a = prop.p b ∧ prop.q a = prop.q b)
    (hconstraint : ∀ a b, World.Equiv sc.env a b → opts.constraint a = opts.constraint b)
    (hok : (liveSystem sys sc props opts).ok = true)
    {r : (model sys sc).Run}
    (hcon : r.Constrained (fun n => opts.constraint n.world))
    (hfair : r.Fair (systemFairness sc.env)) :
    ∀ prop ∈ props, ¬ (LeadsTo.mk prop.name (fun n : Node sys sc.env D => prop.p n.world)
      (fun n => prop.q n.world)).Violated r := by
  have hok' : (live (model sys sc) (systemFairness sc.env) (Node.leadsTo props)
      (Node.options opts)).ok = true := by
    simp only [liveSystem, LiveReport.ok, LiveReport.verdict, LiveReport.map] at hok ⊢
    cases hf : (live (model sys sc) (systemFairness sc.env) (Node.leadsTo props)
        (Node.options opts)).failure <;> simp [hf] at hok ⊢
    cases hc : (live (model sys sc) (systemFairness sc.env) (Node.leadsTo props)
        (Node.options opts)).complete <;> simp [hc] at hok ⊢
  have hsound := live_sound (model_liveRespects sc hdriver props opts hprops hconstraint)
    hok' hcon hfair
  intro prop hprop
  exact hsound _ (List.mem_map.mpr ⟨prop, hprop, rfl⟩)

/-- `liveSystem_sound_of_respects` for a driver whose `==` is equality. -/
theorem liveSystem_sound [σ.Inspect] [sys.Inspect] [BEq D] [LawfulBEq D] [Hashable D]
    [∀ i, LawfulBEq (sys.State i)] (sc : Scenario σ D)
    (props : List (LeadsTo (World sys D))) (opts : Options (World sys D))
    (hprops : ∀ prop ∈ props, ∀ a b, World.Equiv sc.env a b →
      prop.p a = prop.p b ∧ prop.q a = prop.q b)
    (hconstraint : ∀ a b, World.Equiv sc.env a b → opts.constraint a = opts.constraint b)
    (hok : (liveSystem sys sc props opts).ok = true)
    {r : (model sys sc).Run}
    (hcon : r.Constrained (fun n => opts.constraint n.world))
    (hfair : r.Fair (systemFairness sc.env)) :
    ∀ prop ∈ props, ¬ (LeadsTo.mk prop.name (fun n : Node sys sc.env D => prop.p n.world)
      (fun n => prop.q n.world)).Violated r :=
  liveSystem_sound_of_respects sc (.of_lawful _) props opts hprops hconstraint hok hcon hfair

/-- A lasso `Check.liveSystem` reports witnesses an infinite weakly-fair run of the checked
instance violating the named `LeadsTo` property. -/
theorem liveSystem_starved_sound [σ.Inspect] [sys.Inspect] [BEq D] [EquivBEq D] [Hashable D]
    [∀ i, LawfulBEq (sys.State i)] (sc : Scenario σ D) (hdriver : sc.driver.Respects)
    (props : List (LeadsTo (World sys D))) (opts : Options (World sys D))
    (hprops : ∀ prop ∈ props, ∀ a b, World.Equiv sc.env a b →
      prop.p a = prop.p b ∧ prop.q a = prop.q b)
    (hconstraint : ∀ a b, World.Equiv sc.env a b → opts.constraint a = opts.constraint b)
    {name : String} {x : Lasso (World sys D) (Event σ)}
    (h : (liveSystem sys sc props opts).failure = some (.starved name x)) :
    ∃ prop ∈ props, prop.name = name ∧
      ∃ r : (model sys sc).Run, r.Fair (systemFairness sc.env) ∧
        (LeadsTo.mk prop.name (fun n : Node sys sc.env D => prop.p n.world)
          (fun n => prop.q n.world)).Violated r := by
  simp only [liveSystem, LiveReport.map, Option.map_eq_some_iff] at h
  obtain ⟨fail, hfail, hmap⟩ := h
  cases fail with
  | unchecked _ | unreached _ => simp at hmap
  | starved name₀ x₀ =>
    simp only [LiveFailure.starved.injEq] at hmap
    obtain ⟨rfl, rfl⟩ := hmap
    obtain ⟨q, hq, hname, r, hfair, hviol⟩ :=
      live_starved_sound (model_liveRespects sc hdriver props opts hprops hconstraint) hfail
    obtain ⟨prop, hprop, rfl⟩ := List.mem_map.mp hq
    exact ⟨prop, hprop, hname, r, hfair, hviol⟩

/-- A violation `Check.systemFingerprinted` reports is real, whatever the hashes: the events of its
trace are a run of the semantics from the initial state, and the named property is false in the
state they reach. -/
theorem systemFingerprinted_violated [σ.Inspect] [sys.Inspect] [Hashable D] (sc : Scenario σ D)
    (props : List (Property (World sys D))) (opts : Options (World sys D)) {name : String}
    {t : Trace (World sys D) (Event σ)}
    (h : (systemFingerprinted sys sc props opts).failure = some (.violated name t)) :
    (SysState.init sys sc.env).run sc.env t.labels = some t.last.state ∧
      ∃ p, .always name p ∈ props ∧ p t.last = false := by
  simp only [systemFingerprinted, Report.map, Option.map_eq_some_iff] at h
  obtain ⟨failure, hsearch, hmap⟩ := h
  cases failure with
  | deadlock t₀ => simp at hmap
  | unreached names => simp at hmap
  | violated name₀ t₀ =>
    simp only [Failure.violated.injEq] at hmap
    obtain ⟨rfl, rfl⟩ := hmap
    obtain ⟨⟨hinit, hsteps⟩, _, p', hp', hfalse⟩ := fingerprint_violated hsearch
    obtain ⟨prop, hprop, hprop'⟩ := List.mem_map.mp hp'
    rw [Trace.last_map, Trace.labels_map]
    have hstart : t₀.init.world.state = SysState.init sys sc.env := by
      rw [mem_model_init.mp hinit]
      rfl
    refine ⟨?_, ?_⟩
    · rw [← hstart]
      exact run_of_steps t₀.init t₀.steps hsteps
    · cases prop with
      | sometimes n q => simp at hprop'
      | always n q =>
        simp only [Property.always.injEq] at hprop'
        obtain ⟨rfl, rfl⟩ := hprop'
        exact ⟨q, hprop, hfalse⟩

/-- **Every failure reported by `Check.dstSystem` (shrunk or raw) is a genuine run of the
semantics** from `SysState.init` that replays through `SysState.run` and violates the named
`always` property. -/
theorem dstSystem_failure_valid [σ.Inspect] [sys.Inspect]
    (sc : Scenario σ D) (props : List (Property (World sys D))) (cfg : Dst.Config)
    {f : DstFailure (World sys D) (Event σ)}
    (h : (dstSystem sys sc props cfg).failure = some f) :
    (SysState.init sys sc.env).run sc.env f.trace.labels = some f.trace.last.state ∧
      ∃ p, Property.always f.property p ∈ props ∧ p f.trace.last = false := by
  simp only [dstSystem, DstReport.map, Option.map_eq_some_iff] at h
  obtain ⟨f₀, hdst, hmap⟩ := h
  subst hmap
  obtain ⟨⟨hinit, hsteps⟩, _, p', hp', hfalse⟩ := dstWithRole_sound_spec (model sys sc)
    (Node.props props) (Dst.roleOfKind ∘ Event.kind) cfg hdst
  obtain ⟨prop, hprop, hprop'⟩ := List.mem_map.mp hp'
  rw [Trace.last_map, Trace.labels_map]
  have hstart : f₀.trace.init.world.state = SysState.init sys sc.env := by
    rw [mem_model_init.mp hinit]
    rfl
  refine ⟨?_, ?_⟩
  · rw [← hstart]
    exact run_of_steps f₀.trace.init f₀.trace.steps hsteps
  · cases prop with
    | sometimes _ _ => simp at hprop'
    | always n q =>
      simp only [Property.always.injEq] at hprop'
      obtain ⟨rfl, rfl⟩ := hprop'
      exact ⟨q, hprop, hfalse⟩

end Check

end Lanes
