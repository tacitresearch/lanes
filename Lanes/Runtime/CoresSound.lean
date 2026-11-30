/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Runtime.Cores

/-!
The cores refine the semantics: every run of `Cores.Step` from the process's start is a run of
the semantics on reliable links (`Cores.refines`), as `Sched.Run.reachable` is of the
free-running scheduler.
-/

@[expose] public section

namespace Lanes.Cores

open Lanes.Sched (Slot Item Job Work Reliable mailEnvs kernel_reliable)

variable {σ : Signature} {sys : System σ} {env : EnvModel σ}

/-- The messages among posts, oldest first. -/
def mails (posts : List (Post σ)) : List (Envelope σ) :=
  posts.filterMap fun
    | .mail e => some e
    | .input _ => none

@[simp] theorem mails_nil : mails ([] : List (Post σ)) = [] := rfl
@[simp] theorem mails_cons_mail (e : Envelope σ) (l : List (Post σ)) :
    mails (.mail e :: l) = e :: mails l := rfl
@[simp] theorem mails_cons_input (x : σ.In) (l : List (Post σ)) :
    mails (.input x :: l) = mails l := rfl
@[simp] theorem mails_append (a b : List (Post σ)) : mails (a ++ b) = mails a ++ mails b :=
  List.filterMap_append
@[simp] theorem mails_map_mail (l : List (Envelope σ)) : mails (l.map Post.mail) = l := by
  induction l <;> simp_all

theorem mem_mails {e : Envelope σ} {l : List (Post σ)} : e ∈ mails l ↔ .mail e ∈ l := by
  induction l with
  | nil => simp
  | cons x l ih => cases x <;> simp [ih]

namespace Model

/-- What the sender's core has not posted yet: nothing from outside. -/
def sent (p : Plan σ) (m : Model sys) : Option σ.Id → List (Envelope σ)
  | none => []
  | some k => m.out (p.home k)

/-- On every link, the messages in flight are those in the receiver's mailbox, then those in
`hand` (taken out of an inbox, or sent to the sender's own core, and not yet in a mailbox), then
those in the receiver's core's inbox, then those the sender's core has not posted, in order. -/
def Coherent (p : Plan σ) (m : Model sys) (hand : List (Post σ)) : Prop :=
  ∀ src dst, m.net.filter (onLink src dst)
    = mailEnvs dst src (m.slot dst).mail.toList ++ (mails hand).filter (onLink src dst)
      ++ (mails (m.inbox (p.home dst)).toList).filter (onLink src dst)
      ++ (m.sent p src).filter (onLink src dst)

/-- What a core has not posted, an actor of that core sent to an actor of another core. -/
def OutHome (p : Plan σ) (m : Model sys) : Prop :=
  ∀ c, ∀ e ∈ m.out c, (∃ k, e.src = some k ∧ p.home k = c) ∧ p.home e.dst ≠ c

/-- A message in a core's inbox is to an actor of that core, from an actor of another. -/
def InboxHome (p : Plan σ) (m : Model sys) : Prop :=
  ∀ c e, .mail e ∈ (m.inbox c).toList → p.home e.dst = c ∧ ∃ k, e.src = some k ∧ p.home k ≠ c

/-- What every state of the cores satisfies. -/
structure Inv (p : Plan σ) (m : Model sys) : Prop where
  coherent : m.Coherent p []
  outHome : m.OutHome p
  inboxHome : m.InboxHome p

variable {p : Plan σ} {m : Model sys}

@[simp] theorem setSlot_slot (m : Model sys) (i : σ.Id) (s : Slot sys i) :
    (m.setSlot i s).slot = update m.slot i s := rfl
@[simp] theorem setSlot_out (m : Model sys) (i : σ.Id) (s : Slot sys i) :
    (m.setSlot i s).out = m.out := rfl
@[simp] theorem setSlot_inbox (m : Model sys) (i : σ.Id) (s : Slot sys i) :
    (m.setSlot i s).inbox = m.inbox := rfl
@[simp] theorem setSlot_net (m : Model sys) (i : σ.Id) (s : Slot sys i) :
    (m.setSlot i s).net = m.net := rfl
@[simp] theorem setSlot_outbox (m : Model sys) (i : σ.Id) (s : Slot sys i) :
    (m.setSlot i s).outbox = m.outbox := rfl
@[simp] theorem setSlot_clock (m : Model sys) (i : σ.Id) (s : Slot sys i) :
    (m.setSlot i s).clock = m.clock := rfl

@[simp] theorem deliverTo_slot (m : Model sys) (i : σ.Id) (x : Item σ i) :
    (m.deliverTo i x).slot = update m.slot i ((m.slot i).push x).2 := rfl
@[simp] theorem deliverTo_out (m : Model sys) (i : σ.Id) (x : Item σ i) :
    (m.deliverTo i x).out = m.out := rfl
@[simp] theorem deliverTo_inbox (m : Model sys) (i : σ.Id) (x : Item σ i) :
    (m.deliverTo i x).inbox = m.inbox := rfl
@[simp] theorem deliverTo_net (m : Model sys) (i : σ.Id) (x : Item σ i) :
    (m.deliverTo i x).net = m.net := rfl
@[simp] theorem deliverTo_outbox (m : Model sys) (i : σ.Id) (x : Item σ i) :
    (m.deliverTo i x).outbox = m.outbox := rfl
@[simp] theorem deliverTo_clock (m : Model sys) (i : σ.Id) (x : Item σ i) :
    (m.deliverTo i x).clock = m.clock := rfl

@[simp] theorem land_out (m : Model sys) (x : Post σ) : (m.land x).out = m.out := by
  cases x
  · simp only [land, arrive]; rfl
  · rfl
@[simp] theorem land_inbox (m : Model sys) (x : Post σ) : (m.land x).inbox = m.inbox := by
  cases x
  · simp only [land, arrive]; rfl
  · rfl
@[simp] theorem land_outbox (m : Model sys) (x : Post σ) : (m.land x).outbox = m.outbox := by
  cases x
  · simp only [land, arrive]; rfl
  · rfl
@[simp] theorem land_clock (m : Model sys) (x : Post σ) : (m.land x).clock = m.clock := by
  cases x
  · simp only [land, arrive]; rfl
  · rfl

@[simp] theorem foldl_land_out (l : List (Post σ)) (m : Model sys) :
    (l.foldl land m).out = m.out := by
  induction l generalizing m <;> simp_all
@[simp] theorem foldl_land_inbox (l : List (Post σ)) (m : Model sys) :
    (l.foldl land m).inbox = m.inbox := by
  induction l generalizing m <;> simp_all
@[simp] theorem foldl_land_clock (l : List (Post σ)) (m : Model sys) :
    (l.foldl land m).clock = m.clock := by
  induction l generalizing m <;> simp_all

@[simp] theorem abs_clock (m : Model sys) : m.abs.clock = m.clock := rfl

@[simp] theorem sent_none (m : Model sys) : m.sent p none = [] := rfl
@[simp] theorem sent_some (m : Model sys) (k : σ.Id) : m.sent p (some k) = m.out (p.home k) := rfl

/-! ## What the cores stand for -/

theorem abs_deliverTo (m : Model sys) (i : σ.Id) (x : Item σ i) :
    (m.deliverTo i x).abs = m.abs := by
  refine SysState.ext' ?_ ?_ ?_ ?_ ?_
  · funext k; by_cases hk : k = i
    · subst hk; simp [abs]
    · simp [abs, hk]
  · funext k; by_cases hk : k = i
    · subst hk; simp [abs]
    · simp [abs, hk]
  · rfl
  · funext k; by_cases hk : k = i
    · subst hk; simp [abs]
    · simp [abs, hk]
  · rfl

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

theorem abs_arrive (m : Model sys) (x : σ.In) :
    (m.arrive x).abs
      = { m.abs with net := m.abs.net ++ [⟨none, (sys.accept x).1, (sys.accept x).2⟩] } := by
  unfold arrive
  rcases hx : sys.accept x with ⟨i, msg⟩
  have hp := abs_deliverTo m i (.msg none msg)
  dsimp only
  refine SysState.ext' ?_ ?_ ?_ ?_ ?_
  · have := congrArg SysState.state hp; exact this
  · have := congrArg SysState.up hp; exact this
  · rfl
  · have := congrArg SysState.timers hp; exact this
  · rfl

/-- Landing posts is the arrival of the inputs among them. -/
theorem run_foldl_land (l : List (Post σ)) (m : Model sys) :
    m.abs.run env (l.filterMap Post.event?) = some (l.foldl land m).abs := by
  induction l generalizing m with
  | nil => rfl
  | cons x l ih =>
    cases x with
    | input x =>
      simp only [List.filterMap_cons, Post.event?, List.foldl_cons, land, SysState.run,
        SysState.step, Option.bind_some, ← ih]
      rw [abs_arrive]
    | mail e =>
      simp only [List.filterMap_cons, Post.event?, List.foldl_cons, land, ← ih, abs_deliverTo]

theorem abs_foldl_deliver (l : List (Envelope σ)) (m : Model sys) :
    (l.foldl (fun m e => m.deliverTo e.dst (.msg e.src e.msg)) m).abs = m.abs := by
  induction l generalizing m with
  | nil => rfl
  | cons e l ih => simp [ih, abs_deliverTo]

/-! ## Coherence -/

open Lanes.Sched (mailEnvs_append mailEnvs_msg filter_onLink_eq_nil mem_mailEnvs)

theorem mails_filter_onLink_none {l : List (Post σ)} (h : ∀ e, .mail e ∈ l → e.src ≠ none)
    (dst : σ.Id) : (mails l).filter (onLink none dst) = [] :=
  filter_onLink_eq_nil fun e he => .inl (h e (mem_mails.mp he))

theorem InboxHome.filter_none (h : m.InboxHome p) (c : Nat) (dst : σ.Id) :
    (mails (m.inbox c).toList).filter (onLink none dst) = [] :=
  mails_filter_onLink_none (fun e he => by
    obtain ⟨-, k, hk, -⟩ := h c e he
    simp [hk]) dst

/-- Only the mailboxes' messages, the hand, the inboxes, what the cores have not posted and the
ghost of the messages in flight matter to coherence. -/
theorem Coherent.of_mail {m' : Model sys} {hand : List (Post σ)} (h : m.Coherent p hand)
    (hnet : m'.net = m.net) (hout : m'.out = m.out)
    (hinbox : ∀ c, mails (m'.inbox c).toList = mails (m.inbox c).toList)
    (hmail : ∀ k src, mailEnvs k src (m'.slot k).mail.toList
      = mailEnvs k src (m.slot k).mail.toList) :
    m'.Coherent p hand := by
  intro src dst
  have hs : m'.sent p src = m.sent p src := by cases src <;> simp [hout]
  rw [hnet, hmail, hinbox, hs]
  exact h src dst

theorem sent_congr {m' : Model sys} (hout : m'.out = m.out) (src : Option σ.Id) :
    m'.sent p src = m.sent p src := by
  cases src <;> simp [hout]

@[simp] theorem land_mail (m : Model sys) (e : Envelope σ) :
    m.land (.mail e) = m.deliverTo e.dst (.msg e.src e.msg) := rfl

theorem land_input_net (m : Model sys) (x : σ.In) :
    (m.land (.input x)).net = m.net ++ [⟨none, (sys.accept x).1, (sys.accept x).2⟩] := by
  simp only [land, arrive]

theorem land_input_slot (m : Model sys) (x : σ.In) :
    (m.land (.input x)).slot
      = update m.slot (sys.accept x).1 ((m.slot _).push (.msg none (sys.accept x).2)).2 := by
  simp only [land, arrive]; rfl

/-- A post landed leaves the hand for its mailbox. -/
theorem Coherent.land {x : Post σ} {rest : List (Post σ)} (h : m.Coherent p (x :: rest))
    (hsrc : ∀ e, .mail e ∈ x :: rest → e.src ≠ none) (hin : m.InboxHome p) :
    (m.land x).Coherent p rest := by
  intro src dst
  have h' := h src dst
  rw [sent_congr (land_out m x), land_inbox]
  cases x with
  | mail e =>
    obtain ⟨es, ed, em⟩ := e
    simp only [mails_cons_mail] at h'
    simp only [land_mail, deliverTo_net, deliverTo_slot]
    rw [h']
    by_cases hd : dst = ed
    · subst hd
      by_cases hsr : es = src
      · subst hsr
        simp [mailEnvs_append, mailEnvs, onLink]
      · simp [mailEnvs_append, mailEnvs, onLink, hsr, Ne.symm hsr]
    · simp [hd, onLink, Ne.symm hd]
  | input x =>
    simp only [mails_cons_input] at h'
    rw [land_input_net, land_input_slot, List.filter_append, h']
    rcases hx : sys.accept x with ⟨i, msg⟩
    by_cases hd : dst = i
    · subst hd
      cases src with
      | none =>
        have h1 := mails_filter_onLink_none (fun e he => hsrc e (List.mem_cons_of_mem _ he)) dst
        have h2 := hin.filter_none (p.home dst) dst
        simp [mailEnvs_append, mailEnvs, onLink, h1, h2]
      | some k => simp [mailEnvs_append, mailEnvs, onLink]
    · simp [hd, onLink, Ne.symm hd]

/-- Landing the whole hand empties it. -/
theorem Coherent.foldl_land {hand : List (Post σ)} (h : m.Coherent p hand)
    (hsrc : ∀ e, .mail e ∈ hand → e.src ≠ none) (hin : m.InboxHome p) :
    (hand.foldl Model.land m).Coherent p [] := by
  induction hand generalizing m with
  | nil => exact h
  | cons x rest ih =>
    refine ih (h.land hsrc hin) (fun e he => hsrc e (List.mem_cons_of_mem _ he)) ?_
    intro c e he
    exact hin c e (by simpa using he)

theorem InboxHome.of_inbox {m' : Model sys} (h : m.InboxHome p) (hinbox : m'.inbox = m.inbox) :
    m'.InboxHome p := by
  intro c e he; rw [hinbox] at he; exact h c e he

theorem OutHome.of_out {m' : Model sys} (h : m.OutHome p) (hout : m'.out = m.out) :
    m'.OutHome p := by
  intro c e he; rw [hout] at he; exact h c e he

/-! ## A step -/

theorem Coherent.take (h : m.Coherent p []) {i : σ.Id} {j : Job sys i} {s : Slot sys i}
    (htake : (m.slot i).take = (.job j, s)) :
    ({ m.setSlot i s with net := m.base i j.work } : Model sys).Coherent p [] := by
  obtain ⟨-, -, hcase⟩ := Slot.take_eq_job htake
  rcases hcase with ⟨src₀, msg, rest, hw, hpop, -, hmail, -, -⟩
      | ⟨src₀, msg, rest, hw, hpop, -, hmail, -, -⟩ | ⟨msg, due, rest, hw, hpop, -, -, hmail, -, -⟩
  · have hlist := Fifo.toList_of_pop? hpop
    intro src dst
    have hs : ({ m.setSlot i s with net := m.base i j.work } : Model sys).sent p src
        = m.sent p src := sent_congr rfl src
    rw [hs]
    simp only [hw, base, setSlot_slot, setSlot_inbox]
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
  · refine h.of_mail (by simp [hw, base]) rfl (fun _ => rfl) fun k src => ?_
    by_cases hk : k = i
    · subst hk; simp [hmail]
    · simp [hk]
  · refine h.of_mail (by simp [hw, base]) rfl (fun _ => rfl) fun k src => ?_
    by_cases hk : k = i
    · subst hk; simp [hmail, Fifo.toList_of_pop? hpop]
    · simp [hk]

theorem Coherent.stale (h : m.Coherent p []) {i : σ.Id} {s : Slot sys i}
    (htake : (m.slot i).take = (.stale, s)) : (m.setSlot i s).Coherent p [] := by
  obtain ⟨msg, due, hmail, -, -⟩ := Slot.take_eq_stale htake
  refine h.of_mail rfl rfl (fun _ => rfl) fun k src => ?_
  by_cases hk : k = i
  · subst hk; simp [hmail]
  · simp [hk]

/-- A step written back, before what it sent to its own core is in the mailboxes. -/
def stage (p : Plan σ) (m : Model sys) (i : σ.Id) (s : Slot sys i) (j : Job sys i)
    (now_ms : Nat) : Model sys :=
  { m.setSlot i (s.put now_ms (j.run m.clock)).1 with
    out := update m.out (p.home i) (p.split i (s.put now_ms (j.run m.clock)).2.sends).2
    net := (if (j.run m.clock).2.any Effect.isStop
        then (m.base i j.work).filter (Sched.Model.keep i) else m.base i j.work)
      ++ (s.put now_ms (j.run m.clock)).2.sends
    outbox := m.outbox ++ (s.put now_ms (j.run m.clock)).2.outputs }

@[simp] theorem stage_slot (p : Plan σ) (m : Model sys) (i : σ.Id) (s : Slot sys i)
    (j : Job sys i) (now_ms : Nat) :
    (m.stage p i s j now_ms).slot = update m.slot i (s.put now_ms (j.run m.clock)).1 := rfl
@[simp] theorem stage_inbox (p : Plan σ) (m : Model sys) (i : σ.Id) (s : Slot sys i)
    (j : Job sys i) (now_ms : Nat) : (m.stage p i s j now_ms).inbox = m.inbox := rfl
@[simp] theorem stage_net (p : Plan σ) (m : Model sys) (i : σ.Id) (s : Slot sys i)
    (j : Job sys i) (now_ms : Nat) :
    (m.stage p i s j now_ms).net = (if (j.run m.clock).2.any Effect.isStop
        then (m.base i j.work).filter (Sched.Model.keep i) else m.base i j.work)
      ++ (s.put now_ms (j.run m.clock)).2.sends := rfl
theorem stage_out (p : Plan σ) (m : Model sys) (i : σ.Id) (s : Slot sys i)
    (j : Job sys i) (now_ms : Nat) :
    (m.stage p i s j now_ms).out
      = update m.out (p.home i) (p.split i (s.put now_ms (j.run m.clock)).2.sends).2 := rfl

theorem foldl_deliver_with (l : List (Envelope σ)) (m : Model sys) (o : Nat → List (Envelope σ))
    (n : List (Envelope σ)) (ob : List σ.Out) :
    l.foldl (fun m e => m.deliverTo e.dst (.msg e.src e.msg)) { m with out := o, net := n, outbox := ob }
      = { l.foldl (fun m e => m.deliverTo e.dst (.msg e.src e.msg)) m with
          out := o, net := n, outbox := ob } := by
  induction l generalizing m with
  | nil => rfl
  | cons e l ih =>
    have hd : ({ m with out := o, net := n, outbox := ob } : Model sys).deliverTo e.dst
        (.msg e.src e.msg) = { m.deliverTo e.dst (.msg e.src e.msg) with out := o, net := n, outbox := ob } := rfl
    rw [List.foldl_cons, List.foldl_cons, hd, ih]

theorem commit_eq (p : Plan σ) (m : Model sys) (i : σ.Id) (s : Slot sys i) (j : Job sys i)
    (now_ms : Nat) :
    m.commit p i s j now_ms
      = ((p.split i (s.put now_ms (j.run m.clock)).2.sends).1.map Post.mail).foldl land
          (m.stage p i s j now_ms) := by
  rw [List.foldl_map]
  simp only [land_mail]
  unfold stage
  rw [foldl_deliver_with]
  rfl

theorem abs_foldl_land_mails (l : List (Envelope σ)) (m : Model sys) :
    ((l.map Post.mail).foldl land m).abs = m.abs := by
  rw [List.foldl_map]
  exact abs_foldl_deliver l m

theorem filter_home_onLink (p : Plan σ) (i : σ.Id) (l : List (Envelope σ)) (src : Option σ.Id)
    (dst : σ.Id) :
    (l.filter fun e => decide (p.home e.dst = p.home i)).filter (onLink src dst)
      = if p.home dst = p.home i then l.filter (onLink src dst) else [] := by
  rw [List.filter_filter]
  split
  · next hd =>
    congr 1; funext e
    by_cases hon : onLink src dst e = true
    · have : e.dst = dst := by simp [onLink] at hon; exact hon.2
      simp [hon, this, hd]
    · simp [hon]
  · next hd =>
    rw [List.filter_eq_nil_iff]
    intro e _
    by_cases hon : onLink src dst e = true
    · have : e.dst = dst := by simp [onLink] at hon; exact hon.2
      simp [hon, this, hd]
    · simp [hon]

theorem filter_home_ne_onLink (p : Plan σ) (i : σ.Id) (l : List (Envelope σ))
    (src : Option σ.Id) (dst : σ.Id) :
    (l.filter fun e => decide (p.home e.dst ≠ p.home i)).filter (onLink src dst)
      = if p.home dst = p.home i then [] else l.filter (onLink src dst) := by
  rw [List.filter_filter]
  split
  · next hd =>
    rw [List.filter_eq_nil_iff]
    intro e _
    by_cases hon : onLink src dst e = true
    · have : e.dst = dst := by simp [onLink] at hon; exact hon.2
      simp [hon, this, hd]
    · simp [hon]
  · next hd =>
    congr 1; funext e
    by_cases hon : onLink src dst e = true
    · have : e.dst = dst := by simp [onLink] at hon; exact hon.2
      simp [hon, this, hd]
    · simp [hon]

/-- On each link, what a step of `i` sent comes after what waits in the inbox and what its core
had not posted, and the part of it to `i`'s own core before what waits in the inbox and the part
to other cores after. -/
theorem split_onLink {m' : Model sys} {i : σ.Id} (hout : m.out (p.home i) = [])
    (hin : m.InboxHome p) {sends : List (Envelope σ)} (hsrc : ∀ e ∈ sends, e.src = some i)
    (hout' : m'.out = update m.out (p.home i) (p.split i sends).2) (src : Option σ.Id)
    (dst : σ.Id) :
    (mails (m.inbox (p.home dst)).toList).filter (onLink src dst)
        ++ (m.sent p src).filter (onLink src dst) ++ sends.filter (onLink src dst)
      = (p.split i sends).1.filter (onLink src dst)
        ++ (mails (m.inbox (p.home dst)).toList).filter (onLink src dst)
        ++ (m'.sent p src).filter (onLink src dst) := by
  have hX : src ≠ some i → sends.filter (onLink src dst) = [] := fun hs =>
    filter_onLink_eq_nil fun e he => .inl ((hsrc e he) ▸ fun h => hs h.symm)
  simp only [Plan.split, filter_home_onLink]
  by_cases hs : ∃ k, src = some k ∧ p.home k = p.home i
  · obtain ⟨k, rfl, hk⟩ := hs
    have hS : (m.sent p (some k)).filter (onLink (some k) dst) = [] := by simp [hk, hout]
    have hS' : m'.sent p (some k) = (p.split i sends).2 := by simp [hout', hk]
    rw [hS, hS', Plan.split, filter_home_ne_onLink]
    by_cases hki : k = i
    · subst hki
      by_cases hd : p.home dst = p.home k
      · have hI : (mails (m.inbox (p.home dst)).toList).filter (onLink (some k) dst) = [] :=
          filter_onLink_eq_nil fun e he => by
            obtain ⟨-, k', hk', hne⟩ := hin _ e (mem_mails.mp he)
            refine .inl fun h => hne ?_
            rw [hk'] at h; cases h; exact hd.symm
        rw [hd] at hI
        simp [hd, hI]
      · simp [hd]
    · simp [hX (fun h => hki (Option.some.inj h))]
  · have hS' : m'.sent p src = m.sent p src := by
      cases src with
      | none => rfl
      | some k =>
        have hk : p.home k ≠ p.home i := fun hk => hs ⟨k, rfl, hk⟩
        simp [hout', hk]
    have hX' := hX fun h => hs ⟨i, h, rfl⟩
    simp [hS', hX']

/-- A step written back keeps the mailboxes coherent with the messages in flight, with what it
sent to its own core in hand, if what its core had not posted is empty and a step that stops its
actor is taken only when `Clear`. -/
theorem coherent_stage {i : σ.Id} {j : Job sys i} {s : Slot sys i}
    (h1 : ({ m.setSlot i s with net := m.base i j.work } : Model sys).Coherent p [])
    (now_ms : Nat) (hout : m.out (p.home i) = []) (hin : m.InboxHome p)
    (hstop : (j.run m.clock).2.any Effect.isStop = true → m.Clear p i) :
    (m.stage p i s j now_ms).Coherent p
      ((p.split i (s.put now_ms (j.run m.clock)).2.sends).1.map Post.mail) := by
  obtain ⟨-, -, -, hmail', hsends⟩ :=
    Slot.put_settle now_ms (j.run m.clock) s (m.setSlot i s).abs (by simp [abs]) (by simp [abs])
      kernel_reliable
  intro src dst
  have h1' := h1 src dst
  have hs : ({ m.setSlot i s with net := m.base i j.work } : Model sys).sent p src
      = m.sent p src := sent_congr rfl src
  rw [hs] at h1'
  simp only [setSlot_slot, setSlot_inbox, mails_nil, List.filter_nil, List.append_nil] at h1'
  have hG := split_onLink (m' := m.stage p i s j now_ms) hout hin
    (fun e he => (hsends e he).1) (stage_out ..) src dst
  simp only [stage_slot, stage_inbox, stage_net, mails_map_mail, List.filter_append]
  by_cases hst : (j.run m.clock).2.any Effect.isStop = true
  · simp only [hst, ite_true, Sched.Model.filter_keep_onLink] at hmail' ⊢
    by_cases hd : dst = i
    · subst hd
      obtain ⟨hc1, hc2⟩ := hstop hst
      have hX : (s.put now_ms (j.run m.clock)).2.sends.filter (onLink src dst) = [] :=
        filter_onLink_eq_nil fun e he => .inr ((hsends e he).2 hst)
      have hI : (mails (m.inbox (p.home dst)).toList).filter (onLink src dst) = [] :=
        filter_onLink_eq_nil fun e he => .inr (hc2 e (mem_mails.mp he))
      have hS : (m.sent p src).filter (onLink src dst) = [] := by
        cases src with
        | none => rfl
        | some k => exact filter_onLink_eq_nil fun e he => .inr (hc1 k e he)
      rw [hX, hI, hS] at hG
      simp only [List.append_nil, List.nil_append] at hG
      simp only [ite_true, update_self, hmail', Fifo.toList_empty, Sched.mailEnvs_nil, hX,
        List.nil_append]
      simp only [Plan.split, filter_home_onLink, hX, ite_self] at hG ⊢
      rw [hI]
      simpa using hG.symm
    · simp only [hd, ite_false, ne_eq, not_false_eq_true, update_of_ne] at h1' ⊢
      rw [h1']
      simp only [List.append_assoc] at hG ⊢
      rw [hG]
  · simp only [hst, Bool.false_eq_true, ite_false] at hmail' ⊢
    rw [h1']
    have hm : mailEnvs dst src (update m.slot i (s.put now_ms (j.run m.clock)).1 dst).mail.toList
        = mailEnvs dst src (update m.slot i s dst).mail.toList := by
      by_cases hd : dst = i
      · subst hd; simp [hmail']
      · simp [hd]
    rw [hm]
    simp only [List.append_assoc] at hG ⊢
    rw [hG]

end Model

end Lanes.Cores
