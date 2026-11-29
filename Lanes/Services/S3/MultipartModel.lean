/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Outside.Rpc

/-!
# A store's multipart uploads

S3's multipart upload as a model: an upload is begun for a key and given an id; parts are sent
under it by number, in any order and any number of times; a Complete lists parts by number and
tag (S3's ETag, a digest of the part), in ascending order, and the object is then those parts,
in that order. An abort ends an upload.

What makes it a model is what is not known. A part sent may have been stored whatever its answer
(late, `unknown`, an error), so a part number may hold any part sent under it; and a Complete
sent may take effect whatever its answer, so a read may see the object it lists. A Complete is
answered `completed` only for a listing whose every part was sent, with that tag, and only with
one listing an upload: a Complete sent again with the same listing is answered as the first, and
one with another listing is refused. After an abort answered, nothing of the upload completes.
A call is answered `gone`, S3's `NoSuchUpload`, only for an upload never begun or one a
Complete or an abort was sent for by another call: the upload was completed or aborted. A read
that finds nothing at the key of an upload that is gone settles it: it did not complete, and
no Complete of it takes effect after.
An object at a key before the run (`present`) may be read at any time, as may one a Complete
lists: the model does not say which of two objects written to a key a read sees.

Proved, in every run the model allows (`Multipart.read_listed`): an object a read is answered
with was there before the run, or consists exactly of the parts some Complete of its key listed,
in order, each one sent as that part of that upload, with the tag listed; and a Complete is
answered `completed` only for such a listing (`Multipart.completed_sent`). After an abort is
answered, nothing read for the first time is the upload's (`Multipart.aborted_makes_nothing`).
Not modelled:
ListParts, the order between two uploads of one key (a read may see either), part sizes, and
the time a call takes.
-/

@[expose] public section

namespace Lanes.Multipart

inductive Request (K V T : Type) where
  | create (key : K)
  | part (upload number : Nat) (value : V)
  | complete (key : K) (upload : Nat) (parts : List (Nat × T))
  | abort (upload : Nat)
  | get (key : K)
  deriving DecidableEq, Repr, Hashable

inductive Answer (V T : Type) where
  | created (upload : Nat)
  | stored (tag : T)
  | completed
  | aborted
  | found (object : List V)
  | missing
  /-- No such upload: it was completed or aborted, or never begun. -/
  | gone
  /-- An error, which may have come after the request took effect. -/
  | refused
  deriving DecidableEq, Repr, Hashable

structure State (K V T : Type) where
  /-- The calls sent and not answered. -/
  open_ : List (Nat × Request K V T)
  /-- Each upload begun, with its key. -/
  uploads : List (Nat × K)
  /-- Every part sent: its upload, its number and what it holds. -/
  sent : List (Nat × Nat × V)
  /-- Every Complete sent, which may take effect: its upload, its key and its listing. -/
  completions : List (Nat × K × List (Nat × T))
  /-- The listing each upload's Complete was answered `completed` with. -/
  completed : List (Nat × List (Nat × T))
  /-- Every abort sent, which may take effect. -/
  aborts : List Nat
  /-- The uploads that cannot complete: an abort was answered, or the upload was gone and its
  key held nothing. -/
  aborted : List Nat
  /-- The uploads a call was answered `gone` for. -/
  gone : List Nat
  /-- Every object a read was answered with, under its key. -/
  read : List (K × List V)
  deriving DecidableEq, Repr, Hashable

variable {K V T : Type} [DecidableEq K] [DecidableEq V] [DecidableEq T]

/-- Whether `vs` are the parts `listing` names, in order: each sent as that part of `upload`,
with the tag listed. -/
def State.matches (d : State K V T) (tag : V → T) (upload : Nat) :
    List (Nat × T) → List V → Bool
  | [], [] => true
  | (n, t) :: listing, v :: vs =>
    (upload, n, v) ∈ d.sent && tag v == t && d.matches tag upload listing vs
  | _, _ => false

/-- Whether a part of each number `listing` names was sent under `upload` with its tag. -/
def State.held (d : State K V T) (tag : V → T) (upload : Nat) (listing : List (Nat × T)) : Bool :=
  listing.all fun (n, t) => d.sent.any fun (u, m, v) => u == upload && m == n && tag v == t

/-- A listing S3 takes: at least one part, in ascending order of number. -/
def ordered (listing : List (Nat × T)) : Bool :=
  !listing.isEmpty && decide ((listing.map (·.1)).Pairwise (· < ·))

/-- Whether a Complete of `upload` for `key` with `listing` may take effect. -/
def State.valid (d : State K V T) (tag : V → T) (key : K) (upload : Nat)
    (listing : List (Nat × T)) : Bool :=
  (upload, key) ∈ d.uploads && upload ∉ d.aborted && ordered listing && d.held tag upload listing

/-- Whether a read of `key` may see `vs`: what a Complete of it sent lists. -/
def State.readable (d : State K V T) (tag : V → T) (key : K) (vs : List V) : Bool :=
  d.completions.any fun (u, k, listing) =>
    k == key && d.valid tag key u listing && d.matches tag u listing vs

/-- Whether a Complete of `key` was answered `completed`, so a read cannot find nothing. -/
def State.done (d : State K V T) (key : K) : Bool :=
  d.completed.any fun (u, _) => (u, key) ∈ d.uploads

/-- Whether `upload` may be gone when `request` arrives: never begun, or a Complete or an abort
of it was sent by another call. -/
def State.mayBeGone (d : State K V T) (upload : Nat) (request : Request K V T) : Bool :=
  let own := match request with
    | .complete .. | .abort _ => 1
    | .create _ | .part .. | .get _ => 0
  !d.uploads.any (·.1 == upload)
    || own < (d.completions.filter (·.1 == upload)).length + (d.aborts.filter (· == upload)).length

def server (tag : V → T) (present : List (K × List V) := []) :
    Rpc.Server (State K V T) (Request K V T) (Answer V T) Empty where
  init := ⟨[], [], [], [], [], [], [], [], []⟩
  receive d call :=
    let d := { d with open_ := (call.id, call.request) :: d.open_ }
    match call.request with
    | .part u n v => { d with sent := (u, n, v) :: d.sent }
    | .complete k u listing => { d with completions := (u, k, listing) :: d.completions }
    | .abort u => { d with aborts := u :: d.aborts }
    | .create _ | .get _ => d
  answer d call a := do
    let (_, request) ← d.open_.find? (·.1 == call)
    let d' := { d with open_ := d.open_.filter (·.1 != call) }
    match request, a with
    | .create key, .created u =>
      if d.uploads.any (·.1 == u) then none else some { d' with uploads := (u, key) :: d.uploads }
    | .part u n v, .stored t =>
      if d.uploads.any (·.1 == u) && u ∉ d.aborted && 1 ≤ n && n ≤ 10000 && tag v == t then some d'
      else none
    | .complete key u listing, .completed =>
      if d.valid tag key u listing && d.completed.all (fun (u', l) => u' != u || l == listing) then
        some { d' with completed := (u, listing) :: d.completed }
      else none
    | .abort u, .aborted =>
      if d.uploads.any (·.1 == u) && !d.completed.any (·.1 == u) then
        some { d' with aborted := u :: d.aborted }
      else none
    | .get key, .found vs =>
      if (key, vs) ∈ present || d.readable tag key vs then
        some { d' with read := (key, vs) :: d.read }
      else none
    | .get key, .missing =>
      if d.done key then none
      else some { d' with aborted := (d.gone.filter fun u => (u, key) ∈ d.uploads) ++ d.aborted }
    | .part u _ _, .gone | .complete _ u _, .gone | .abort u, .gone =>
      if d.mayBeGone u request then some { d' with gone := u :: d.gone } else none
    | _, .refused => some d'
    | _, _ => none

/-- `vs` are the parts `listing` names, one for each, in order: each sent as that part of
`upload`, with the tag listed. -/
def Parts (d : State K V T) (tag : V → T) (upload : Nat) (listing : List (Nat × T))
    (vs : List V) : Prop :=
  listing.length = vs.length ∧ ∀ q ∈ listing.zip vs, (upload, q.1.1, q.2) ∈ d.sent ∧ tag q.2 = q.1.2

/-- What a read was answered with is what a Complete of its key listed, part by part. -/
def Listed (d : State K V T) (tag : V → T) (key : K) (vs : List V) : Prop :=
  ∃ u listing, (u, key, listing) ∈ d.completions ∧ Parts d tag u listing vs

/-- Every part a listing names was sent under its upload, with the tag listed. -/
def Sent (d : State K V T) (tag : V → T) (upload : Nat) (listing : List (Nat × T)) : Prop :=
  ∀ p ∈ listing, ∃ v, (upload, p.1, v) ∈ d.sent ∧ tag v = p.2

def Sound (tag : V → T) (present : List (K × List V)) (d : State K V T) : Prop :=
  (∀ key vs, (key, vs) ∈ d.read → (key, vs) ∈ present ∨ Listed d tag key vs)
    ∧ ∀ u listing, (u, listing) ∈ d.completed → Sent d tag u listing

omit [DecidableEq K] in
theorem matches_parts {d : State K V T} {tag : V → T} {u : Nat} :
    ∀ {listing : List (Nat × T)} {vs : List V}, d.matches tag u listing vs = true →
      Parts d tag u listing vs
  | [], [], _ => ⟨rfl, by simp⟩
  | (n, t) :: listing, v :: vs, h => by
    simp only [State.matches, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    obtain ⟨hlen, hall⟩ := matches_parts h.2
    refine ⟨by simp [hlen], fun q hq => ?_⟩
    rcases List.mem_cons.mp hq with rfl | hq
    · exact ⟨h.1.1, h.1.2⟩
    · exact hall q hq
  | [], _ :: _, h | _ :: _, [], h => by simp [State.matches] at h

omit [DecidableEq K] [DecidableEq V] in
theorem held_sent {d : State K V T} {tag : V → T} {u : Nat} {listing : List (Nat × T)}
    (h : d.held tag u listing = true) : Sent d tag u listing := by
  intro p hp
  have := List.all_eq_true.mp h p hp
  obtain ⟨⟨u', m, v⟩, hmem, hv⟩ := List.any_eq_true.mp this
  simp only [Bool.and_eq_true, beq_iff_eq] at hv
  obtain ⟨⟨rfl, rfl⟩, ht⟩ := hv
  exact ⟨v, hmem, ht⟩

/-- `d'` keeps every part and Complete `d` sent. -/
def Grows (d d' : State K V T) : Prop :=
  (∀ x ∈ d.sent, x ∈ d'.sent) ∧ ∀ x ∈ d.completions, x ∈ d'.completions

omit [DecidableEq K] [DecidableEq V] [DecidableEq T] in
theorem listed_grows {d d' : State K V T} {tag : V → T} (hg : Grows d d') {key : K} {vs : List V}
    (h : Listed d tag key vs) : Listed d' tag key vs := by
  obtain ⟨u, listing, hc, hf⟩ := h
  exact ⟨u, listing, hg.2 _ hc, hf.1, fun q hq => ⟨hg.1 _ (hf.2 q hq).1, (hf.2 q hq).2⟩⟩

omit [DecidableEq K] [DecidableEq V] [DecidableEq T] in
theorem sent_grows {d d' : State K V T} {tag : V → T} (hg : Grows d d') {u : Nat}
    {listing : List (Nat × T)} (h : Sent d tag u listing) : Sent d' tag u listing :=
  fun p hp => let ⟨v, hv, ht⟩ := h p hp; ⟨v, hg.1 _ hv, ht⟩

theorem sound_receive (tag : V → T) (present : List (K × List V)) (d : State K V T)
    (call : Rpc.Call (Request K V T)) (hd : Sound tag present d) :
    Sound tag present ((server tag present).receive d call) := by
  have hg : Grows d ((server tag present).receive d call) := by
    simp only [server]
    split <;> exact ⟨fun x h => by simp [h], fun x h => by simp [h]⟩
  have hread : ((server tag present).receive d call).read = d.read := by
    simp only [server]; split <;> rfl
  have hcomp : ((server tag present).receive d call).completed = d.completed := by
    simp only [server]; split <;> rfl
  refine ⟨fun key vs h => (hd.1 key vs (hread ▸ h)).imp id (listed_grows hg),
    fun u listing h => sent_grows hg (hd.2 u listing (hcomp ▸ h))⟩

theorem sound_answer (tag : V → T) (present : List (K × List V)) (d : State K V T) (call : Nat)
    (a : Answer V T) (d' : State K V T) (hd : Sound tag present d)
    (h : (server tag present).answer d call a = some d') : Sound tag present d' := by
  obtain ⟨hread, hcomp⟩ := hd
  let drop : State K V T := { d with open_ := d.open_.filter (·.1 != call) }
  have hdrop : Sound tag present drop := ⟨hread, hcomp⟩
  simp only [server, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨⟨_, request⟩, -, h⟩ := h
  split at h
  · split at h
    · cases h
    · cases h; exact ⟨hread, hcomp⟩
  · split at h
    · cases h; exact hdrop
    · cases h
  · next key u listing =>
    split at h
    · next hv =>
      cases h
      refine ⟨hread, fun u' l hmem => ?_⟩
      rcases List.mem_cons.mp hmem with heq | hmem
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
        simp only [State.valid, Bool.and_eq_true] at hv
        exact held_sent hv.1.2
      · exact hcomp u' l hmem
    · cases h
  · split at h
    · cases h; exact ⟨hread, hcomp⟩
    · cases h
  · next key vs =>
    split at h
    · next hr =>
      cases h
      refine ⟨fun k ws hmem => ?_, hcomp⟩
      rcases List.mem_cons.mp hmem with heq | hmem
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
        rcases Bool.or_eq_true .. ▸ hr with hp | hr
        · exact .inl (of_decide_eq_true hp)
        obtain ⟨⟨u, k', listing⟩, hc, hm⟩ := List.any_eq_true.mp hr
        simp only [Bool.and_eq_true, beq_iff_eq] at hm
        obtain ⟨⟨rfl, -⟩, hm⟩ := hm
        exact .inr ⟨u, listing, hc, matches_parts (d := d) hm⟩
      · exact hread k ws hmem
    · cases h
  all_goals
    try split at h
    all_goals first
      | (cases h; done)
      | (cases h; exact ⟨hread, hcomp⟩)

theorem sound_after {σ : Signature} (port : Rpc.Port σ (Request K V T) (Answer V T) Empty)
    (tag : V → T) (present : List (K × List V)) {events : List (Event σ)}
    {d : Rpc.State (State K V T)}
    (h : (Rpc.outside port (server tag present)).after events = some d) :
    Sound tag present d.server :=
  Rpc.server_invariant port (server tag present) (fun _ => True) (Sound tag present)
    ⟨by simp [server], by simp [server]⟩ (fun s c hs _ => sound_receive tag present s c hs)
    (sound_answer tag present) (fun _ e => e.elim) (fun _ _ _ _ => trivial) h

/-- An object a read is answered with was there before the run, or consists exactly of the parts
some Complete of its key listed, in order: each the part sent under that number of that upload,
with the tag listed. In every run the model allows, whatever was lost, retried, sent out of order
or completed twice. -/
theorem read_listed {σ : Signature} (port : Rpc.Port σ (Request K V T) (Answer V T) Empty)
    (tag : V → T) (present : List (K × List V)) {events : List (Event σ)}
    {d : Rpc.State (State K V T)}
    (h : (Rpc.outside port (server tag present)).after events = some d) :
    ∀ key vs, (key, vs) ∈ d.server.read → (key, vs) ∈ present ∨ Listed d.server tag key vs :=
  (sound_after port tag present h).1

/-- A Complete is answered `completed` only for a listing whose every part was sent under its
upload with the tag listed. -/
theorem completed_sent {σ : Signature} (port : Rpc.Port σ (Request K V T) (Answer V T) Empty)
    (tag : V → T) (present : List (K × List V)) {events : List (Event σ)}
    {d : Rpc.State (State K V T)}
    (h : (Rpc.outside port (server tag present)).after events = some d) :
    ∀ u listing, (u, listing) ∈ d.server.completed → Sent d.server tag u listing :=
  (sound_after port tag present h).2

theorem abort_answered (tag : V → T) (present : List (K × List V)) {d d' : State K V T}
    {call id u : Nat} (hopen : d.open_.find? (·.1 == call) = some (id, .abort u))
    (h : (server tag present).answer d call .aborted = some d') : u ∈ d'.aborted := by
  simp only [server, hopen, Option.bind_eq_bind, Option.bind_some] at h
  split at h
  · cases h; exact List.mem_cons_self
  · cases h

/-- What `d'` has that `d` had not, `upload` did not make. -/
def Settled (tag : V → T) (present : List (K × List V)) (upload : Nat) (d d' : State K V T) : Prop :=
  upload ∈ d'.aborted
    ∧ (∀ listing, (upload, listing) ∈ d'.completed → (upload, listing) ∈ d.completed)
    ∧ ∀ key vs, (key, vs) ∈ d'.read → (key, vs) ∈ d.read ∨ (key, vs) ∈ present
      ∨ ∃ v listing, v ≠ upload ∧ (v, key, listing) ∈ d'.completions ∧ Parts d' tag v listing vs

theorem settled_receive (tag : V → T) (present : List (K × List V)) {upload : Nat}
    {d d' : State K V T} (call : Rpc.Call (Request K V T)) (h : Settled tag present upload d d') :
    Settled tag present upload d ((server tag present).receive d' call) := by
  obtain ⟨ha, hc, hr⟩ := h
  simp only [server]
  split <;> refine ⟨ha, hc, fun key vs hm => (hr key vs hm).imp id (Or.imp id ?_)⟩ <;>
    exact fun ⟨v, l, hv, hl, hp⟩ =>
      ⟨v, l, hv, by simp [hl], hp.1, fun q hq => ⟨by simp [(hp.2 q hq).1], (hp.2 q hq).2⟩⟩

theorem settled_answer (tag : V → T) (present : List (K × List V)) {upload : Nat}
    {d d' d'' : State K V T} {call : Nat} {a : Answer V T} (hs : Settled tag present upload d d')
    (h : (server tag present).answer d' call a = some d'') : Settled tag present upload d d'' := by
  obtain ⟨ha, hc, hr⟩ := hs
  simp only [server, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨⟨_, request⟩, -, h⟩ := h
  split at h
  · split at h
    · cases h
    · cases h; exact ⟨ha, hc, hr⟩
  · split at h
    · cases h; exact ⟨ha, hc, hr⟩
    · cases h
  · next key u listing =>
    split at h
    · next hv =>
      cases h
      refine ⟨ha, fun l hm => ?_, hr⟩
      rcases List.mem_cons.mp hm with heq | hm
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
        simp [State.valid, ha] at hv
      · exact hc l hm
    · cases h
  · split at h
    · cases h; exact ⟨List.mem_cons_of_mem _ ha, hc, hr⟩
    · cases h
  · next key vs =>
    split at h
    · next hf =>
      cases h
      refine ⟨ha, hc, fun k ws hm => ?_⟩
      rcases List.mem_cons.mp hm with heq | hm
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
        rcases Bool.or_eq_true .. ▸ hf with hp | hf
        · exact .inr (.inl (of_decide_eq_true hp))
        obtain ⟨⟨u, k', l⟩, hl, ho⟩ := List.any_eq_true.mp hf
        simp only [Bool.and_eq_true, beq_iff_eq] at ho
        obtain ⟨⟨rfl, hv⟩, ho⟩ := ho
        refine .inr (.inr ⟨u, l, fun hu => ?_, hl, matches_parts (d := d') ho⟩)
        subst hu
        simp [State.valid, ha] at hv
      · exact hr k ws hm
    · cases h
  · split at h
    · cases h
    · cases h; exact ⟨List.mem_append_right _ ha, hc, hr⟩
  all_goals
    try split at h
    all_goals first
      | (cases h; done)
      | (cases h; exact ⟨ha, hc, hr⟩)

/-- Once an upload's abort is answered, no Complete of it is answered `completed`, and no object
read for the first time is one it made, whatever was in flight. -/
theorem aborted_makes_nothing {σ : Signature}
    (port : Rpc.Port σ (Request K V T) (Answer V T) Empty) (tag : V → T)
    (present : List (K × List V)) {upload : Nat} {before later : List (Event σ)}
    {d d' : Rpc.State (State K V T)}
    (hd : (Rpc.outside port (server tag present)).after before = some d)
    (habort : upload ∈ d.server.aborted)
    (h : (Rpc.outside port (server tag present)).after (before ++ later) = some d') :
    Settled tag present upload d.server d'.server := by
  let from_ : Outside σ (Rpc.State (State K V T)) :=
    { Rpc.outside port (server tag present) with init := d }
  have hsee : from_.see = (Rpc.outside port (server tag present)).see := by
    funext e event; cases event <;> rfl
  have h' : from_.after later = some d' := by
    rw [Outside.after, hsee]
    simpa [Outside.after, List.foldlM_append, show List.foldlM _ _ before = some d from hd] using h
  refine from_.after_invariant (fun _ => True) (Settled tag present upload d.server ·.server)
    ⟨habort, fun _ hm => hm, fun _ _ hm => .inl hm⟩ (fun e x e' he hallow => ?_)
    (fun e out he _ => ?_) (fun _ _ => trivial) h'
  · rcases Rpc.allow_not_reported (server := server tag present) (port := port)
      (show port.reported x = none from Option.eq_none_iff_forall_ne_some.mpr fun e => e.elim)
      hallow with heq | ⟨_, _, _, hans⟩
    · exact heq ▸ he
    · exact settled_answer tag present he hans
  · simp only [from_, Rpc.outside]
    split
    · exact settled_receive tag present _ he
    · exact he

end Lanes.Multipart
