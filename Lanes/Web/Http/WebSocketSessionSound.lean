/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Web.Http.ReadRequestSound
public import Lanes.Web.Http.WebSocketSession
public import Lanes.Web.Http.WebSocketSound

/-!
What a socket's side of the server (`Lanes.Web.Http.WebSocketSession`) is proved to do, for
every configuration and every event:

- every write but the answer to the head is frames a client reads back, one after another:
  unmasked, none longer than `Session.Config.cap`, every control frame whole and at most 125
  bytes (`Session.stepTyped_writes`), so that `decode` reads each back
  (`WebSocket.decode_encode`); a close's reason is cut to fit (`WebSocket.size_closePayload`);
- what `Conn.receive` sends back is such frames (`Conn.receive_sends`);
- a message the system sends, with room for it, is written whole and in order after what was
  sent before it (`Session.stepTyped_push`, `Session.fragments_carries`), and one with no room
  ends the socket (`Session.stepTyped_push_full`);
- a socket delivers the system at most one message in a step, and none while one is with it, but
  for the answer to that one (`Session.stepTyped_delivers`, `Session.stepTyped_withSystem`);
- what waits to be written is bounded (`Session.stepTyped_outboxBounded`,
  `Session.stepTyped_write_bounded`).
-/

@[expose] public section

namespace Lanes.WebSocket

/-- Bytes that are frames a server may write, back to back: unmasked, and each one a reader
whose limits on a frame and on a message are at least `cap` reads back. -/
inductive Frames (cap : Nat) : ByteArray → Prop
  | empty : Frames cap .empty
  | cons {f : Frame} {rest : ByteArray} : f.mask = none → f.Valid ⟨cap, cap⟩ → Frames cap rest →
    Frames cap (encode f ++ rest)

variable {cap : Nat}

theorem Frames.append {a b : ByteArray} (ha : Frames cap a) (hb : Frames cap b) :
    Frames cap (a ++ b) := by
  induction ha with
  | empty => simpa using hb
  | cons hm hv _ ih => rw [ByteArray.append_assoc]; exact .cons hm hv ih

theorem Frames.single {f : Frame} (hm : f.mask = none) (hv : f.Valid ⟨cap, cap⟩) :
    Frames cap (encode f) := by
  simpa using Frames.cons hm hv .empty

/-- A frame of at most 125 bytes, whole and unmasked, as every control frame the server sends. -/
theorem Frames.small (h125 : 125 ≤ cap) {op : Opcode} {payload : ByteArray}
    (hp : payload.size ≤ 125) : Frames cap (Conn.frameBytes op payload) :=
  Frames.single rfl ⟨by show payload.size ≤ min cap cap; omega,
    by show payload.size < 2 ^ 63; omega, fun _ => ⟨rfl, hp⟩⟩

theorem size_cut (b : ByteArray) : ∀ n, (cut b n).size ≤ n
  | 0 => by simp [cut]
  | n + 1 => by
    unfold cut
    split
    · simp only [ByteArray.size_extract]; omega
    · have := size_cut b n; omega

theorem size_closePayload (code : Nat) (reason : String) : (closePayload code reason).size ≤ 125 := by
  have := size_cut reason.toUTF8 123
  simp only [closePayload, ByteArray.size_append]
  have : (⟨#[(code / 256).toUInt8, (code % 256).toUInt8]⟩ : ByteArray).size = 2 := rfl
  omega

/-! ### What a connection sends back -/

/-- Every byte array `events` sends is frames. -/
def Sends (cap : Nat) (events : List Event) : Prop := ∀ b, Event.send b ∈ events → Frames cap b

theorem Sends.append {a b : List Event} (ha : Sends cap a) (hb : Sends cap b) : Sends cap (a ++ b) :=
  fun x hx => (List.mem_append.1 hx).elim (ha x) (hb x)

theorem Sends.reverse {a : List Event} (ha : Sends cap a) : Sends cap a.reverse :=
  fun x hx => ha x (List.mem_reverse.1 hx)

/-- A control frame `decodeAt` reads holds at most 125 bytes. -/
theorem decodeAt_control {l : Limits} {bytes : ByteArray} {pos : Nat} {masked : Option Bool}
    {sofar : Nat} {f : Frame} {n : Nat} (h : decodeAt l bytes pos masked sofar = .frame f n)
    (hc : f.opcode.control = true) : f.payload.size ≤ 125 := by
  unfold decodeAt at h
  split at h
  · cases h
  · cases h
  · rename_i hd _
    split at h
    · cases h
    · rename_i hsize
      split at h
      · cases h
      · rename_i hok
        simp only [Decoded.frame.injEq] at h
        obtain ⟨rfl, -⟩ := h
        simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, Bool.not_eq_true',
          not_or] at hok hc
        have hl : ¬ (hd.fin = false ∨ hd.length > 125) := fun h => hok.2 ⟨hc, h⟩
        have : (bytes.extract (pos + hd.size) (pos + hd.size + hd.length)).size ≤ hd.length := by
          simp only [ByteArray.size_extract]; omega
        split <;> simp only [size_applyMask] <;> omega

section

variable (h125 : 125 ≤ cap)
include h125

theorem Conn.fail_sends (c : Conn) (code : Nat) : Sends cap (c.fail code).2 := by
  intro b hb
  simp only [Conn.fail, List.mem_cons, Event.send.injEq, reduceCtorEq] at hb
  rcases hb with rfl | h | h
  · exact Frames.small h125 (size_closePayload code "")
  · cases h
  · cases h

theorem Conn.deliver_sends (c : Conn) (isText : Bool) (bytes : ByteArray) :
    Sends cap (c.deliver isText bytes).2 := by
  unfold Conn.deliver
  split
  · split
    · intro b hb; simp at hb
    · exact Conn.fail_sends h125 c _
  · intro b hb; simp at hb

theorem Conn.frame_sends (c : Conn) {f : Frame} (hf : f.opcode.control = true → f.payload.size ≤ 125) :
    Sends cap (c.frame f).2 := by
  have none : ∀ c' : Conn, Sends cap (Prod.snd (c', ([] : List Event))) := fun _ b hb => by simp at hb
  have data : ∀ isText payload, Sends cap
      (if c.fragments.isSome = true then c.fail protocolError
       else if f.fin = true then c.deliver isText payload
       else ({ c with fragments := some (isText, payload) }, [])).2 := by
    intro isText payload
    split
    · exact Conn.fail_sends h125 c _
    · split
      · exact Conn.deliver_sends h125 c _ _
      · exact none _
  unfold Conn.frame
  cases hop : f.opcode
  · dsimp only
    split
    · exact Conn.fail_sends h125 c _
    · split
      · exact Conn.fail_sends h125 _ _
      · split
        · exact Conn.deliver_sends h125 _ _ _
        · exact none _
  · exact data _ _
  · exact data _ _
  · dsimp only
    split
    · exact Conn.fail_sends h125 c _
    · intro b hb
      dsimp only at hb
      split at hb
      · simp at hb
      · simp only [List.cons_append, List.nil_append, List.mem_cons, Event.send.injEq,
          reduceCtorEq] at hb
        rcases hb with rfl | h | h
        · exact Frames.small h125 (hf (by rw [hop]; rfl))
        · cases h
        · cases h
  · intro b hb
    dsimp only at hb
    split at hb
    · simp at hb
    · simp only [List.mem_singleton, Event.send.injEq] at hb
      subst hb
      exact Frames.small h125 (hf (by rw [hop]; rfl))
  · exact none _

theorem Conn.drain_sends : ∀ (c : Conn) (buf : ByteArray) (pos fuel : Nat) (revOut : List Event),
    Sends cap revOut → Sends cap (c.drain buf pos fuel revOut).2
  | c, buf, pos, 0, revOut, h => by simpa [Conn.drain] using h.reverse
  | c, buf, pos, fuel + 1, revOut, h => by
    unfold Conn.drain
    split
    · exact h.reverse
    · split
      · exact h.reverse
      · exact ((Conn.fail_sends h125 c _).reverse.append h).reverse
      · rename_i f size hd
        exact Conn.drain_sends _ buf (pos + size) fuel _
          ((Conn.frame_sends h125 _ (decodeAt_control hd)).reverse.append h)

/-- What a connection sends back, pongs and closes, is frames. -/
theorem Conn.receive_sends (c : Conn) (bytes : ByteArray) : Sends cap (c.receive bytes).2 := by
  unfold Conn.receive
  split
  · intro b hb; simp at hb
  · exact Conn.drain_sends h125 _ _ _ _ _ (fun b hb => by simp at hb)

end

/-! ### What the session writes -/

namespace Session

theorem cap_ge (cfg : Config) : 125 ≤ cfg.cap := by
  simp only [Config.cap]; omega

theorem cap_lt (cfg : Config) : cfg.cap < 2 ^ 63 := by
  simp only [Config.cap]; omega

/-- Bytes that are the message `payload` in frames: its bytes in order, at most `cap` to a frame,
the first with the opcode `op`, the others continuations, only the last final. -/
inductive Carries (cap : Nat) : Opcode → ByteArray → ByteArray → Prop
  | last {op : Opcode} {payload : ByteArray} : payload.size ≤ cap →
    Carries cap op payload (encode { opcode := op, payload })
  | more {op : Opcode} {first rest bytes : ByteArray} : first.size ≤ cap →
    Carries cap .continuation rest bytes →
    Carries cap op (first ++ rest) (encode { fin := false, opcode := op, payload := first } ++ bytes)

theorem Carries.frames {cap : Nat} (hlt : cap < 2 ^ 63) {op : Opcode} {payload bytes : ByteArray}
    (h : Carries cap op payload bytes) (hop : op.control = false) : Frames cap bytes := by
  induction h with
  | @last op payload hs =>
    exact Frames.single rfl ⟨by show payload.size ≤ min cap cap; omega,
      by show payload.size < 2 ^ 63; omega, fun h => by simp_all⟩
  | @more op first _ _ hs _ ih =>
    exact (Frames.single rfl ⟨by show first.size ≤ min cap cap; omega,
      by show first.size < 2 ^ 63; omega, fun h => by simp_all⟩).append (ih rfl)

private theorem fragmentsGo_acc (step : Nat) (hstep : 0 < step) (payload : ByteArray) (pos : Nat)
    (op : Opcode) (acc : ByteArray) :
    fragmentsGo step hstep payload pos op acc = acc ++ fragmentsGo step hstep payload pos op .empty := by
  conv => lhs; rw [fragmentsGo]
  conv => rhs; rw [fragmentsGo]
  split
  · simp
  · dsimp only
    rw [fragmentsGo_acc step hstep payload (pos + step) .continuation (acc ++ _)]
    rw [fragmentsGo_acc step hstep payload (pos + step) .continuation (.empty ++ _)]
    simp [ByteArray.append_assoc]
termination_by payload.size - pos
decreasing_by all_goals omega

private theorem fragmentsGo_carries {cap : Nat} (hcap : 0 < cap) (payload : ByteArray) (pos : Nat)
    (op : Opcode) :
    Carries cap op (payload.extract pos payload.size)
      (fragmentsGo cap hcap payload pos op .empty) := by
  rw [fragmentsGo]
  split
  · rename_i hle
    simp only [ByteArray.empty_append]
    exact .last (by simp only [ByteArray.size_extract]; omega)
  · rename_i hgt
    dsimp only
    rw [fragmentsGo_acc cap hcap payload (pos + cap) .continuation]
    simp only [ByteArray.empty_append]
    have hrest := fragmentsGo_carries hcap payload (pos + cap) .continuation
    have hstep := Carries.more (op := op) (first := payload.extract pos (pos + cap))
      (by simp only [ByteArray.size_extract]; omega) hrest
    rwa [ByteArray.extract_append_extract, Nat.min_eq_left (by omega),
      Nat.max_eq_right (by omega)] at hstep
termination_by payload.size - pos
decreasing_by omega

/-- `fragments` writes the whole message, in order. -/
theorem fragments_carries {cap : Nat} (hcap : 0 < cap) (op : Opcode) (payload : ByteArray) :
    Carries cap op payload (fragments cap op payload) := by
  unfold fragments
  have hm : max 1 cap = cap := by omega
  simp only [hm]
  split
  · exact .last (by omega)
  · have h := fragmentsGo_carries hcap payload 0 op
    rwa [ByteArray.extract_zero_size] at h

/-- A message as `fragments` writes it is frames, each at most `cap` bytes. -/
theorem fragments_frames {cap : Nat} (h125 : 125 ≤ cap) (hlt : cap < 2 ^ 63) (op : Opcode)
    (hop : op.control = false) (payload : ByteArray) : Frames cap (fragments cap op payload) :=
  (fragments_carries (by omega) op payload).frames hlt hop

variable {cfg : Config} {now : Nat}

/-- What is waiting to be written is frames. -/
abbrev Inv (cfg : Config) (s : Session) : Prop := Frames cfg.cap s.outbox

theorem start_inv (head : Http.Request) (r : Http.Response) : Inv cfg (start cfg now head r) := by
  unfold start
  split <;> exact .empty

theorem close_frames (c : Conn) (code : Nat) (reason : String) :
    Frames cfg.cap (c.close code reason).2 :=
  Frames.small (cap_ge cfg) (size_closePayload code reason)

theorem closeWith_inv {s : Session} (h : Inv cfg s) (code : Nat) (reason : String) :
    Inv cfg (closeWith now code reason s) := by
  unfold closeWith
  split
  · exact h.append (close_frames _ _ _)
  · exact h

theorem failWith_inv {s : Session} (h : Inv cfg s) (code : Nat) : Inv cfg (failWith code s) := by
  unfold failWith
  split
  · exact h
  · show Frames _ (_ ++ _)
    split
    · exact h.append (close_frames _ _ _)
    · show Frames _ (_ ++ ByteArray.empty)
      simpa using h

theorem sendMessage_inv {s : Session} (h : Inv cfg s) (m : Message) :
    Inv cfg (sendMessage cfg m s) := by
  unfold sendMessage
  split
  · exact h
  · dsimp only
    split
    · cases m <;> exact h.append (fragments_frames (cap_ge cfg) (cap_lt cfg) _ rfl _)
    · exact failWith_inv Frames.empty _

theorem absorbGo_inv : ∀ {s : Session} {revMsgs : List Message} {events : List Event},
    Inv cfg s → Sends cfg.cap events → Inv cfg (absorbGo cfg s revMsgs events)
  | s, revMsgs, [], h, _ => by
    unfold absorbGo; split <;> exact h
  | s, revMsgs, .message m :: rest, h, he =>
    absorbGo_inv (s := s) (revMsgs := m :: revMsgs) (events := rest) h
      fun b hb => he b (List.mem_cons_of_mem _ hb)
  | s, revMsgs, .send b :: rest, h, he => by
    unfold absorbGo
    split
    · exact absorbGo_inv (s := { s with outbox := s.outbox ++ b }) (revMsgs := revMsgs)
        (events := rest) (h.append (he b List.mem_cons_self))
        fun b' hb' => he b' (List.mem_cons_of_mem _ hb')
    · exact failWith_inv Frames.empty _
  | s, revMsgs, .closed code :: rest, h, he =>
    absorbGo_inv (s := { s with ended := s.ended <|> some code }) (revMsgs := revMsgs)
      (events := rest) h fun b hb => he b (List.mem_cons_of_mem _ hb)

theorem absorb_inv {s : Session} {events : List Event} (h : Inv cfg s) (he : Sends cfg.cap events) :
    Inv cfg (absorb cfg s events) :=
  absorbGo_inv h he

theorem receive_inv {s : Session} (h : Inv cfg s) (bytes : ByteArray) :
    Inv cfg (receive cfg now bytes s) := by
  unfold receive
  split
  · exact h
  · exact absorb_inv h (Conn.receive_sends (cap_ge cfg) _ _)

theorem answered_inv {s : Session} (h : Inv cfg s) (index : Nat) (r : Http.Response) :
    Inv cfg (answered cfg now index r s) := by
  unfold answered
  repeat' split
  all_goals first | exact h | (dsimp only; refine closeWith_inv ?_ _ _; exact h)

theorem pushTyped_inv {s : Session} (h : Inv cfg s) (p : Http.Upgrade.Push) :
    Inv cfg (pushTyped cfg now p s) := by
  cases p with
  | text t => exact sendMessage_inv h (.text t)
  | binary b => exact sendMessage_inv h (.binary b)
  | close code reason =>
    simp only [pushTyped]
    split
    · exact closeWith_inv h _ _
    · exact closeWith_inv h _ _

theorem tick_inv {s : Session} (h : Inv cfg s) : Inv cfg (tick cfg now s) := by
  unfold tick
  repeat' split
  all_goals first
    | exact h
    | exact failWith_inv h _
    | exact h.append (Frames.small (cap_ge cfg) (by simp))

theorem offerTyped_outbox (s : Session) : (offerTyped now s).1.outbox = s.outbox := by
  unfold offerTyped
  repeat' split
  all_goals rfl

/-- `flush` writes only what is waiting, and leaves frames waiting. -/
theorem flush_writes {s : Session} (h : Inv cfg s) :
    Inv cfg (flush s).1 ∧ ∀ b, .write b ∈ (flush s).2 → Frames cfg.cap b := by
  unfold flush
  split
  · exact ⟨h, by simp⟩
  · split
    · refine ⟨.empty, fun b hb => ?_⟩
      split at hb
      · split at hb
        · simp at hb
        · simp only [List.cons_append, List.nil_append, List.mem_cons, Http.Upgrade.Action.write.injEq,
            reduceCtorEq] at hb
          rcases hb with rfl | h' | h'
          · exact h
          · cases h'
          · cases h'
      · simp at hb
    · split
      · refine ⟨.empty, fun b hb => ?_⟩
        simp only [List.mem_singleton, Http.Upgrade.Action.write.injEq] at hb
        subst hb; exact h
      · exact ⟨h, by simp⟩

theorem advanceTyped_writes {s : Session} (h : Inv cfg s) :
    Inv cfg (advanceTyped now s).1 ∧ ∀ b, .write b ∈ (advanceTyped now s).2 → Frames cfg.cap b := by
  have ho : Inv cfg (offerTyped now s).1 := by unfold Inv; rw [offerTyped_outbox]; exact h
  have hoff : ∀ b, Http.Upgrade.Action.write b ∉ (offerTyped now s).2 := by
    intro b hb
    unfold offerTyped at hb
    repeat' split at hb
    all_goals simp at hb
  obtain ⟨h1, h2⟩ := flush_writes ho
  refine ⟨h1, fun b hb => ?_⟩
  simp only [advanceTyped, List.mem_append] at hb
  rcases hb with hb | hb
  · exact absurd hb (hoff b)
  · exact h2 b hb

/-- Every write of the session but the answer to the head is frames a client reads back, and
what waits to be written stays so. -/
theorem stepTyped_writes {s : Session} (h : Inv cfg s) (e : Http.Upgrade.Event) :
    Inv cfg (stepTyped cfg now s e).1
      ∧ ∀ b, .write b ∈ (stepTyped cfg now s e).2 → b = s.hello ∨ Frames cfg.cap b := by
  have lift : ∀ {s' : Session}, Inv cfg s' → Inv cfg (advanceTyped now s').1
      ∧ ∀ b, .write b ∈ (advanceTyped now s').2 → b = s.hello ∨ Frames cfg.cap b :=
    fun h' => ⟨(advanceTyped_writes h').1, fun b hb => .inr ((advanceTyped_writes h').2 b hb)⟩
  cases e with
  | attached rest =>
    simp only [stepTyped]
    split
    · exact ⟨h, by simp⟩
    · have hr : Inv cfg (receive cfg now rest { s with attached := true, heard_ms := now, writing := true }) :=
        receive_inv (s := { s with attached := true, heard_ms := now, writing := true }) h rest
      obtain ⟨h1, h2⟩ := advanceTyped_writes (now := now) hr
      refine ⟨h1, fun b hb => ?_⟩
      simp only [List.mem_cons, Http.Upgrade.Action.write.injEq] at hb
      rcases hb with rfl | hb
      · exact .inl rfl
      · exact .inr (h2 b hb)
  | received bytes => exact lift (receive_inv h bytes)
  | ended => exact lift h
  | broken => exact lift h
  | sent => exact lift h
  | tick => exact lift (tick_inv h)
  | stop => exact lift (closeWith_inv (s := { s with stopping := true }) h _ _)
  | answered index r => exact lift (answered_inv h index r)
  | push p => exact lift (pushTyped_inv h p)

/-! ### What the system sends is written -/

def wrote : Http.Upgrade.Action → Option ByteArray
  | .write b => some b
  | _ => none

theorem offerTyped_wrote (s : Session) :
    (offerTyped now s).2.filterMap wrote = [] ∧ (offerTyped now s).1.ended = s.ended := by
  unfold offerTyped
  repeat' split
  all_goals exact ⟨rfl, rfl⟩

theorem flush_wrote {s : Session} (h : s.ended = none) :
    ((flush s).2.filterMap wrote = [] ∧ (flush s).1.outbox = s.outbox)
      ∨ ((flush s).2.filterMap wrote = [s.outbox] ∧ (flush s).1.outbox = .empty) := by
  unfold flush
  split
  · exact .inl ⟨rfl, rfl⟩
  · split
    · simp_all
    · split
      · exact .inr ⟨rfl, rfl⟩
      · exact .inl ⟨rfl, rfl⟩

/-- A message the system sends on a socket that may still send, with room for it among what
waits, is written after everything sent before it, at once or by a later step: whole and in
order (`fragments_carries`). -/
theorem stepTyped_push {s : Session} (m : Message) (hl : s.live = true)
    (hroom : s.outbox.size + (framed cfg m).size ≤ cfg.outbox_max) :
    ((stepTyped cfg now s (.push m.push)).2.filterMap wrote = []
        ∧ (stepTyped cfg now s (.push m.push)).1.outbox = s.outbox ++ framed cfg m)
      ∨ ((stepTyped cfg now s (.push m.push)).2.filterMap wrote = [s.outbox ++ framed cfg m]
        ∧ (stepTyped cfg now s (.push m.push)).1.outbox = .empty) := by
  have hp : pushTyped cfg now m.push s = { s with outbox := s.outbox ++ framed cfg m } := by
    cases m <;> simp [pushTyped, Message.push, sendMessage, hl, hroom]
  have he : s.ended = none := by
    simp only [live, Bool.and_eq_true, Option.isNone_iff_eq_none] at hl
    exact hl.1
  simp only [stepTyped, advanceTyped, hp, List.filterMap_append]
  obtain ⟨hw, hended⟩ := offerTyped_wrote (now := now) { s with outbox := s.outbox ++ framed cfg m }
  rw [hw, List.nil_append]
  have := flush_wrote (s := (offerTyped now { s with outbox := s.outbox ++ framed cfg m }).1)
    (by rw [hended]; exact he)
  rwa [offerTyped_outbox] at this

/-- A message with no room for it among what waits ends the socket, `1008`. -/
theorem stepTyped_push_full {s : Session} (m : Message) (hl : s.live = true)
    (hfull : cfg.outbox_max < s.outbox.size + (framed cfg m).size) :
    (stepTyped cfg now s (.push m.push)).1.ended = some policyViolation := by
  have he : s.ended = none := by
    simp only [live, Bool.and_eq_true, Option.isNone_iff_eq_none] at hl
    exact hl.1
  have hp : (pushTyped cfg now m.push s).ended = some policyViolation := by
    cases m <;> simp [pushTyped, Message.push, sendMessage, hl, Nat.not_le.mpr hfull, failWith, he]
  simp only [stepTyped, advanceTyped]
  have ho := (offerTyped_wrote (now := now) (pushTyped cfg now m.push s)).2
  generalize (offerTyped now (pushTyped cfg now m.push s)).1 = s' at ho
  rw [hp] at ho
  unfold flush
  repeat' split
  all_goals simp_all

/-- A close the system sends with a code a server may send, on a socket that may still send, is
this side's close: its frame waits to be written and the peer's close is waited for. -/
theorem pushTyped_close {s : Session} {code : Nat} (reason : String) (hv : validCode code = true) :
    pushTyped cfg now (.close code reason) s = closeWith now code reason s := by
  simp [pushTyped, hv]

/-! ### One request with the system at a time -/

/-- A request of the session's is with the system: handed to it and not answered. -/
def withSystem (s : Session) : Bool := s.asked.isSome && s.again.isNone

def isDeliver : Http.Upgrade.Action → Bool
  | .deliver .. => true
  | _ => false

/-- `s'` has the request `s` has with the system, or to hand again. -/
def Keeps (s s' : Session) : Prop := s'.asked = s.asked ∧ s'.again = s.again

theorem closeWith_keeps (s : Session) (code : Nat) (reason : String) :
    Keeps s (closeWith now code reason s) := by
  unfold closeWith; split <;> exact ⟨rfl, rfl⟩

theorem failWith_keeps (s : Session) (code : Nat) : Keeps s (failWith code s) := by
  unfold failWith; split <;> exact ⟨rfl, rfl⟩

theorem sendMessage_keeps (s : Session) (m : Message) : Keeps s (sendMessage cfg m s) := by
  unfold sendMessage
  split
  · exact ⟨rfl, rfl⟩
  · dsimp only
    split
    · exact ⟨rfl, rfl⟩
    · exact failWith_keeps { s with outbox := .empty } _

theorem absorbGo_keeps : ∀ (s : Session) (revMsgs : List Message) (events : List Event),
    Keeps s (absorbGo cfg s revMsgs events)
  | _, _, [] => by unfold absorbGo; split <;> exact ⟨rfl, rfl⟩
  | s, revMsgs, .message m :: rest => absorbGo_keeps s (m :: revMsgs) rest
  | s, revMsgs, .send b :: rest => by
    unfold absorbGo
    split
    · exact absorbGo_keeps { s with outbox := s.outbox ++ b } revMsgs rest
    · exact failWith_keeps { s with outbox := .empty } _
  | s, revMsgs, .closed code :: rest =>
    absorbGo_keeps { s with ended := s.ended <|> some code } revMsgs rest

theorem absorb_keeps (s : Session) (events : List Event) : Keeps s (absorb cfg s events) :=
  absorbGo_keeps s [] events

theorem receive_keeps (s : Session) (bytes : ByteArray) : Keeps s (receive cfg now bytes s) := by
  unfold receive
  split
  · exact ⟨rfl, rfl⟩
  · exact absorb_keeps _ _

theorem tick_keeps (s : Session) : Keeps s (tick cfg now s) := by
  unfold tick
  repeat' split
  all_goals first | exact ⟨rfl, rfl⟩ | exact failWith_keeps _ _

theorem pushTyped_keeps (s : Session) (p : Http.Upgrade.Push) : Keeps s (pushTyped cfg now p s) := by
  cases p with
  | text t => exact sendMessage_keeps _ (.text t)
  | binary b => exact sendMessage_keeps _ (.binary b)
  | close code reason =>
    simp only [pushTyped]
    split
    · exact closeWith_keeps _ _ _
    · exact closeWith_keeps _ _ _

theorem offerTyped_delivers (s : Session) : ((offerTyped now s).2.filter isDeliver).length ≤ 1 := by
  unfold offerTyped
  repeat' split
  all_goals simp [List.filter, isDeliver]

/-- While a request is with the system, nothing more is handed to it. -/
theorem offerTyped_withSystem {s : Session} (h : s.withSystem = true) : (offerTyped now s).2 = [] := by
  simp only [withSystem, Bool.and_eq_true, Option.isSome_iff_exists, Option.isNone_iff_eq_none] at h
  obtain ⟨⟨a, ha⟩, hg⟩ := h
  simp [offerTyped, ha, hg]

theorem flush_delivers (s : Session) : (flush s).2.filter isDeliver = [] := by
  unfold flush
  repeat' split
  all_goals simp [isDeliver]

theorem advanceTyped_delivers (s : Session) :
    (advanceTyped now s).2.filter isDeliver = (offerTyped now s).2.filter isDeliver := by
  simp only [advanceTyped, List.filter_append, flush_delivers, List.append_nil]

theorem Keeps.withSystem {s s' : Session} (h : Keeps s s') : s'.withSystem = s.withSystem := by
  simp [Session.withSystem, h.1, h.2]

/-- A socket hands the system at most one request in a step. -/
theorem stepTyped_delivers (s : Session) (e : Http.Upgrade.Event) :
    ((stepTyped cfg now s e).2.filter isDeliver).length ≤ 1 := by
  cases e <;> simp only [stepTyped]
  case attached rest =>
    split
    · simp
    · simp only [List.filter_cons, isDeliver, Bool.false_eq_true, ite_false]
      rw [advanceTyped_delivers]; exact offerTyped_delivers _
  all_goals (rw [advanceTyped_delivers]; exact offerTyped_delivers _)

/-- While a request of the socket's is with the system, the socket hands it nothing more, but
on the system's answer to that request. -/
theorem stepTyped_withSystem {s : Session} (h : s.withSystem = true) (e : Http.Upgrade.Event)
    (he : ∀ k r, e = .answered k r → (s.asked.map (·.1)) ≠ some k) :
    (stepTyped cfg now s e).2.filter isDeliver = [] := by
  have go : ∀ s', Keeps s s' → (advanceTyped now s').2.filter isDeliver = [] := fun s' hk => by
    rw [advanceTyped_delivers, offerTyped_withSystem (hk.withSystem ▸ h)]; rfl
  cases e with
  | attached rest =>
    simp only [stepTyped]
    split
    · rfl
    · simp only [List.filter_cons, isDeliver, Bool.false_eq_true, ite_false]
      exact go _ (receive_keeps { s with attached := true, heard_ms := now, writing := true } _)
  | received bytes => exact go _ (receive_keeps _ _)
  | ended => exact go _ ⟨rfl, rfl⟩
  | broken => exact go _ ⟨rfl, rfl⟩
  | sent => exact go _ ⟨rfl, rfl⟩
  | tick => exact go _ (tick_keeps _)
  | stop => exact go _ (closeWith_keeps { s with stopping := true } _ _)
  | push p => exact go _ (pushTyped_keeps _ _)
  | answered index r =>
    apply go
    have hne := he index r rfl
    unfold answered
    split
    · rename_i k ask hs
      have : (k != index || s.again.isSome) = true := by
        simp only [hs, Option.map_some, ne_eq, Option.some.injEq] at hne
        simp [hne]
      simp only [this, ite_true]
      exact ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩

/-! ### Outbound buffer bounds -/

/-- The bytes waiting in `s.outbox` never exceed `cfg.outbox_max` while the socket is live, and
never exceed `cfg.outbox_max + 127` (at most one RFC 6455 close frame beyond `outbox_max`) in any
state. -/
def OutboxBounded (cfg : Config) (s : Session) : Prop :=
  (s.live = true → s.outbox.size ≤ cfg.outbox_max) ∧ s.outbox.size ≤ cfg.outbox_max + 127

private theorem size_frameBytes_small (op : Opcode) {payload : ByteArray} (hp : payload.size ≤ 125) :
    (Conn.frameBytes op payload).size = 2 + payload.size := by
  have hp' : payload.data.size ≤ 125 := hp
  simp only [Conn.frameBytes, encode, ByteArray.size_append]
  simp only [header, lengthBytes, Option.isSome_none, Option.map_none,
    Option.getD_none, List.append_nil, ByteArray.size, List.size_toArray, List.length_cons,
    hp', ↓reduceIte, List.length_nil]

private theorem size_close_frame (c : Conn) (code : Nat) (reason : String) :
    (c.close code reason).2.size ≤ 127 := by
  simp only [Conn.close]
  have hp := size_closePayload code reason
  rw [size_frameBytes_small .close hp]
  omega

private theorem size_ping_frame : (Conn.frameBytes .ping .empty).size = 2 := by
  rw [size_frameBytes_small .ping (by simp)]
  rfl

theorem start_outboxBounded (cfg : Config) (now : Nat) (head : Http.Request) (r : Http.Response) :
    OutboxBounded cfg (start cfg now head r) := by
  unfold start
  split <;> exact ⟨fun _ => by simp, by simp⟩

private theorem closeWith_outboxBounded {cfg : Config} {s : Session} (h : OutboxBounded cfg s)
    (now code : Nat) (reason : String) : OutboxBounded cfg (closeWith now code reason s) := by
  unfold closeWith
  split
  · next hlive =>
    refine ⟨fun hlive' => by simp [live] at hlive', ?_⟩
    simp only [ByteArray.size_append]
    have h1 := h.1 hlive
    have h2 := size_close_frame s.conn code reason
    omega
  · exact h

private theorem failWith_outboxBounded {cfg : Config} {s : Session} (h : OutboxBounded cfg s)
    (code : Nat) : OutboxBounded cfg (failWith code s) := by
  unfold failWith
  split
  · exact h
  · refine ⟨fun hlive' => by simp [live] at hlive', ?_⟩
    split
    · next hlive =>
      simp only [ByteArray.size_append]
      have h1 := h.1 hlive
      have h2 := size_close_frame s.conn code ""
      omega
    · simp only [ByteArray.size_append, ByteArray.size_empty, Nat.add_zero]
      exact h.2

private theorem sendMessage_outboxBounded {cfg : Config} {s : Session} (h : OutboxBounded cfg s)
    (m : Message) : OutboxBounded cfg (sendMessage cfg m s) := by
  unfold sendMessage
  split
  · exact h
  · dsimp only
    split
    · next hfit =>
      refine ⟨fun _ => ?_, ?_⟩
      · simp only [ByteArray.size_append]; exact hfit
      · simp only [ByteArray.size_append]; omega
    · exact failWith_outboxBounded ⟨fun _ => by simp, by simp⟩ _

private theorem absorbGo_outboxBounded {cfg : Config} :
    ∀ (events : List Event) (s : Session) (rev : List Message),
      OutboxBounded cfg s → OutboxBounded cfg (absorbGo cfg s rev events)
  | [], s, rev, h => by
    unfold absorbGo
    split
    · exact h
    · exact h
  | .message m :: rest, s, rev, h => absorbGo_outboxBounded rest s (m :: rev) h
  | .send bytes :: rest, s, rev, h => by
    unfold absorbGo
    split
    · next hfit =>
      exact absorbGo_outboxBounded rest { s with outbox := s.outbox ++ bytes } rev
        ⟨fun _ => by simp only [ByteArray.size_append]; exact hfit,
         by simp only [ByteArray.size_append]; omega⟩
    · exact failWith_outboxBounded ⟨fun _ => by simp, by simp⟩ _
  | .closed code :: rest, s, rev, h => by
    apply absorbGo_outboxBounded rest { s with ended := s.ended <|> some code } rev
    exact ⟨fun hlive => by cases s.ended <;> simp [live] at hlive, h.2⟩

private theorem receive_outboxBounded {cfg : Config} {s : Session} (h : OutboxBounded cfg s)
    (now : Nat) (bytes : ByteArray) : OutboxBounded cfg (receive cfg now bytes s) := by
  unfold receive
  split
  · exact h
  · exact absorbGo_outboxBounded _ _ _ h

private theorem answered_outboxBounded {cfg : Config} {s : Session} (h : OutboxBounded cfg s)
    (now index : Nat) (r : Http.Response) : OutboxBounded cfg (answered cfg now index r s) := by
  unfold answered
  split
  · dsimp only
    split
    · exact h
    · split
      · exact h
      · split
        · exact h
        · split
          · exact h
          · exact closeWith_outboxBounded (s := { s with asked := none, inbox := [] }) h now _ ""
  · exact h

private theorem pushTyped_outboxBounded {cfg : Config} {s : Session} (h : OutboxBounded cfg s)
    (now : Nat) (p : Http.Upgrade.Push) : OutboxBounded cfg (pushTyped cfg now p s) := by
  cases p with
  | text t => exact sendMessage_outboxBounded h (.text t)
  | binary b => exact sendMessage_outboxBounded h (.binary b)
  | close code reason =>
    simp only [pushTyped]
    split
    · exact closeWith_outboxBounded h now _ _
    · exact closeWith_outboxBounded h now _ _

private theorem tick_outboxBounded {cfg : Config} {s : Session} (h : OutboxBounded cfg s)
    (now : Nat) : OutboxBounded cfg (tick cfg now s) := by
  unfold tick
  split
  · exact h
  · split
    · exact ⟨fun hlive => by simp [live] at hlive, h.2⟩
    · split
      · exact failWith_outboxBounded h _
      · split
        · next hcond =>
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
          refine ⟨fun _ => ?_, ?_⟩
          · simp only [ByteArray.size_append, size_ping_frame]; exact hcond.2
          · simp only [ByteArray.size_append, size_ping_frame]; omega
        · exact h

private theorem offerTyped_outboxBounded {cfg : Config} {s : Session} (h : OutboxBounded cfg s)
    (now : Nat) : OutboxBounded cfg (offerTyped now s).1 ∧
      ∀ bs, Http.Upgrade.Action.write bs ∉ (offerTyped now s).2 := by
  unfold offerTyped
  repeat' split
  all_goals exact ⟨h, by simp⟩

private theorem flush_outboxBounded {cfg : Config} {s : Session} (h : OutboxBounded cfg s) :
    OutboxBounded cfg (flush s).1 ∧
      ∀ bs, Http.Upgrade.Action.write bs ∈ (flush s).2 → bs.size ≤ cfg.outbox_max + 127 := by
  unfold flush
  split
  · exact ⟨h, by simp⟩
  · split
    · refine ⟨⟨fun _ => by simp, by simp⟩, fun bs hbs => ?_⟩
      split at hbs
      · split at hbs
        · simp at hbs
        · simp only [List.mem_append, List.mem_singleton, Http.Upgrade.Action.write.injEq,
            reduceCtorEq, or_false] at hbs
          subst hbs; exact h.2
      · simp at hbs
    · split
      · refine ⟨⟨fun _ => by simp, by simp⟩, fun bs hbs => ?_⟩
        simp only [List.mem_singleton, Http.Upgrade.Action.write.injEq] at hbs
        subst hbs; exact h.2
      · exact ⟨h, by simp⟩

private theorem advanceTyped_outboxBounded {cfg : Config} {s : Session} (h : OutboxBounded cfg s)
    (now : Nat) : OutboxBounded cfg (advanceTyped now s).1 ∧
      ∀ bs, Http.Upgrade.Action.write bs ∈ (advanceTyped now s).2 → bs.size ≤ cfg.outbox_max + 127 := by
  unfold advanceTyped
  have ho := offerTyped_outboxBounded h now
  have hf := flush_outboxBounded ho.1
  refine ⟨hf.1, fun bs hbs => ?_⟩
  rcases List.mem_append.mp hbs with ha | hb
  · exact absurd ha (ho.2 bs)
  · exact hf.2 bs hb

/-- **WebSocket outbound buffer bound.** Every session step preserves `OutboxBounded`: at most
`cfg.outbox_max` bytes while live, and at most `cfg.outbox_max + 127` bytes in any state. -/
theorem stepTyped_outboxBounded (cfg : Config) {s : Session} (h : OutboxBounded cfg s)
    (now : Nat) (e : Http.Upgrade.Event) : OutboxBounded cfg (stepTyped cfg now s e).1 := by
  cases e with
  | attached rest =>
    simp only [stepTyped]
    by_cases hskip : (s.attached || s.shut) = true
    · simp [hskip, h]
    · simp only [hskip, Bool.false_eq_true, ↓reduceIte]
      exact (advanceTyped_outboxBounded (receive_outboxBounded
        (s := { s with attached := true, writing := true, heard_ms := now }) h now rest) now).1
  | received bytes => exact (advanceTyped_outboxBounded (receive_outboxBounded h now bytes) now).1
  | ended =>
    exact (advanceTyped_outboxBounded (s := { s with ended := s.ended <|> some 1006 })
      ⟨fun hlive => by cases s.ended <;> simp [live] at hlive, h.2⟩ now).1
  | broken =>
    exact (advanceTyped_outboxBounded (s := { s with ended := s.ended <|> some 1006 })
      ⟨fun hlive => by cases s.ended <;> simp [live] at hlive, h.2⟩ now).1
  | sent => exact (advanceTyped_outboxBounded (s := { s with writing := false }) h now).1
  | tick => exact (advanceTyped_outboxBounded (tick_outboxBounded h now) now).1
  | stop =>
    exact (advanceTyped_outboxBounded (closeWith_outboxBounded (s := { s with stopping := true }) h now goingAway "") now).1
  | answered index r => exact (advanceTyped_outboxBounded (answered_outboxBounded h now index r) now).1
  | push p => exact (advanceTyped_outboxBounded (pushTyped_outboxBounded h now p) now).1

/-- Every write action emitted after the `101` handshake carries at most `cfg.outbox_max + 127`
bytes. -/
theorem stepTyped_write_bounded (cfg : Config) {s : Session} (h : OutboxBounded cfg s)
    (now : Nat) (e : Http.Upgrade.Event) {bs : ByteArray}
    (hw : Http.Upgrade.Action.write bs ∈ (stepTyped cfg now s e).2) :
    (e matches .attached _ ∧ bs = s.hello) ∨ bs.size ≤ cfg.outbox_max + 127 := by
  cases e with
  | attached rest =>
    simp only [stepTyped] at hw
    by_cases hskip : (s.attached || s.shut) = true
    · simp [hskip] at hw
    · simp only [hskip, Bool.false_eq_true, ↓reduceIte] at hw
      rcases List.mem_cons.mp hw with h1 | h2
      · left; exact ⟨rfl, Http.Upgrade.Action.write.inj h1⟩
      · right
        exact (advanceTyped_outboxBounded (receive_outboxBounded
          (s := { s with attached := true, writing := true, heard_ms := now }) h now rest) now).2 bs h2
  | received bytes => right; exact (advanceTyped_outboxBounded (receive_outboxBounded h now bytes) now).2 bs hw
  | ended =>
    right
    exact (advanceTyped_outboxBounded (s := { s with ended := s.ended <|> some 1006 })
      ⟨fun hlive => by cases s.ended <;> simp [live] at hlive, h.2⟩ now).2 bs hw
  | broken =>
    right
    exact (advanceTyped_outboxBounded (s := { s with ended := s.ended <|> some 1006 })
      ⟨fun hlive => by cases s.ended <;> simp [live] at hlive, h.2⟩ now).2 bs hw
  | sent =>
    right
    exact (advanceTyped_outboxBounded (s := { s with writing := false }) h now).2 bs hw
  | tick => right; exact (advanceTyped_outboxBounded (tick_outboxBounded h now) now).2 bs hw
  | stop =>
    right
    exact (advanceTyped_outboxBounded (closeWith_outboxBounded (s := { s with stopping := true }) h now goingAway "") now).2 bs hw
  | answered index r => right; exact (advanceTyped_outboxBounded (answered_outboxBounded h now index r) now).2 bs hw
  | push p => right; exact (advanceTyped_outboxBounded (pushTyped_outboxBounded h now p) now).2 bs hw

end Session

end Lanes.WebSocket
