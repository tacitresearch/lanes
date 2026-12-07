/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Lib.Net.Channel
import all Lanes.Lib.Net.Channel

/-! Proofs of a connection's reading and ending on a loop (`Lanes/Lib/Net/Channel.lean`). -/

@[expose] public section

namespace Lanes.Channel

/-- A short read of a session shows nothing about the socket. -/
theorem drained_tls (hungUp : Bool) (asked got : Nat) : drained true hungUp asked got = false := rfl

/-- A read shows the socket empty only when it is in the clear, its peer has not hung up, and it
gave fewer bytes than were asked. -/
theorem drained_iff {tls hungUp : Bool} {asked got : Nat} :
    drained tls hungUp asked got = true ↔ tls = false ∧ hungUp = false ∧ got < asked := by
  simp [drained, and_assoc]

/-- Bytes are handed on only as the session decrypted them. -/
theorem next_give {d : Decrypted α} {b : α} : next d = .give b ↔ d = .bytes b := by
  cases d <;> simp [next]

/-- A failed session is never read further, nor taken for the peer's end. -/
theorem next_failed {d : Decrypted α} : next d = .broken ↔ d = .failed := by
  cases d <;> simp [next]

/-- The socket is read into the session only when the session has nothing to give. -/
theorem next_socket {d : Decrypted α} : next d = .socket ↔ d = .needs := by
  cases d <;> simp [next]

/-- An empty read is the peer's end only when the peer said it closes. -/
theorem of_empty (closed : Bool) :
    Decrypted.of .empty closed = if closed then .closed else .needs := by
  cases closed <;> rfl

/-! ## Reading -/

/-- What a reading keeps at every step. -/
def Reading.Sound (r : Reading) : Prop :=
  r.NoStall ∧ r.Bounded ∧ r.Counted

theorem Reading.sound_start (tls : Bool) : ({ tls } : Reading).Sound := by
  simp [Reading.Sound, Reading.NoStall, Reading.Bounded, Reading.Counted, record, socketRead]

/-- A read over TLS gives what the session decrypted, or reads the socket into it when it has
nothing to give. -/
theorem Reading.sound_read (r : Reading) (want : Nat) (h : r.Sound) :
    (r.step (.read want)).Sound := by
  obtain ⟨tls, socket, held, plain, readable, given, sent⟩ := r
  obtain ⟨stall, ⟨hb, bb⟩, counted, clear⟩ := h
  simp only [Reading.Sound, Reading.NoStall, Reading.Bounded, Reading.Counted, record,
    socketRead] at *
  cases readable
  · exact ⟨stall, ⟨hb, bb⟩, counted, clear⟩
  by_cases w : want = 0
  · simpa [Reading.step, w] using ⟨⟨hb, bb⟩, counted, clear⟩
  cases tls
  · obtain ⟨p0, h0⟩ := clear rfl
    by_cases k : min want socket = 0
    · simp [Reading.step, w, k]
      omega
    · simp [Reading.step, w, k, drained]
      omega
  · by_cases hp : 0 < min want plain
    · simp [Reading.step, w, hp, Reading.decrypt, next, drained]
      omega
    · have p0 : plain = 0 := by omega
      by_cases k : min 4 socket = 0
      · simp [Reading.step, w, hp, k, Reading.decrypt, next, socketRead]
        omega
      · simp [Reading.step, w, hp, k, Reading.decrypt, next, Reading.feed, record, socketRead]
        omega

theorem Reading.sound_step (r : Reading) (event : ReadEvent) (h : r.Sound) :
    (r.step event).Sound := by
  cases event with
  | read want => exact r.sound_read want h
  | arrive n =>
    obtain ⟨_, bounded, counted, clear⟩ := h
    exact ⟨fun hr => by simp [Reading.step] at hr, bounded, by simp [Reading.step]; omega, clear⟩

/-- Every reading a connection reaches keeps its bytes counted, its session bounded, and no
bytes waiting while it waits for the loop. -/
theorem Reading.sound_run (tls : Bool) (events : List ReadEvent) :
    (events.foldl Reading.step { tls }).Sound := by
  suffices ∀ r : Reading, r.Sound → (events.foldl Reading.step r).Sound from
    this _ (sound_start tls)
  induction events with
  | nil => exact fun _ h => h
  | cons e es ih => exact fun r h => ih _ (r.sound_step e h)

/-- A socket that ends while its session needs bytes is broken, not its peer's end. -/
theorem classify_ended : classify .ended = .broken := rfl

/-- The session is asked again only once it took bytes of the socket. -/
theorem classify_retry_iff (fed : Fed) : classify fed = .retry ↔ fed = .taken := by
  cases fed <;> simp [classify]

/-! ## Ending -/

/-- A closing connection with nothing unsent says the session's end before anything else, over
TLS. -/
theorem settle_farewell (ended lingering : Bool) :
    settle true false ended true false lingering = .farewell := rfl

/-- In the clear, a connection never writes a session's end. -/
theorem settle_clear (closing unsent ended farewell lingering : Bool) :
    settle closing unsent ended false farewell lingering ≠ .farewell := by
  cases closing <;> cases unsent <;> cases ended <;> cases lingering <;> simp [settle]

/-- A connection leaves or lingers only once the socket took all it wrote and, over TLS, after
the session's end. -/
theorem settle_ready {closing unsent ended tls farewell lingering : Bool}
    (h : settle closing unsent ended tls farewell lingering = .leave
      ∨ settle closing unsent ended tls farewell lingering = .linger) :
    closing = true ∧ unsent = false ∧ (tls = true → farewell = true) := by
  cases closing <;> cases unsent <;> cases ended <;> cases tls <;> cases farewell <;>
    cases lingering <;> simp [settle] at h ⊢

/-- What an ending keeps at every step. -/
def Ending.Sound (e : Ending) : Prop :=
  e.Clean ∧ e.OneFarewell ∧ e.OneShut ∧ e.Counted
    ∧ (e.farewell = true → e.closing = true)
    ∧ (e.lingering = true → e.closing = true ∧ e.unsent = 0 ∧ (e.tls = true → e.farewell = true))

theorem Ending.sound_start (tls : Bool) : ({ tls } : Ending).Sound := by
  cases tls <;> simp [Ending.Sound, Ending.Clean, Ending.OneFarewell, Ending.OneShut, Ending.Counted]

private theorem Ending.sound_settled (e : Ending) (h : e.Sound) : e.settled.Sound := by
  obtain ⟨clean, ⟨f1, f2, f3⟩, ⟨s1, s2⟩, ⟨c1, c2⟩, fc, lr⟩ := h
  simp only [Ending.Clean] at clean
  unfold Ending.settled Ending.decide Ending.ready Ending.put
  cases hc : e.closing <;> cases ht : e.tls <;> cases hf : e.farewell <;> cases he : e.ended <;>
    cases hl : e.lingering <;> cases hb : e.broken <;>
    simp_all [settle, Ending.Sound, Ending.Clean, Ending.OneFarewell, Ending.OneShut,
      Ending.Counted] <;>
    by_cases hu : e.unsent = 0 <;> (try simp_all) <;> omega

theorem Ending.sound_step (e : Ending) (event : EndEvent) (h : e.Sound) : (e.step event).Sound := by
  unfold Ending.step
  by_cases closed : e.closed = true
  · simp [closed, h]
  simp only [closed, Bool.false_eq_true, ↓reduceIte]
  cases event with
  | settle => exact e.sound_settled h
  | _ =>
    obtain ⟨clean, ⟨f1, f2, f3⟩, ⟨s1, s2⟩, ⟨c1, c2⟩, fc, lr⟩ := h
    simp only [Ending.Sound, Ending.Clean, Ending.OneFarewell, Ending.OneShut, Ending.Counted,
      Ending.put, Ending.ready] at *
    (repeat' split) <;> (try simp_all) <;> first | omega | (cases ht : e.tls <;> simp_all <;> omega)

/-- Every ending a connection reaches closed its socket, and shut it, only once the connection
was over and the socket took all that was written, the session's own bytes among it, but what a
broken socket dropped; over TLS after the session's end, written once; and shut it once. -/
theorem Ending.sound_run (tls : Bool) (events : List EndEvent) :
    (events.foldl Ending.step { tls }).Sound := by
  suffices ∀ e : Ending, e.Sound → (events.foldl Ending.step e).Sound from
    this _ (sound_start tls)
  induction events with
  | nil => exact fun _ h => h
  | cons ev es ih => exact fun e h => ih _ (e.sound_step ev h)

end Lanes.Channel
