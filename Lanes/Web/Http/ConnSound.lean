/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Web.Http.Conn
public import Lanes.Web.Http.ReadRequestSound

/-!
What a connection of the HTTP server does (`Lanes.Web.Http.Conn`), for every configuration and every
sequence of events:

- responses are written in the order the requests were read, each once: the numbers of the
  writes of a run are `written, written + 1, …` (`Conn.run_writes`), and requests are handed on
  in increasing order, each number once (`Conn.run_submits`);
- every request handed on is one the strict reader reads in the connection's bytes
  (`Conn.step_submit_read`), and an answer to a request not waiting is ignored
  (`Conn.answer_ignored`);
- every request handed on, whole or the head of one that streams or switches protocols, has only
  headers whose names are tokens (`Conn.run_handed`), so none is read as a piece or a pull
  (`Stream.msg?_of_tokens`), which the server's own are (`Stream.msg?_piece`, `Stream.msg?_pull`);
- what it remembers of the request it is reading stays true of its bytes (`Conn.Remembers`,
  `Conn.run_remembers`); at the head it looks no further at them exactly when the head is not
  whole, and at a chunked body exactly when the request is not (`Conn.look_more_iff`); where it
  looks no further the strict reader needs more of the request, which neither streams nor
  switches protocols, and the connection waits as `waitMore` has it wait (`Conn.look_more`,
  `Conn.look_rest`);
- the buffer never holds more than `message_max` bytes (`Conn.run_buffer`), and no more than
  `inflight_max` requests are in flight (`Conn.run_slots`);
- a closed connection does nothing more and stays closed (`Conn.step_closed`); one that has
  stopped reading takes no more bytes and does not read again (`Conn.step_notReading`,
  `Conn.step_reading`); at a deadline it stops reading (`Conn.step_tick`); the loop is asked to
  read only an open connection that reads, or that watches a streamed response at the front for
  the client to leave, for at least one byte (`Conn.wantsInput_room`, `Conn.wantsInput_watching`),
  and a client that leaves ends a stream of events (`Conn.step_ended_events`);
- once the server stops or the client leaves, a stream that opens later ends at once, one of
  events with its last chunk, one of bytes cut short (`Conn.step_stop_ending`, `Conn.step_ending`,
  `Conn.step_responded_ending_events`, `Conn.step_responded_ending_bytes`);
- what it writes for a response, `HEAD` aside, is read back by the client's reader as that
  response (`Conn.read_encode`), with the date it was given unless the response has its own
  (`Conn.sendable_date`);
- a refusal it makes itself is noted with its status (`Conn.take_refused`, `Conn.expire_refused`),
  and once it has stopped reading what it noted stays, so it notes at most one
  (`Conn.step_refused`);
- no more connections are taken than the bound (`Conn.Count.admit_le`).
-/

@[expose] public section

namespace Lanes.Http.Conn

def Action.wrote : Action → Option Nat
  | .write seq _ => some seq
  | _ => none

def Action.submitted : Action → Option Nat
  | .submit seq _ | .begin seq _ => some seq
  | _ => none

variable {cfg : Config} {now : Nat}

/-! Pieces that change little -/

/-- `c'` holds the bytes, the requests in flight and the flags of `c`. -/
def Frame (c c' : Conn) : Prop :=
  c'.buffer = c.buffer ∧ c'.pos = c.pos ∧ c'.slots = c.slots ∧ c'.written = c.written
    ∧ c'.reading = c.reading ∧ c'.closed = c.closed

theorem waitBody_frame (c : Conn) (expects : Bool) (need : Nat) :
    Frame c (waitBody now c expects need).1 := by
  simp only [waitBody, settle]
  repeat' split
  all_goals simp_all [Frame]

theorem waitBody_actions (c : Conn) (expects : Bool) (need : Nat) :
    ∀ a ∈ (waitBody now c expects need).2, ∃ s b, a = .interim s b := by
  simp only [waitBody]
  repeat' split
  all_goals simp

/-- Looking changes only what is remembered. -/
theorem look_eq (c : Conn) : ∃ seen, (look cfg c).1 = { c with seen } := by
  unfold look
  split
  · exact ⟨_, rfl⟩
  · split
    · exact ⟨_, rfl⟩
    · exact ⟨c.seen, rfl⟩

theorem flushSlots_spec : ∀ (n : Nat) (slots : List Slot),
    n ≤ (flushSlots n slots).2.1
      ∧ (flushSlots n slots).1.filterMap Action.wrote = List.range' n ((flushSlots n slots).2.1 - n)
      ∧ (flushSlots n slots).2.1 + (flushSlots n slots).2.2.length = n + slots.length
      ∧ (flushSlots n slots).2.2.length ≤ slots.length
      ∧ ∀ a ∈ (flushSlots n slots).1, ∃ s b, a = .write s b
  | n, [] => by simp [flushSlots]
  | n, .asked _ _ :: rest => by simp [flushSlots]
  | n, .opened .. :: rest => by simp [flushSlots]
  | n, .stream _ :: rest => by simp [flushSlots]
  | n, .upgrading _ :: rest => by simp [flushSlots]
  | n, .switched .. :: rest => by simp [flushSlots]
  | n, .ready bytes :: rest => by
    obtain ⟨h1, h2, h3, h4, h5⟩ := flushSlots_spec (n + 1) rest
    rcases e : flushSlots (n + 1) rest with ⟨actions, m, left⟩
    rw [e] at h1 h2 h3 h4 h5
    simp only at h1 h2 h3 h4 h5
    simp only [flushSlots, e, List.length_cons]
    refine ⟨by omega, ?_, by omega, by omega, ?_⟩
    · rw [show m - n = (m - (n + 1)) + 1 by omega, List.range'_succ]
      simp [Action.wrote, h2]
    · intro a ha
      simp only [List.mem_cons] at ha
      rcases ha with rfl | ha
      · exact ⟨n, bytes, rfl⟩
      · exact h5 a ha

/-! A property of the parts of `step`, carried through them -/

section Carried

variable (P : Conn → Conn → List Action → Prop)
  (trans : ∀ {a b c xs ys}, P a b xs → P b c ys → P a c (xs ++ ys))

include trans in
theorem take_of
    (hseen : ∀ c seen, P c { c with seen } [])
    (hbody : ∀ c expects need, P c (waitBody now c expects need).1 (waitBody now c expects need).2)
    (hstay : ∀ c, P c c [])
    (hsettle : ∀ c stage, P c (settle now c stage) [])
    (hrefuse : ∀ c why, c.closed = false → c.reading = true → c.slots.length < cfg.inflight_max →
      Request.read cfg.limits c.buffer c.pos = .refuse why →
      P c { c with reading := false, slots := c.slots ++ [.ready (refusal why c.date)]
                   refused := some why.status } [])
    (hdone : ∀ c incoming stop, c.closed = false → c.reading = true →
      c.slots.length < cfg.inflight_max →
      Request.read cfg.limits c.buffer c.pos = .done incoming stop →
      P c { c with pos := stop, need := 0, seen := .head {}
                   slots := c.slots ++ [.asked incoming.headOnly incoming.close]
                   reading := !incoming.close, continued := false, stage := .idle, since_ms := now }
        [.submit (next c) incoming.request])
    (hbegin : ∀ c head start, c.closed = false → c.reading = true →
      c.slots.length < cfg.inflight_max → streamHead? cfg c = some (head, start) →
      P c (begin now c head start) [.begin (next c) (head.incoming .empty).request])
    (hupgrade : ∀ c head start, c.closed = false → c.reading = true →
      c.slots.length < cfg.inflight_max → upgradeHead? cfg c = some (head, start) →
      P c (beginUpgrade now c head start) [.begin (next c) (head.incoming .empty).request]) :
    ∀ fuel c, P c (take cfg now fuel c).1 (take cfg now fuel c).2
  | 0, c => hstay c
  | fuel + 1, c => by
    simp only [take]
    by_cases hc : (c.closed || !c.reading || c.inflow.isSome) = true
    · simp only [hc, ↓reduceIte]
      exact hstay c
    · simp only [hc, Bool.false_eq_true, ↓reduceIte]
      have hc1 : c.closed = false := by cases h : c.closed <;> simp_all
      have hc2 : c.reading = true := by cases h : c.reading <;> simp_all
      by_cases hf : cfg.inflight_max ≤ c.slots.length
      · simp only [hf, ↓reduceIte]
        exact hsettle c .full
      · simp only [hf, ↓reduceIte]
        by_cases hn : c.buffer.size - c.pos < c.need
        · simp only [hn, ↓reduceIte]
          exact hbody c _ _
        · simp only [hn, ↓reduceIte]
          have hl : c.slots.length < cfg.inflight_max := by omega
          obtain ⟨seen, e⟩ := look_eq (cfg := cfg) c
          rcases hlook : look cfg c with ⟨c', more⟩
          rw [hlook] at e
          dsimp only at e
          have hc1 : c'.closed = false := by rw [e]; exact hc1
          have hc2 : c'.reading = true := by rw [e]; exact hc2
          have hl : c'.slots.length < cfg.inflight_max := by rw [e]; exact hl
          refine trans (xs := []) (b := c') (by rw [e]; exact hseen c seen) ?_
          dsimp only
          split
          · unfold rest
            split
            · exact hsettle c' _
            · exact hbody c' _ _
          · split
            · rename_i head start hs
              exact hupgrade c' head start hc1 hc2 hl hs
            · split
              · rename_i head start hs
                exact trans (hbegin c' head start hc1 hc2 hl hs)
                  (take_of hseen hbody hstay hsettle hrefuse hdone hbegin hupgrade fuel _)
              · split
                · unfold waitMore
                  split
                  · split
                    · exact hbody c' _ _
                    · exact trans (xs := []) (hseen c' _) (hbody _ _ _)
                  · exact hsettle c' _
                · rename_i why h
                  exact hrefuse c' why hc1 hc2 hl h
                · rename_i incoming stop h
                  exact trans (hdone c' incoming stop hc1 hc2 hl h)
                    (take_of hseen hbody hstay hsettle hrefuse hdone hbegin hupgrade fuel _)

include trans in
theorem drain_of
    (hflush : ∀ c, P c (flush now c).1 (flush now c).2)
    (hstream : ∀ c, P c (flushStream cfg now c).1 (flushStream cfg now c).2)
    (hswitch : ∀ c, P c (flushSwitch c).1 (flushSwitch c).2) (c : Conn) :
    P c (drain cfg now c).1 (drain cfg now c).2 := by
  have h1 := hflush c
  rcases e1 : flush now c with ⟨c1, a1⟩
  rw [e1] at h1
  have h2 := hstream c1
  rcases e2 : flushStream cfg now c1 with ⟨c2, a2⟩
  rw [e2] at h2
  have h3 := hflush c2
  rcases e3 : flush now c2 with ⟨c3, a3⟩
  rw [e3] at h3
  have h4 := hswitch c3
  rcases e4 : flushSwitch c3 with ⟨c4, a4⟩
  rw [e4] at h4
  simp only [drain, e1, e2, e3, e4]
  exact trans (trans (trans h1 h2) h3) h4

include trans in
theorem advance_of
    (htake : ∀ fuel c, P c (take cfg now fuel c).1 (take cfg now fuel c).2)
    (hflush : ∀ c, P c (flush now c).1 (flush now c).2)
    (hstream : ∀ c, P c (flushStream cfg now c).1 (flushStream cfg now c).2)
    (hswitch : ∀ c, P c (flushSwitch c).1 (flushSwitch c).2)
    (hpump : ∀ c, P c (pump cfg now c).1 (pump cfg now c).2)
    (hfinish : ∀ c, P c (finish c).1 (finish c).2) (c : Conn) :
    P c (advance cfg now c).1 (advance cfg now c).2 := by
  have h1 := drain_of P trans hflush hstream hswitch c
  rcases e1 : drain cfg now c with ⟨c1, a1⟩
  rw [e1] at h1
  have h2 := htake (cfg.inflight_max + 1) c1
  rcases e2 : take cfg now (cfg.inflight_max + 1) c1 with ⟨c2, a2⟩
  rw [e2] at h2
  have h3 := hpump c2
  rcases e3 : pump cfg now c2 with ⟨c3, a3⟩
  rw [e3] at h3
  have h4 := drain_of P trans hflush hstream hswitch c3
  rcases e4 : drain cfg now c3 with ⟨c4, a4⟩
  rw [e4] at h4
  have h5 := hfinish c4
  rcases e5 : finish c4 with ⟨c5, a5⟩
  rw [e5] at h5
  simp only [advance, e1, e2, e3, e4, e5]
  exact trans (trans (trans (trans h1 h2) h3) h4) h5

include trans in
theorem step_of
    (hadvance : ∀ c, P c (advance cfg now c).1 (advance cfg now c).2)
    (hstay : ∀ c, P c c [])
    (hreceive : ∀ c bytes, c.closed = false → c.reading = true → bytes.size ≤ room cfg c →
      P c (receive cfg bytes c) [])
    (hanswer : ∀ c seq r, P c (answer seq r c) [])
    (hexpire : ∀ c, P c (expire cfg now c) [])
    (hquiet : ∀ c, P c (quiet c) c.abortInflow)
    (hclose : ∀ c, P c { c with closed := true } (c.abortInflow ++ [.close]))
    (hrespond : ∀ c seq r, P c (respond seq r c) [])
    (htook : ∀ c seq index r, P c (took cfg now seq index r c) [])
    (hpulled : ∀ c seq index r, P c (pulled cfg now seq index r c) [])
    (hsent : ∀ c, P c { c with unsent := false } []) (c : Conn) (e : Event) :
    P c (step cfg now c e).1 (step cfg now c e).2 := by
  unfold step
  by_cases hc : c.closed = true
  · simp only [hc, ↓reduceIte]
    exact hstay c
  · simp only [hc, Bool.false_eq_true, ↓reduceIte]
    have hc : c.closed = false := by simpa using hc
    cases e with
    | received bytes =>
      dsimp only
      by_cases hr : c.reading = true
      · by_cases hroom : room cfg c < bytes.size
        · simpa [hr, hroom, hc] using hclose c
        · have := trans (hreceive c bytes hc hr (by omega)) (hadvance _)
          simpa [hr, hroom, hc] using this
      · simp only [Bool.not_eq_true] at hr
        simpa [hr, hc] using hstay c
    | ended => simpa [hc] using trans (hquiet c) (hadvance _)
    | broken => simpa [hc] using hclose c
    | answered seq r => simpa [hc] using trans (hanswer c seq r) (hadvance _)
    | responded seq r => simpa [hc] using trans (hrespond c seq r) (hadvance _)
    | took seq index r => simpa [hc] using trans (htook c seq index r) (hadvance _)
    | pulled seq index r => simpa [hc] using trans (hpulled c seq index r) (hadvance _)
    | sent => simpa [hc] using trans (hsent c) (hadvance _)
    | tick => simpa [hc] using trans (hexpire c) (hadvance _)
    | stop => simpa [hc] using trans (hquiet c) (hadvance _)

include trans in
theorem run_of (hstay : ∀ c, P c c [])
    (hstep : ∀ now c e, P c (step cfg now c e).1 (step cfg now c e).2) :
    ∀ (c : Conn) (events : List (Nat × Event)), P c (run cfg c events).1 (run cfg c events).2
  | c, [] => hstay c
  | c, (now, e) :: rest => by
    have h1 := hstep now c e
    rcases e1 : step cfg now c e with ⟨c1, a1⟩
    rw [e1] at h1
    have h2 := run_of hstay hstep c1 rest
    rcases e2 : run cfg c1 rest with ⟨c2, a2⟩
    rw [e2] at h2
    simp only [run, e1, e2]
    exact trans h1 h2

end Carried

/-! Pieces of `step`, one at a time -/

theorem settle_frame (now : Nat) (c : Conn) (stage : Stage) : Frame c (settle now c stage) := by
  unfold settle
  split <;> simp [Frame]

theorem flush_eq (now : Nat) (c : Conn) :
    (flush now c).1.written = (flushSlots c.written c.slots).2.1
      ∧ (flush now c).1.slots = (flushSlots c.written c.slots).2.2
      ∧ (flush now c).2 = (flushSlots c.written c.slots).1
      ∧ (flush now c).1.buffer = c.buffer ∧ (flush now c).1.pos = c.pos
      ∧ (flush now c).1.reading = c.reading ∧ (flush now c).1.closed = c.closed := by
  unfold flush
  rcases flushSlots c.written c.slots with ⟨a, m, l⟩
  simp

theorem finish_eq (c : Conn) :
    ((finish c).1 = { c with closed := true } ∧ (finish c).2 = [.close])
      ∨ ((finish c).1 = c ∧ (finish c).2 = []) := by
  unfold finish
  split
  · exact .inl ⟨rfl, rfl⟩
  · exact .inr ⟨rfl, rfl⟩

theorem answer_eq (seq : Nat) (r : Response) (c : Conn) :
    ∃ slots, answer seq r c = { c with slots } ∧ slots.length = c.slots.length := by
  unfold answer
  split
  · split
    · exact ⟨_, rfl, by simp⟩
    all_goals exact ⟨c.slots, rfl, rfl⟩
  · exact ⟨c.slots, rfl, rfl⟩

theorem expire_eq (now : Nat) (c : Conn) :
    expire cfg now c = c ∨ expire cfg now c = { c with reading := false }
      ∨ (c.slots.length < cfg.inflight_max
        ∧ expire cfg now c
          = { c with reading := false, slots := c.slots ++ [.ready (timeout c.date)], refused := some 408 })
        := by
  unfold expire
  split
  · split
    · split
      · exact .inr (.inl rfl)
      · rename_i h
        refine .inr (.inr ⟨?_, rfl⟩)
        simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at h
        omega
    · exact .inl rfl
  · exact .inl rfl

/-- `c'` holds the bytes and the requests in flight of `c`, numbered alike, and reads only if
`c` does. -/
def Calm (c c' : Conn) : Prop :=
  c'.buffer = c.buffer ∧ c'.pos = c.pos ∧ c'.written = c.written
    ∧ c'.slots.length = c.slots.length ∧ (c'.reading = true → c.reading = true)

theorem respond_calm (seq : Nat) (r : Response) (c : Conn) : Calm c (respond seq r c) := by
  unfold respond
  split
  · split <;> simp [Calm]
  · simp [Calm]

theorem pulled_calm (now seq index : Nat) (r : Response) (c : Conn) :
    Calm c (pulled cfg now seq index r c) := by
  unfold pulled
  split
  · split
    · split
      · simp [Calm]
      · simp [Calm]
    · simp [Calm]
  · simp [Calm]

theorem took_calm (now seq index : Nat) (r : Response) (c : Conn) :
    Calm c (took cfg now seq index r c) := by
  unfold took
  repeat' split
  all_goals simp_all [Calm, settle]
  all_goals split <;> simp_all

theorem quiet_calm (c : Conn) : Calm c (quiet c) := by
  simp [Calm, quiet]

theorem sent_calm (c : Conn) : Calm c { c with unsent := false } := by
  simp [Calm]

/-- Where a piece ends is within the bytes. -/
theorem next_stop {bytes : ByteArray} {taken room : Nat} :
    ∀ {fuel pos : Nat} {framing : Inflow.Framing} {data : ByteArray} {stop : Nat}
      {framing' : Inflow.Framing} {last : Bool},
      Inflow.next cfg bytes pos taken room framing fuel = .piece data stop framing' last →
      stop ≤ bytes.size
  | 0, pos, framing, data, stop, framing', last, h => by
    cases framing <;> simp [Inflow.next] at h
  | fuel + 1, pos, framing, data, stop, framing', last, h => by
    cases framing with
    | length left =>
      simp only [Inflow.next] at h
      split at h
      · cases h
      · cases h; omega
    | data left =>
      simp only [Inflow.next] at h
      split at h
      · cases h
      · cases h; omega
    | size =>
      simp only [Inflow.next] at h
      split at h
      · cases h
      · cases h
      · split at h
        · exact next_stop h
        · split at h
          · cases h
          · exact next_stop h
    | crlf =>
      simp only [Inflow.next] at h
      split at h
      · cases h
      · cases h
      · exact next_stop h
    | last =>
      simp only [Inflow.next] at h
      split at h
      · cases h
      · cases h
      · rename_i q hq
        cases h
        exact (crlf_bound hq).2

theorem gather_stop {bytes : ByteArray} :
    ∀ {fuel pos taken : Nat} {framing : Inflow.Framing} {acc data : ByteArray} {stop : Nat}
      {framing' : Inflow.Framing} {last : Bool}, pos ≤ bytes.size →
      Inflow.gather cfg bytes fuel pos taken framing acc = .piece data stop framing' last →
      stop ≤ bytes.size
  | 0, pos, taken, framing, acc, data, stop, framing', last, hp, h => by
    simp only [Inflow.gather] at h
    split at h
    · cases h
    · cases h; exact hp
  | fuel + 1, pos, taken, framing, acc, data, stop, framing', last, hp, h => by
    simp only [Inflow.gather] at h
    split at h
    · split at h
      · cases h
      · cases h; exact hp
    · split at h
      · cases h
      · cases h; exact hp
    · rename_i d s f l hn
      have hs := next_stop hn
      split at h
      · cases h; exact hs
      · exact gather_stop hs h

/-- What `pump` does: the bytes, the number written and the requests in flight stay, the next
request may start later in the buffer but within it, reading only stops, and it writes
`100 Continue` and hands on pieces, nothing else. -/
theorem pump_frame (now : Nat) (c : Conn) :
    (pump cfg now c).1.buffer = c.buffer ∧ (pump cfg now c).1.written = c.written
      ∧ (pump cfg now c).1.slots.length = c.slots.length
      ∧ ((pump cfg now c).1.reading = true → c.reading = true)
      ∧ (c.pos ≤ c.buffer.size → (pump cfg now c).1.pos ≤ c.buffer.size)
      ∧ ∀ a ∈ (pump cfg now c).2, a.wrote = none ∧ a.submitted = none
        ∧ ∀ s r, a ≠ .submit s r := by
  unfold pump
  split
  · simp
  · rename_i f hf
    split
    · simp
    · split
      · simp
      · split
        · split <;> simp [Action.wrote, Action.submitted]
        · dsimp only
          generalize hg : Inflow.gather cfg c.buffer (max 1 cfg.piece_max) c.pos f.taken f.framing .empty = g
          cases g with
          | more =>
            refine ⟨rfl, rfl, rfl, id, id, ?_⟩
            intro a ha
            split at ha <;> simp_all [Action.wrote, Action.submitted]
          | refuse why =>
            exact ⟨rfl, rfl, by simp, by simp, id, by simp⟩
          | piece data stop framing last =>
            simp only [settle]
            refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
            all_goals (try split) <;> simp_all
            all_goals first
              | exact fun hp => gather_stop hp hg
              | simp [Action.wrote, Action.submitted]

/-- What `flushStream` does: the bytes stay, reading only stops, nothing is handed on, and
either nothing is written and the requests in flight stay, or the streamed response at the
front ends and is written. -/
theorem flushStream_frame (now : Nat) (c : Conn) :
    (flushStream cfg now c).1.buffer = c.buffer ∧ (flushStream cfg now c).1.pos = c.pos
      ∧ ((flushStream cfg now c).1.reading = true → c.reading = true)
      ∧ (∀ a ∈ (flushStream cfg now c).2, a.submitted = none ∧ ∀ s r, a ≠ .submit s r)
      ∧ (((flushStream cfg now c).1.written = c.written
            ∧ (flushStream cfg now c).1.slots.length = c.slots.length
            ∧ ∀ a ∈ (flushStream cfg now c).2, a.wrote = none)
        ∨ ((flushStream cfg now c).1.written = c.written + 1
            ∧ (flushStream cfg now c).1.slots.length + 1 = c.slots.length
            ∧ (flushStream cfg now c).2.filterMap Action.wrote = [c.written])) := by
  unfold flushStream
  split
  · simp
  · split
    · rename_i o rest hs
      dsimp only
      cases hst : o.state
      all_goals cases hp : o.pending.isEmpty
      all_goals simp only [hst, ite_true, ite_false, Bool.false_eq_true]
      all_goals (repeat' split) <;> simp_all [Action.wrote, Action.submitted]
      all_goals simp [Action.wrote, List.filterMap]
    · simp

/-- The request that streams is begun: the head is handed on, the next request starts after it. -/
theorem streamHead?_some {c : Conn} {head : Request.Head} {start : Nat}
    (h : streamHead? cfg c = some (head, start)) : c.pos + 4 ≤ start ∧ start ≤ c.buffer.size := by
  unfold streamHead? at h
  split at h
  · cases h
  · split at h
    · rename_i head' start' hr
      split at h
      · cases h
        have := Request.readHead_done hr
        exact ⟨this.1, this.2.2.1⟩
      · cases h
    · cases h

/-- The request that may switch protocols is handed on: the next request starts after it. -/
theorem upgradeHead?_some {c : Conn} {head : Request.Head} {start : Nat}
    (h : upgradeHead? cfg c = some (head, start)) : start ≤ c.buffer.size := by
  unfold upgradeHead? at h
  split at h
  · cases h
  · split at h
    · rename_i head' start' hr
      split at h
      · cases h
        exact (Request.readHead_done hr).2.2.1
      · cases h
    · cases h

/-- What `flushSwitch` does: it may close the connection, and nothing else changes; it writes
nothing and hands nothing on. -/
theorem flushSwitch_frame (c : Conn) :
    (flushSwitch c).1.buffer = c.buffer ∧ (flushSwitch c).1.pos = c.pos
      ∧ (flushSwitch c).1.slots = c.slots ∧ (flushSwitch c).1.written = c.written
      ∧ (flushSwitch c).1.reading = c.reading
      ∧ ∀ a ∈ (flushSwitch c).2, a.wrote = none ∧ a.submitted = none ∧ ∀ s r, a ≠ .submit s r := by
  unfold flushSwitch
  split
  · simp
  · split <;> simp [Action.wrote, Action.submitted]

/-- The connection is handed over only once every earlier response is written, and then does
nothing more. -/
theorem flushSwitch_switch {c : Conn} {seq : Nat} {head : Request} {r : Response} {rest : ByteArray}
    (h : Action.switch seq head r rest ∈ (flushSwitch c).2) :
    seq = c.written ∧ (flushSwitch c).1.closed = true
      ∧ ∃ slots, c.slots = .switched head r :: slots := by
  unfold flushSwitch at h ⊢
  split at h
  · cases h
  · rename_i hc
    split at h
    · rename_i head' r' slots hs
      simp only [List.mem_singleton, Action.switch.injEq] at h
      obtain ⟨rfl, rfl, rfl, -⟩ := h
      simp [hs, hc]
    · cases h

/-- An answer of `101` to a request that may switch protocols switches it; any other is written,
and the connection closes after it. -/
theorem respond_upgrading {seq : Nat} {c : Conn} {head : Request} (hw : c.written ≤ seq)
    (h : c.slots[seq - c.written]? = some (.upgrading head)) (r : Response) :
    (respond seq r c).slots = c.slots.set (seq - c.written)
      (if r.status == 101 then .switched head r else .ready (encode false true r c.date)) := by
  simp [respond, hw, h]

/-! Responses in order, each once -/

/-- The writes of `actions` are of the requests numbered from `c.written` to `c'.written`, in
order, each once. -/
def Writes (c c' : Conn) (actions : List Action) : Prop :=
  c.written ≤ c'.written
    ∧ actions.filterMap Action.wrote = List.range' c.written (c'.written - c.written)

theorem Writes.trans {a b c : Conn} {xs ys : List Action} (h₁ : Writes a b xs)
    (h₂ : Writes b c ys) : Writes a c (xs ++ ys) := by
  obtain ⟨l₁, e₁⟩ := h₁
  obtain ⟨l₂, e₂⟩ := h₂
  refine ⟨by omega, ?_⟩
  rw [List.filterMap_append, e₁, e₂]
  have := List.range'_append (s := a.written) (m := b.written - a.written)
    (n := c.written - b.written) (step := 1)
  rw [Nat.one_mul, show a.written + (b.written - a.written) = b.written by omega,
    show b.written - a.written + (c.written - b.written) = c.written - a.written by omega] at this
  exact this

theorem Writes.none {c c' : Conn} {actions : List Action} (hw : c'.written = c.written)
    (ha : ∀ a ∈ actions, a.wrote = none) : Writes c c' actions := by
  refine ⟨by omega, ?_⟩
  rw [hw, Nat.sub_self, List.range'_zero, List.filterMap_eq_nil_iff]
  exact ha

theorem Writes.calm {c c' : Conn} (h : Calm c c') : Writes c c' [] :=
  Writes.none h.2.2.1 (by simp)

theorem step_writes (now : Nat) (c : Conn) (e : Event) :
    Writes c (step cfg now c e).1 (step cfg now c e).2 := by
  refine step_of Writes Writes.trans (fun c => advance_of Writes Writes.trans
      (take_of Writes Writes.trans ?seen ?body ?stay ?settle ?refuse ?done ?begin ?upgrade) ?flush ?stream ?switch ?pump
      ?finish c)
    ?stay ?receive ?answer ?expire ?quiet ?close ?respond ?took ?pulled ?sent c e
  case begin => exact fun c _ _ _ _ _ _ => Writes.none rfl (by simp [Action.wrote])
  case upgrade => exact fun c _ _ _ _ _ _ => Writes.none rfl (by simp [Action.wrote])
  case switch =>
    intro c
    obtain ⟨-, -, -, hw, -, ha⟩ := flushSwitch_frame c
    exact Writes.none hw fun a h => (ha a h).1
  case stream =>
    intro c
    obtain ⟨-, -, -, -, h⟩ := flushStream_frame (cfg := cfg) now c
    rcases h with ⟨hw, -, ha⟩ | ⟨hw, -, ha⟩
    · exact Writes.none hw ha
    · refine ⟨by omega, ?_⟩
      rw [ha, hw, show c.written + 1 - c.written = 1 by omega]
      rfl
  case pump =>
    intro c
    obtain ⟨-, hw, -, -, -, ha⟩ := pump_frame (cfg := cfg) now c
    exact Writes.none hw fun a h => (ha a h).1
  case respond => exact fun c seq r => Writes.calm (respond_calm seq r c)
  case took => exact fun c seq index r => Writes.calm (took_calm now seq index r c)
  case pulled => exact fun c seq index r => Writes.calm (pulled_calm now seq index r c)
  case sent => exact fun c => Writes.calm (sent_calm c)
  case seen => exact fun c _ => Writes.none rfl (by simp)
  case body =>
    intro c expects need
    refine Writes.none (waitBody_frame c expects need).2.2.2.1 fun a ha => ?_
    obtain ⟨s, b, rfl⟩ := waitBody_actions c expects need a ha
    rfl
  case stay => exact fun c => Writes.none rfl (by simp)
  case settle => exact fun c stage => Writes.none (settle_frame now c stage).2.2.2.1 (by simp)
  case refuse => exact fun c _ _ _ _ _ => Writes.none rfl (by simp)
  case done => exact fun c _ _ _ _ _ _ => Writes.none rfl (by simp [Action.wrote])
  case flush =>
    intro c
    obtain ⟨hw, -, ha, -⟩ := flush_eq now c
    obtain ⟨h₁, h₂, -⟩ := flushSlots_spec c.written c.slots
    exact ⟨hw ▸ h₁, by rw [ha, hw]; exact h₂⟩
  case finish =>
    intro c
    rcases finish_eq c with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> rw [h₁, h₂] <;> exact Writes.none rfl (by simp [Action.wrote])
  case receive => exact fun c _ _ _ _ => Writes.none rfl (by simp)
  case answer =>
    intro c seq r
    obtain ⟨slots, h, -⟩ := answer_eq seq r c
    rw [h]
    exact Writes.none rfl (by simp)
  case expire =>
    intro c
    rcases expire_eq now c with h | h | ⟨-, h⟩ <;> rw [h] <;> exact Writes.none rfl (by simp)
  case quiet =>
    intro c
    refine Writes.none rfl fun a ha => ?_
    unfold abortInflow at ha
    cases hi : c.inflow <;> simp [hi] at ha
    · subst ha; rfl
  case close =>
    intro c
    refine Writes.none rfl fun a ha => ?_
    simp only [List.mem_append, List.mem_singleton] at ha
    rcases ha with ha | rfl
    · unfold abortInflow at ha
      cases hi : c.inflow <;> simp [hi] at ha
      · subst ha; rfl
    · rfl

/-- Responses go out in the order the requests were read, each once: the writes of any run are
of the requests numbered `written`, `written + 1`, …, with none left out and none twice. -/
theorem run_writes (c : Conn) (events : List (Nat × Event)) :
    c.written ≤ (run cfg c events).1.written
      ∧ (run cfg c events).2.filterMap Action.wrote
        = List.range' c.written ((run cfg c events).1.written - c.written) :=
  run_of Writes Writes.trans (fun c => Writes.none rfl (by simp)) step_writes c events

/-! Requests handed on in order, each number once -/

/-- The requests `actions` hand on are numbered from `c.next` to below `c'.next`, in increasing
order. -/
def Submits (c c' : Conn) (actions : List Action) : Prop :=
  c.next ≤ c'.next ∧ (actions.filterMap Action.submitted).Pairwise (· < ·)
    ∧ ∀ s ∈ actions.filterMap Action.submitted, c.next ≤ s ∧ s < c'.next

theorem Submits.trans {a b c : Conn} {xs ys : List Action} (h₁ : Submits a b xs)
    (h₂ : Submits b c ys) : Submits a c (xs ++ ys) := by
  obtain ⟨l₁, p₁, r₁⟩ := h₁
  obtain ⟨l₂, p₂, r₂⟩ := h₂
  refine ⟨by omega, ?_, ?_⟩
  · rw [List.filterMap_append, List.pairwise_append]
    refine ⟨p₁, p₂, fun x hx y hy => ?_⟩
    have := (r₁ x hx).2
    have := (r₂ y hy).1
    omega
  · intro s hs
    rw [List.filterMap_append, List.mem_append] at hs
    rcases hs with hs | hs
    · have := r₁ s hs
      omega
    · have := r₂ s hs
      omega

theorem Submits.none {c c' : Conn} {actions : List Action} (hn : c.next ≤ c'.next)
    (ha : ∀ a ∈ actions, a.submitted = none) : Submits c c' actions := by
  unfold Submits
  rw [show actions.filterMap Action.submitted = [] from List.filterMap_eq_nil_iff.2 ha]
  exact ⟨hn, by simp, by simp⟩

theorem Submits.calm {c c' : Conn} (h : Calm c c') : Submits c c' [] :=
  Submits.none (by simp [next, h.2.2.1, h.2.2.2.1]) (by simp)

theorem step_submits (now : Nat) (c : Conn) (e : Event) :
    Submits c (step cfg now c e).1 (step cfg now c e).2 := by
  refine step_of Submits Submits.trans (fun c => advance_of Submits Submits.trans
      (take_of Submits Submits.trans ?seen ?body ?stay ?settle ?refuse ?done ?begin ?upgrade) ?flush ?stream ?switch ?pump
      ?finish c)
    ?stay ?receive ?answer ?expire ?quiet ?close ?respond ?took ?pulled ?sent c e
  case begin =>
    intro c _ _ _ _ _ _
    refine ⟨by simp only [next, begin, List.length_append]; omega, by simp [Action.submitted], ?_⟩
    simp [Action.submitted, next, begin]
  case upgrade =>
    intro c _ _ _ _ _ _
    refine ⟨by simp only [next, beginUpgrade, List.length_append]; omega, by simp [Action.submitted], ?_⟩
    simp [Action.submitted, next, beginUpgrade]
  case switch =>
    intro c
    obtain ⟨-, -, hs, hw, -, ha⟩ := flushSwitch_frame c
    exact Submits.none (by simp [next, hs, hw]) fun a h => (ha a h).2.1
  case stream =>
    intro c
    obtain ⟨-, -, -, hs, h⟩ := flushStream_frame (cfg := cfg) now c
    refine Submits.none ?_ fun a ha => (hs a ha).1
    rcases h with ⟨hw, hl, -⟩ | ⟨hw, hl, -⟩ <;> simp only [next] <;> omega
  case pump =>
    intro c
    obtain ⟨-, hw, hl, -, -, ha⟩ := pump_frame (cfg := cfg) now c
    exact Submits.none (by simp [next, hw, hl]) fun a h => (ha a h).2.1
  case respond => exact fun c seq r => Submits.calm (respond_calm seq r c)
  case took => exact fun c seq index r => Submits.calm (took_calm now seq index r c)
  case pulled => exact fun c seq index r => Submits.calm (pulled_calm now seq index r c)
  case sent => exact fun c => Submits.calm (sent_calm c)
  case seen => exact fun c _ => Submits.none (Nat.le_refl _) (by simp)
  case body =>
    intro c expects need
    obtain ⟨-, -, hs, hw, -⟩ := waitBody_frame (now := now) c expects need
    refine Submits.none (by simp [next, hs, hw]) fun a ha => ?_
    obtain ⟨s, b, rfl⟩ := waitBody_actions c expects need a ha
    rfl
  case stay => exact fun c => Submits.none (Nat.le_refl _) (by simp)
  case settle =>
    intro c stage
    obtain ⟨-, -, hs, hw, -⟩ := settle_frame now c stage
    exact Submits.none (by simp [next, hs, hw]) (by simp)
  case refuse =>
    exact fun c _ _ _ _ _ => Submits.none (by simp only [next, List.length_append]; omega) (by simp)
  case done =>
    intro c _ _ _ _ _ _
    refine ⟨by simp only [next, List.length_append]; omega, by simp [Action.submitted], ?_⟩
    simp [Action.submitted, next]
  case flush =>
    intro c
    obtain ⟨hw, hs, ha, -⟩ := flush_eq now c
    obtain ⟨-, -, h₃, -, h₅⟩ := flushSlots_spec c.written c.slots
    refine Submits.none (by simp only [next, hw, hs]; omega) fun a h => ?_
    rw [ha] at h
    obtain ⟨s, b, rfl⟩ := h₅ a h
    rfl
  case finish =>
    intro c
    rcases finish_eq c with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> rw [h₁, h₂] <;>
      exact Submits.none (Nat.le_refl _) (by simp [Action.submitted])
  case receive => exact fun c _ _ _ _ => Submits.none (Nat.le_refl _) (by simp)
  case answer =>
    intro c seq r
    obtain ⟨slots, h, hl⟩ := answer_eq seq r c
    rw [h]
    exact Submits.none (by simp [next, hl]) (by simp)
  case expire =>
    intro c
    rcases expire_eq now c with h | h | ⟨-, h⟩ <;> rw [h] <;>
      exact Submits.none (by simp [next]) (by simp)
  case quiet =>
    intro c
    refine Submits.none (by simp [next, quiet]) fun a ha => ?_
    unfold abortInflow at ha
    cases hi : c.inflow <;> simp [hi] at ha
    · subst ha; rfl
  case close =>
    intro c
    refine Submits.none (Nat.le_refl _) fun a ha => ?_
    simp only [List.mem_append, List.mem_singleton] at ha
    rcases ha with ha | rfl
    · unfold abortInflow at ha
      cases hi : c.inflow <;> simp [hi] at ha
      · subst ha; rfl
    · rfl

/-- Requests are handed on in increasing order, so each number once, all from `next` on. -/
theorem run_submits (c : Conn) (events : List (Nat × Event)) :
    ((run cfg c events).2.filterMap Action.submitted).Pairwise (· < ·)
      ∧ ∀ s ∈ (run cfg c events).2.filterMap Action.submitted,
        c.next ≤ s ∧ s < (run cfg c events).1.next :=
  (run_of Submits Submits.trans (fun c => Submits.none (Nat.le_refl _) (by simp)) step_submits
    c events).2

/-! Bounds -/

/-- A part of `step` keeps `I`. -/
abbrev Keeps (I : Conn → Prop) (c c' : Conn) (_ : List Action) : Prop := I c → I c'

theorem Keeps.trans {I : Conn → Prop} {a b c : Conn} {xs ys : List Action}
    (h₁ : Keeps I a b xs) (h₂ : Keeps I b c ys) : Keeps I a c (xs ++ ys) := fun h => h₂ (h₁ h)

/-- The buffer holds at most `message_max` bytes, and the next request starts within it. -/
def Bounded (cfg : Config) (c : Conn) : Prop :=
  c.pos ≤ c.buffer.size ∧ c.buffer.size ≤ cfg.limits.message_max

theorem Calm.bounded {c c' : Conn} (h : Calm c c') : Keeps (Bounded cfg) c c' [] :=
  fun hb => ⟨by rw [h.1, h.2.1]; exact hb.1, by rw [h.1]; exact hb.2⟩

theorem step_buffer (now : Nat) (c : Conn) (e : Event) (h : Bounded cfg c) :
    Bounded cfg (step cfg now c e).1 := by
  refine step_of (Keeps (Bounded cfg)) Keeps.trans
    (fun c => advance_of (Keeps (Bounded cfg)) Keeps.trans
      (take_of (Keeps (Bounded cfg)) Keeps.trans ?seen ?body ?stay ?settle ?refuse ?done ?begin ?upgrade) ?flush
      ?stream ?switch ?pump ?finish c)
    ?stay ?receive ?answer ?expire ?quiet ?close ?respond ?took ?pulled ?sent c e h
  case begin =>
    intro c head start _ _ _ hs h
    exact ⟨(streamHead?_some hs).2, h.2⟩
  case upgrade =>
    intro c head start _ _ _ hs h
    exact ⟨by simpa [beginUpgrade] using upgradeHead?_some (cfg := cfg) hs,
      by simpa [beginUpgrade] using h.2⟩
  case switch =>
    intro c h
    obtain ⟨hb, hp, -⟩ := flushSwitch_frame c
    exact ⟨by rw [hb, hp]; exact h.1, by rw [hb]; exact h.2⟩
  case stream =>
    intro c h
    obtain ⟨hb, hp, -⟩ := flushStream_frame (cfg := cfg) now c
    exact ⟨by rw [hb, hp]; exact h.1, by rw [hb]; exact h.2⟩
  case pump =>
    intro c h
    obtain ⟨hb, -, -, -, hp, -⟩ := pump_frame (cfg := cfg) now c
    exact ⟨by rw [hb]; exact hp h.1, by rw [hb]; exact h.2⟩
  case respond => exact fun c seq r => Calm.bounded (respond_calm seq r c)
  case took => exact fun c seq index r => Calm.bounded (took_calm now seq index r c)
  case pulled => exact fun c seq index r => Calm.bounded (pulled_calm now seq index r c)
  case sent => exact fun c => Calm.bounded (sent_calm c)
  case seen => exact fun _ _ h => h
  case body =>
    intro c expects need h
    obtain ⟨hb, hp, -⟩ := waitBody_frame (now := now) c expects need
    exact ⟨by rw [hb, hp]; exact h.1, by rw [hb]; exact h.2⟩
  case stay => exact fun _ h => h
  case settle =>
    intro c stage h
    obtain ⟨hb, hp, -⟩ := settle_frame now c stage
    exact ⟨by rw [hb, hp]; exact h.1, by rw [hb]; exact h.2⟩
  case refuse => exact fun _ _ _ _ _ _ h => h
  case done =>
    intro c _ _ _ _ _ hr h
    exact ⟨(Request.read_done hr).2.1, h.2⟩
  case flush =>
    intro c h
    obtain ⟨-, -, -, hb, hp, -⟩ := flush_eq now c
    exact ⟨by rw [hb, hp]; exact h.1, by rw [hb]; exact h.2⟩
  case finish =>
    intro c h
    rcases finish_eq c with ⟨h₁, -⟩ | ⟨h₁, -⟩ <;> rw [h₁] <;> exact h
  case receive =>
    intro c bytes _ _ hroom h
    obtain ⟨h₁, h₂⟩ := h
    unfold room at hroom
    unfold receive
    dsimp only
    by_cases hcomp : (c.pos > 0 && (c.pos * 2 ≥ c.buffer.size || c.buffer.size + bytes.size > cfg.limits.message_max)) = true
    · simp only [hcomp, ↓reduceIte]
      refine ⟨Nat.zero_le _, ?_⟩
      simp only [ByteArray.size_append, ByteArray.size_extract]
      omega
    · simp only [hcomp, Bool.false_eq_true, ↓reduceIte]
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, not_and, not_or] at hcomp
      refine ⟨by simp only [ByteArray.size_append]; omega, ?_⟩
      simp only [ByteArray.size_append]
      by_cases hp : 0 < c.pos
      · have hle := (hcomp hp).2; omega
      · omega
  case answer =>
    intro c seq r h
    obtain ⟨slots, e, -⟩ := answer_eq seq r c
    rw [e]
    exact h
  case expire =>
    intro c h
    rcases expire_eq now c with e | e | ⟨-, e⟩ <;> rw [e] <;> exact h
  case quiet => exact fun c => Calm.bounded (quiet_calm c)
  case close => exact fun _ h => h

/-- The buffer never holds more than `message_max` bytes. -/
theorem run_buffer (c : Conn) (events : List (Nat × Event)) (h : Bounded cfg c) :
    Bounded cfg (run cfg c events).1 :=
  run_of (Keeps (Bounded cfg)) Keeps.trans (fun _ h => h) (fun now c e => step_buffer now c e)
    c events h

theorem Calm.slots {c c' : Conn} (h : Calm c c') :
    Keeps (fun c => c.slots.length ≤ cfg.inflight_max) c c' [] :=
  fun hs => by show c'.slots.length ≤ cfg.inflight_max; rw [h.2.2.2.1]; exact hs

theorem step_slots (now : Nat) (c : Conn) (e : Event) (h : c.slots.length ≤ cfg.inflight_max) :
    (step cfg now c e).1.slots.length ≤ cfg.inflight_max := by
  refine step_of (Keeps fun c => c.slots.length ≤ cfg.inflight_max) Keeps.trans
    (fun c => advance_of (Keeps fun c => c.slots.length ≤ cfg.inflight_max) Keeps.trans
      (take_of (Keeps fun c => c.slots.length ≤ cfg.inflight_max) Keeps.trans ?seen ?body ?stay ?settle
        ?refuse ?done ?begin ?upgrade) ?flush ?stream ?switch ?pump ?finish c)
    ?stay ?receive ?answer ?expire ?quiet ?close ?respond ?took ?pulled ?sent c e h
  case begin => exact fun _ _ _ _ _ hl _ _ => by simp [begin]; omega
  case upgrade => exact fun _ _ _ _ _ hl _ _ => by simp [beginUpgrade]; omega
  case switch =>
    intro c h
    rw [(flushSwitch_frame c).2.2.1]
    exact h
  case stream =>
    intro c h
    obtain ⟨-, -, -, -, hs⟩ := flushStream_frame (cfg := cfg) now c
    rcases hs with ⟨-, hl, -⟩ | ⟨-, hl, -⟩ <;> omega
  case pump =>
    intro c h
    rw [(pump_frame (cfg := cfg) now c).2.2.1]
    exact h
  case respond => exact fun c seq r => Calm.slots (respond_calm seq r c)
  case took => exact fun c seq index r => Calm.slots (took_calm now seq index r c)
  case pulled => exact fun c seq index r => Calm.slots (pulled_calm now seq index r c)
  case sent => exact fun c => Calm.slots (sent_calm c)
  case seen => exact fun _ _ h => h
  case body =>
    intro c expects need h
    rw [(waitBody_frame (now := now) c expects need).2.2.1]
    exact h
  case stay => exact fun _ h => h
  case settle =>
    intro c stage h
    rw [(settle_frame now c stage).2.2.1]
    exact h
  case refuse => exact fun _ _ _ _ hl _ _ => by simp; omega
  case done => exact fun _ _ _ _ _ hl _ _ => by simp; omega
  case flush =>
    intro c h
    obtain ⟨-, hs, -⟩ := flush_eq now c
    rw [hs]
    exact Nat.le_trans (flushSlots_spec c.written c.slots).2.2.2.1 h
  case finish =>
    intro c h
    rcases finish_eq c with ⟨h₁, -⟩ | ⟨h₁, -⟩ <;> rw [h₁] <;> exact h
  case receive => exact fun _ _ _ _ _ h => h
  case answer =>
    intro c seq r h
    obtain ⟨slots, e, hl⟩ := answer_eq seq r c
    rw [e]
    simpa [hl] using h
  case expire =>
    intro c h
    rcases expire_eq now c with e | e | ⟨hl, e⟩ <;> rw [e]
    · exact h
    · exact h
    · simp
      omega
  case quiet => exact fun c => Calm.slots (quiet_calm c)
  case close => exact fun _ h => h

/-- No more than `inflight_max` requests are in flight on a connection. -/
theorem run_slots (c : Conn) (events : List (Nat × Event))
    (h : c.slots.length ≤ cfg.inflight_max) :
    (run cfg c events).1.slots.length ≤ cfg.inflight_max :=
  run_of (Keeps fun c => c.slots.length ≤ cfg.inflight_max) Keeps.trans (fun _ h => h)
    (fun now c e => step_slots now c e) c events h

/-! Closing and reading -/

/-- A closed connection does nothing more, and so stays closed. -/
theorem step_closed (now : Nat) {c : Conn} (h : c.closed = true) (e : Event) :
    step cfg now c e = (c, []) := by
  simp [step, h]

/-- A connection that has stopped reading takes no more bytes. -/
theorem step_notReading (now : Nat) {c : Conn} (h : c.reading = false) (bytes : ByteArray) :
    step cfg now c (.received bytes) = (c, []) := by
  unfold step
  split <;> simp [h]

theorem advance_quiet (now : Nat) (c : Conn) (h : c.reading = false) :
    (advance cfg now c).1.reading = false := by
  refine advance_of (Keeps fun c => c.reading = false) Keeps.trans
    (take_of (Keeps fun c => c.reading = false) Keeps.trans ?seen ?body ?stay ?settle ?refuse ?done ?begin ?upgrade)
    ?flush ?stream ?switch ?pump ?finish c h
  case seen => exact fun _ _ h => h
  case body =>
    intro c expects need h
    show (waitBody now c expects need).1.reading = false
    rw [(waitBody_frame (now := now) c expects need).2.2.2.2.1]
    exact h
  case begin => exact fun _ _ _ _ hr _ _ h => by rw [h] at hr; cases hr
  case upgrade => exact fun _ _ _ _ hr _ _ h => by rw [h] at hr; cases hr
  case switch =>
    intro c h
    rw [(flushSwitch_frame c).2.2.2.2.1]
    exact h
  case stream =>
    intro c h
    cases h' : (flushStream cfg now c).1.reading
    · rfl
    · have := (flushStream_frame (cfg := cfg) now c).2.2.1 h'
      rw [h] at this
      cases this
  case pump =>
    intro c h
    cases h' : (pump cfg now c).1.reading
    · rfl
    · have := (pump_frame (cfg := cfg) now c).2.2.2.1 h'
      rw [h] at this
      cases this
  case stay => exact fun _ h => h
  case settle =>
    intro c stage h
    show (settle now c stage).reading = false
    rw [(settle_frame now c stage).2.2.2.2.1]
    exact h
  case refuse => exact fun _ _ _ _ _ _ h => rfl
  case done => exact fun _ _ _ _ hr _ _ h => by rw [h] at hr; cases hr
  case flush =>
    intro c h
    show (flush now c).1.reading = false
    rw [(flush_eq now c).2.2.2.2.2.1]
    exact h
  case finish =>
    intro c h
    rcases finish_eq c with ⟨h₁, -⟩ | ⟨h₁, -⟩ <;> rw [h₁] <;> exact h

theorem Calm.quiet {c c' : Conn} (h : Calm c c') : Keeps (fun c => c.reading = false) c c' [] :=
  fun hr => by
    show c'.reading = false
    cases h' : c'.reading
    · rfl
    · have := h.2.2.2.2 h'
      rw [hr] at this
      cases this

/-- One that has stopped reading never reads again. -/
theorem step_reading (now : Nat) {c : Conn} (h : c.reading = false) (e : Event) :
    (step cfg now c e).1.reading = false := by
  refine step_of (Keeps fun c => c.reading = false) Keeps.trans
    (fun c => advance_quiet now c) ?stay ?receive ?answer ?expire ?quiet ?close ?respond ?took
    ?pulled ?sent c e h
  case respond => exact fun c seq r => Calm.quiet (respond_calm seq r c)
  case took => exact fun c seq index r => Calm.quiet (took_calm now seq index r c)
  case pulled => exact fun c seq index r => Calm.quiet (pulled_calm now seq index r c)
  case sent => exact fun c => Calm.quiet (sent_calm c)
  case stay => exact fun _ h => h
  case receive => exact fun _ _ _ _ _ h => h
  case answer =>
    intro c seq r h
    obtain ⟨slots, e, -⟩ := answer_eq seq r c
    rw [e]
    exact h
  case expire =>
    intro c h
    rcases expire_eq now c with e | e | ⟨-, e⟩ <;> rw [e] <;> first | exact h | rfl
  case quiet => exact fun _ _ => rfl
  case close => exact fun _ h => h

/-- At a deadline the connection stops reading: it writes what it owes, a `408` for a request
cut short, and closes. -/
theorem step_tick (now : Nat) {c : Conn} {t : Nat} (h : deadline cfg c = some t)
    (ht : t ≤ now) : (step cfg now c .tick).1.reading = false := by
  have hc : c.closed = false := by
    unfold deadline at h
    cases e : c.closed <;> simp_all
  simp only [step, hc, Bool.false_eq_true, ↓reduceIte]
  apply advance_quiet
  unfold expire
  rw [h]
  simp only [ht, ↓reduceIte]
  split <;> rfl

/-- The loop reads only a connection that is open and reads, or watches a stream for its end,
and asks for at least one byte. -/
theorem wantsInput_room {c : Conn} (h : wantsInput cfg c = true) :
    c.closed = false ∧ (c.reading = true ∨ watching c = true) ∧ 0 < room cfg c := by
  simp only [wantsInput, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  exact ⟨h.1.1, h.2.imp (·.1) id, h.1.2⟩

/-- A connection that reads no more requests, with a streamed response at the front, is still
read, so that it hears the client leave. -/
theorem wantsInput_watching {c : Conn} (hc : c.closed = false) (hw : watching c = true)
    (hroom : 0 < room cfg c) : wantsInput cfg c = true := by
  simp [wantsInput, hc, hw, hroom]

/-! Answers -/

/-- An answer to a request that is not waiting, because it was answered already, never asked
or written, changes nothing. -/
theorem answer_ignored {seq : Nat} {c : Conn}
    (h : c.written ≤ seq → ∀ headOnly close, c.slots[seq - c.written]? ≠ some (.asked headOnly close))
    (r : Response) : answer seq r c = c := by
  unfold answer
  split
  · rename_i hw
    split
    · rename_i headOnly close e
      exact absurd e (h hw headOnly close)
    all_goals rfl
  · rfl

/-- The answer to a request that is waiting is what will be written for it, as it asked. -/
theorem answer_waiting {seq : Nat} {c : Conn} {headOnly close : Bool} (hw : c.written ≤ seq)
    (h : c.slots[seq - c.written]? = some (.asked headOnly close)) (r : Response) :
    (answer seq r c).slots = c.slots.set (seq - c.written) (.ready (encode headOnly close r c.date)) := by
  simp [answer, hw, h]

/-! What is handed on is what the reader reads -/

/-- Every request in `actions` is one the reader reads somewhere in the bytes of `c`, and `c'`
holds those bytes. -/
def Reads (cfg : Config) (c c' : Conn) (actions : List Action) : Prop :=
  c'.buffer = c.buffer ∧ ∀ s request, .submit s request ∈ actions →
    ∃ pos incoming stop, Request.read cfg.limits c.buffer pos = .done incoming stop
      ∧ incoming.request = request

theorem Reads.trans {a b c : Conn} {xs ys : List Action} (h₁ : Reads cfg a b xs)
    (h₂ : Reads cfg b c ys) : Reads cfg a c (xs ++ ys) := by
  refine ⟨h₂.1.trans h₁.1, fun s request h => ?_⟩
  rcases List.mem_append.1 h with h | h
  · exact h₁.2 s request h
  · rw [← h₁.1]
    exact h₂.2 s request h

theorem Reads.none {c c' : Conn} {actions : List Action} (hb : c'.buffer = c.buffer)
    (ha : ∀ a ∈ actions, a.submitted = none) : Reads cfg c c' actions :=
  ⟨hb, fun s request h => by cases ha _ h⟩

theorem Reads.quiet {c c' : Conn} {actions : List Action} (hb : c'.buffer = c.buffer)
    (ha : ∀ s request, .submit s request ∉ actions) : Reads cfg c c' actions :=
  ⟨hb, fun s request h => absurd h (ha s request)⟩

theorem advance_reads (now : Nat) (c : Conn) : Reads cfg c (advance cfg now c).1 (advance cfg now c).2 := by
  refine advance_of (Reads cfg) Reads.trans
    (take_of (Reads cfg) Reads.trans ?seen ?body ?stay ?settle ?refuse ?done ?begin ?upgrade) ?flush ?stream ?switch ?pump
    ?finish c
  case begin => exact fun c _ _ _ _ _ _ => Reads.quiet rfl (by simp)
  case upgrade => exact fun c _ _ _ _ _ _ => Reads.quiet rfl (by simp)
  case switch =>
    intro c
    obtain ⟨hb, -, -, -, -, ha⟩ := flushSwitch_frame c
    exact Reads.quiet hb fun s r h => (ha _ h).2.2 s r rfl
  case stream =>
    intro c
    obtain ⟨hb, -, -, hs, -⟩ := flushStream_frame (cfg := cfg) now c
    exact Reads.quiet hb fun s r h => (hs _ h).2 s r rfl
  case pump =>
    intro c
    obtain ⟨hb, -, -, -, -, ha⟩ := pump_frame (cfg := cfg) now c
    exact Reads.quiet hb fun s r h => (ha _ h).2.2 s r rfl
  case seen => exact fun c _ => Reads.none rfl (by simp)
  case body =>
    intro c expects need
    refine Reads.none (waitBody_frame c expects need).1 fun a ha => ?_
    obtain ⟨s, b, rfl⟩ := waitBody_actions c expects need a ha
    rfl
  case stay => exact fun c => Reads.none rfl (by simp)
  case settle => exact fun c stage => Reads.none (settle_frame now c stage).1 (by simp)
  case refuse => exact fun c _ _ _ _ _ => Reads.none rfl (by simp)
  case done =>
    intro c incoming stop _ _ _ h
    refine ⟨rfl, fun s request hs => ?_⟩
    simp only [List.mem_singleton, Action.submit.injEq] at hs
    exact ⟨c.pos, incoming, stop, h, hs.2.symm⟩
  case flush =>
    intro c
    obtain ⟨-, -, ha, hb, -⟩ := flush_eq now c
    refine Reads.none hb fun a h => ?_
    rw [ha] at h
    obtain ⟨s, b, rfl⟩ := (flushSlots_spec c.written c.slots).2.2.2.2 a h
    rfl
  case finish =>
    intro c
    rcases finish_eq c with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> rw [h₁, h₂] <;>
      exact Reads.none rfl (by simp [Action.submitted])

/-- Every request a connection hands on is one the strict reader (`Request.read`) reads in the
bytes the connection holds. -/
theorem step_submit_read (now : Nat) (c : Conn) (e : Event) {s : Nat} {request : Request}
    (h : .submit s request ∈ (step cfg now c e).2) :
    ∃ pos incoming stop, Request.read cfg.limits (step cfg now c e).1.buffer pos = .done incoming stop
      ∧ incoming.request = request := by
  have key : ∀ x : Conn, .submit s request ∈ (advance cfg now x).2 →
      ∃ pos incoming stop, Request.read cfg.limits (advance cfg now x).1.buffer pos
        = .done incoming stop ∧ incoming.request = request := fun x hx => by
    rw [(advance_reads now x).1]
    exact (advance_reads now x).2 s request hx
  have hno : ∀ c : Conn, .submit s request ∉ c.abortInflow := fun c h => by
    unfold abortInflow at h; cases hi : c.inflow <;> simp [hi] at h
  unfold step at h ⊢
  by_cases hc : c.closed = true
  · simp [hc] at h
  · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h ⊢
    cases e with
    | received bytes =>
      dsimp only at h ⊢
      by_cases hr : c.reading = true
      · by_cases hroom : room cfg c < bytes.size
        · simp [hr, hroom] at h; exact absurd h (hno c)
        · simp only [hr, hroom, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h ⊢
          exact key _ h
      · simp [hr] at h
    | ended =>
      simp only [List.mem_append] at h
      exact key _ (h.resolve_left (hno c))
    | broken =>
      simp only [List.mem_append, List.mem_singleton, reduceCtorEq, or_false] at h
      exact absurd h (hno c)
    | answered seq r => exact key _ h
    | responded seq r => exact key _ h
    | took seq index r => exact key _ h
    | pulled seq index r => exact key _ h
    | sent => exact key _ h
    | tick => exact key _ h
    | stop =>
      simp only [List.mem_append] at h
      exact key _ (h.resolve_left (hno c))

/-! What a client cannot send -/

def Action.handed : Action → Option Request
  | .submit _ request | .begin _ request => some request
  | _ => none

theorem Action.handed_of_submitted {a : Action} (h : a.submitted = none) : a.handed = none := by
  cases a <;> first | rfl | cases h

/-- Every request in `actions` that is handed on, whole or begun, has only headers whose names
are tokens. -/
def Hands (_ _ : Conn) (actions : List Action) : Prop :=
  ∀ a ∈ actions, ∀ request, a.handed = some request → request.Tokens

theorem Hands.none {c c' : Conn} {actions : List Action}
    (ha : ∀ a ∈ actions, a.submitted = none) : Hands c c' actions :=
  fun a h request hr => by rw [Action.handed_of_submitted (ha a h)] at hr; cases hr

theorem Hands.trans {a b c : Conn} {xs ys : List Action} (h₁ : Hands a b xs) (h₂ : Hands b c ys) :
    Hands a c (xs ++ ys) :=
  fun x hx => (List.mem_append.1 hx).elim (h₁ x) (h₂ x)

theorem advance_hands (now : Nat) (c : Conn) :
    Hands c (advance cfg now c).1 (advance cfg now c).2 := by
  refine advance_of Hands Hands.trans
    (take_of Hands Hands.trans ?seen ?body ?stay ?settle ?refuse ?done ?begin ?upgrade)
    ?flush ?stream ?switch ?pump ?finish c
  case seen => exact fun c _ => Hands.none (by simp)
  case body =>
    intro c expects need
    refine Hands.none fun a ha => ?_
    obtain ⟨s, b, rfl⟩ := waitBody_actions c expects need a ha
    rfl
  case stay => exact fun c => Hands.none (by simp)
  case settle => exact fun c stage => Hands.none (by simp)
  case refuse => exact fun c _ _ _ _ _ => Hands.none (by simp)
  case done =>
    intro c incoming stop _ _ _ h a ha request hr
    simp only [List.mem_singleton] at ha
    subst ha
    cases hr
    exact Request.read_tokens h
  case begin =>
    intro c head start _ _ _ h a ha request hr
    simp only [List.mem_singleton] at ha
    subst ha
    cases hr
    unfold streamHead? at h
    repeat' split at h
    all_goals try cases h
    all_goals exact Request.readHead_tokens (by assumption) _
  case upgrade =>
    intro c head start _ _ _ h a ha request hr
    simp only [List.mem_singleton] at ha
    subst ha
    cases hr
    unfold upgradeHead? at h
    repeat' split at h
    all_goals try cases h
    all_goals exact Request.readHead_tokens (by assumption) _
  case flush =>
    intro c
    obtain ⟨-, -, ha, -, -⟩ := flush_eq now c
    refine Hands.none fun a h => ?_
    rw [ha] at h
    obtain ⟨s, b, rfl⟩ := (flushSlots_spec c.written c.slots).2.2.2.2 a h
    rfl
  case stream =>
    exact fun c => Hands.none fun a h => ((flushStream_frame (cfg := cfg) now c).2.2.2.1 a h).1
  case switch => exact fun c => Hands.none fun a h => ((flushSwitch_frame c).2.2.2.2.2 a h).2.1
  case pump =>
    exact fun c => Hands.none fun a h => ((pump_frame (cfg := cfg) now c).2.2.2.2.2 a h).2.1
  case finish =>
    intro c
    rcases finish_eq c with ⟨-, h₂⟩ | ⟨-, h₂⟩ <;> rw [h₂] <;>
      exact Hands.none (by simp [Action.submitted])

/-- Every request a connection hands on, whole or the head of one that streams or switches
protocols, has only headers whose names are tokens, whatever the client sent. -/
theorem run_handed (c : Conn) (events : List (Nat × Event)) {a : Action} {request : Request}
    (h : a ∈ (run cfg c events).2) (hr : a.handed = some request) : request.Tokens :=
  run_of Hands Hands.trans (fun _ => Hands.none (by simp))
    (fun now c e => step_of Hands Hands.trans (advance_hands now) (fun _ => Hands.none (by simp))
      (fun _ _ _ _ _ => Hands.none (by simp)) (fun _ _ _ => Hands.none (by simp))
      (fun _ => Hands.none (by simp))
      (fun c => Hands.none fun a ha => by unfold abortInflow at ha; cases hi : c.inflow <;> simp [hi] at ha; subst ha; rfl)
      (fun c => Hands.none fun a ha => by
        simp only [List.mem_append, List.mem_singleton] at ha
        rcases ha with ha | rfl
        · unfold abortInflow at ha; cases hi : c.inflow <;> simp [hi] at ha; subst ha; rfl
        · rfl)
      (fun _ _ _ => Hands.none (by simp))
      (fun _ _ _ _ => Hands.none (by simp)) (fun _ _ _ _ => Hands.none (by simp))
      (fun _ => Hands.none (by simp)) c e)
    c events a h request hr

/-! What is remembered of the request being read -/

/-- What a connection remembers of the request at `pos` is true of its bytes, whatever follows
them. Where it looked for the end of a line or of the head, there is none. Or the head is whole,
of a request with a chunked body that does not stream, and reading the body on from where it
stopped reads it as from its start. While a body that streams is handed on, nothing is
remembered. -/
def Remembers (cfg : Config) (c : Conn) : Prop :=
  (c.inflow ≠ none → c.seen = .head {})
    ∧ match c.seen with
      | .head scan => scan.Holds c.buffer c.pos
      | .chunks expects reached =>
        ∃ head start,
          (∀ tail : ByteArray,
            Request.readHead cfg.limits (c.buffer ++ tail) c.pos = .done head start
              ∧ streamHead? cfg { c with buffer := c.buffer ++ tail } = none)
          ∧ head.framing = .chunked ∧ expects = (head.version == .http11 && head.expectsContinue)
          ∧ reached.Holds cfg.limits c.buffer start

/-- `c'` holds the bytes of `c` and remembers what `c` does. -/
def Same (c c' : Conn) : Prop :=
  c'.buffer = c.buffer ∧ c'.pos = c.pos ∧ c'.seen = c.seen ∧ (c.inflow = none → c'.inflow = none)

theorem streamHead?_congr {c c' : Conn} (hb : c'.buffer = c.buffer) (hp : c'.pos = c.pos) :
    streamHead? cfg c' = streamHead? cfg c := by
  unfold streamHead?
  rw [hb, hp]

theorem upgradeHead?_congr {c c' : Conn} (hb : c'.buffer = c.buffer) (hp : c'.pos = c.pos) :
    upgradeHead? cfg c' = upgradeHead? cfg c := by
  unfold upgradeHead?
  rw [hb, hp]

theorem Remembers.same {c c' : Conn} (h : Remembers cfg c) (hs : Same c c') : Remembers cfg c' := by
  obtain ⟨hb, hp, hseen, hi⟩ := hs
  obtain ⟨h₁, h₂⟩ := h
  refine ⟨fun hn => hseen.trans (h₁ fun e => hn (hi e)), ?_⟩
  rw [hseen]
  split at h₂
  · rename_i scan e
    simp only [hb, hp]
    exact h₂
  · rename_i expects reached e
    obtain ⟨head, start, hr, hf, he, hk⟩ := h₂
    refine ⟨head, start, fun tail => ?_, hf, he, by rw [hb]; exact hk⟩
    rw [hb, hp]
    exact ⟨(hr tail).1, (streamHead?_congr rfl rfl).trans (hr tail).2⟩

theorem remembers_start {c : Conn} (hs : c.seen = .head {}) : Remembers cfg c :=
  ⟨fun _ => hs, by rw [hs]; exact Request.Scan.holds_start _ _⟩

/-- A request that does not stream, of a head that is whole, does not once more bytes follow. -/
theorem streamHead?_append {c : Conn} (h : streamHead? cfg c = none)
    (hr : Request.readHead cfg.limits c.buffer c.pos ≠ .more) (tail : ByteArray) :
    streamHead? cfg { c with buffer := c.buffer ++ tail } = none := by
  unfold streamHead? at h ⊢
  split
  · rfl
  · rename_i streams hstreams
    simp only [hstreams] at h
    have hm : Request.readHead { cfg.limits with body_max := cfg.streamBody_max } c.buffer c.pos ≠ .more :=
      fun e => hr ((Request.readHead_more_bodyMax _).1 e)
    dsimp only
    rw [Request.readHead_append hm tail]
    exact h

theorem look_remembers {c : Conn} (h : Remembers cfg c) (hi : c.inflow = none) :
    Remembers cfg (look cfg c).1 := by
  obtain ⟨h₁, h₂⟩ := h
  unfold look
  split
  · rename_i scan e
    rw [e] at h₂
    exact ⟨fun hn => absurd hi hn, Request.scanHead_holds h₂⟩
  · rename_i expects reached e
    split
    · rename_i next hnext
      rw [e] at h₂
      obtain ⟨head, start, hr, hf, he, hk⟩ := h₂
      exact ⟨fun hn => absurd hi hn, head, start, hr, hf, he, hk.next hnext⟩
    · exact ⟨h₁, h₂⟩

/-- Where a connection looks no further at the request at `pos`, the strict reader needs more of
it, and it is neither a request that streams nor one that may switch protocols. -/
theorem look_more {c : Conn} (h : Remembers cfg c) (hm : (look cfg c).2 = true) :
    upgradeHead? cfg c = none ∧ streamHead? cfg c = none
      ∧ Request.read cfg.limits c.buffer c.pos = .more := by
  obtain ⟨-, h₂⟩ := h
  unfold look at hm
  split at hm
  · rename_i scan e
    rw [e] at h₂
    have hr : Request.readHead cfg.limits c.buffer c.pos = .more := (Request.scanHead_more h₂).1 hm
    have hr' := (Request.readHead_more_bodyMax (limits := cfg.limits) cfg.streamBody_max).2 hr
    refine ⟨?_, ?_, ?_⟩
    · unfold upgradeHead?
      split
      · rfl
      · rw [hr]
    · unfold streamHead?
      split
      · rfl
      · rw [hr']
    · unfold Request.read
      rw [hr]
  · rename_i expects reached e
    split at hm
    · rename_i next hnext
      rw [e] at h₂
      obtain ⟨head, start, hr, hf, -, hk⟩ := h₂
      have h0 := hr .empty
      rw [ByteArray.append_empty] at h0
      refine ⟨?_, h0.2, ?_⟩
      · unfold upgradeHead?
        split
        · rfl
        · rw [h0.1]
          simp [hf]
      · unfold Request.read
        rw [h0.1]
        simp only [hf]
        rw [hk.more hnext]
    · cases hm

/-- At the head, a connection looks no further exactly when the head is not whole; at a chunked
body, exactly when the request is not. -/
theorem look_more_iff {c : Conn} (h : Remembers cfg c) :
    (look cfg c).2 = true ↔
      match c.seen with
      | .head _ => Request.readHead cfg.limits c.buffer c.pos = .more
      | .chunks _ _ => Request.read cfg.limits c.buffer c.pos = .more := by
  obtain ⟨-, h₂⟩ := h
  unfold look
  split
  · rename_i scan e
    rw [e] at h₂
    simp only [e]
    exact Request.scanHead_more h₂
  · rename_i expects reached e
    rw [e] at h₂
    simp only [e]
    obtain ⟨head, start, hr, hf, -, hk⟩ := h₂
    have h0 := (hr .empty).1
    have hk0 := hk .empty
    have hc := Request.chunksMore_isSome (limits := cfg.limits) (bytes := c.buffer)
      (cfg.limits.chunks_max + 1) start .empty
    rw [ByteArray.append_empty] at h0 hk0
    rw [ByteArray.size_empty, hk0] at hc
    unfold Request.read
    rw [h0]
    simp only [hf]
    cases hm : Request.chunksMore cfg.limits c.buffer reached.left reached.pos reached.size <;>
      cases hch : Request.chunks cfg.limits c.buffer (cfg.limits.chunks_max + 1) start .empty <;>
      simp_all

theorem settle_seen (now : Nat) (c : Conn) (stage : Stage) (s t : Seen) :
    { settle now { c with seen := s } stage with seen := t } = { settle now c stage with seen := t } := by
  unfold settle
  split <;> rfl

theorem waitBody_seen (c : Conn) (expects : Bool) (need : Nat) (s t : Seen) :
    (waitBody now { c with seen := s } expects need).2 = (waitBody now c expects need).2
      ∧ { (waitBody now { c with seen := s } expects need).1 with seen := t }
        = { (waitBody now c expects need).1 with seen := t } := by
  simp only [waitBody, settle]
  repeat' split
  all_goals simp_all [next]

/-- Where a connection looks no further at the request at `pos`, it waits as `waitMore` has it
wait, which reads the head from its start: the two differ only in what is remembered. -/
theorem look_rest {c : Conn} (h : Remembers cfg c) (hm : (look cfg c).2 = true) :
    (rest now (look cfg c).1).2 = (waitMore cfg now c).2
      ∧ { (rest now (look cfg c).1).1 with seen := c.seen }
        = { (waitMore cfg now c).1 with seen := c.seen } := by
  obtain ⟨-, h₂⟩ := h
  unfold look at hm ⊢
  split at hm
  · rename_i scan e
    rw [e] at h₂
    have hr : Request.readHead cfg.limits c.buffer c.pos = .more := (Request.scanHead_more h₂).1 hm
    simp only [e, rest, waitMore, hr, waitHead]
    exact ⟨trivial, settle_seen now c _ _ _⟩
  · rename_i expects reached e
    split at hm
    · rename_i next hnext
      rw [e] at h₂
      obtain ⟨head, start, hr, hf, he, -⟩ := h₂
      have h0 := (hr .empty).1
      rw [ByteArray.append_empty] at h0
      simp only [e, rest, waitMore, h0, hf, ← he]
      exact ⟨((waitBody_seen c expects 0 _ c.seen).1).trans (waitBody_seen c expects 0 _ c.seen).1.symm,
        ((waitBody_seen c expects 0 _ _).2).trans (waitBody_seen c expects 0 _ _).2.symm⟩
    · cases hm

theorem settle_same (now : Nat) (c : Conn) (stage : Stage) : Same c (settle now c stage) := by
  unfold settle
  split <;> simp [Same]

theorem waitBody_same (c : Conn) (expects : Bool) (need : Nat) :
    Same c (waitBody now c expects need).1 := by
  simp only [waitBody, settle]
  repeat' split
  all_goals simp_all [Same]

theorem waitMore_remembers {c : Conn} (h : Remembers cfg c) (hi : c.inflow = none)
    (hs : streamHead? cfg c = none) : Remembers cfg (waitMore cfg now c).1 := by
  unfold waitMore
  split
  · rename_i head start hr
    split
    · exact h.same (waitBody_same c _ _)
    · rename_i hf
      refine Remembers.same ?_ (waitBody_same _ _ _)
      refine ⟨fun hn => absurd hi hn, head, start, fun tail => ⟨?_, ?_⟩, hf, rfl,
        Request.Chunked.holds_start _ _ _⟩
      · rw [Request.readHead_append (by rw [hr]; simp) tail, hr]
      · exact (streamHead?_congr rfl rfl).trans (streamHead?_append hs (by rw [hr]; simp) tail)
  · exact h.same (settle_same now c _)

theorem take_remembers :
    ∀ (fuel : Nat) (c : Conn), Remembers cfg c → Remembers cfg (take cfg now fuel c).1
  | 0, _, h => h
  | fuel + 1, c, h => by
    simp only [take]
    by_cases hc : (c.closed || !c.reading || c.inflow.isSome) = true
    · simp only [hc, ↓reduceIte]
      exact h
    · simp only [hc, Bool.false_eq_true, ↓reduceIte]
      have hi : c.inflow = none := by cases hi : c.inflow <;> simp_all
      by_cases hf : cfg.inflight_max ≤ c.slots.length
      · simp only [hf, ↓reduceIte]
        exact h.same (settle_same now c .full)
      · simp only [hf, ↓reduceIte]
        by_cases hn : c.buffer.size - c.pos < c.need
        · simp only [hn, ↓reduceIte]
          exact h.same (waitBody_same c _ _)
        · simp only [hn, ↓reduceIte]
          have hl := look_remembers h hi
          obtain ⟨seen, e⟩ := look_eq (cfg := cfg) c
          rcases hlook : look cfg c with ⟨c', more⟩
          rw [hlook] at e hl
          dsimp only at e hl
          have hi' : c'.inflow = none := by rw [e]; exact hi
          dsimp only
          split
          · unfold rest
            split
            · exact hl.same (settle_same now c' _)
            · exact hl.same (waitBody_same c' _ _)
          · split
            · exact remembers_start rfl
            · split
              · exact take_remembers fuel _ (remembers_start rfl)
              · rename_i hs
                split
                · exact waitMore_remembers hl hi' hs
                · exact hl.same ⟨rfl, rfl, rfl, id⟩
                · exact take_remembers fuel _ (remembers_start rfl)

theorem pump_seen (now : Nat) (c : Conn) : (pump cfg now c).1.seen = c.seen := by
  unfold pump
  split
  · rfl
  · rename_i f _
    split
    · rfl
    · split
      · rfl
      · split
        · split <;> rfl
        · dsimp only
          cases Inflow.gather cfg c.buffer (max 1 cfg.piece_max) c.pos f.taken f.framing .empty with
          | more => rfl
          | refuse why => rfl
          | piece data stop framing last =>
            simp only [settle]
            split <;> rfl

theorem pump_remembers (now : Nat) (c : Conn) (h : Remembers cfg c) :
    Remembers cfg (pump cfg now c).1 := by
  cases hi : c.inflow with
  | none => simpa [pump, hi] using h
  | some f => exact remembers_start ((pump_seen now c).trans (h.1 (by simp [hi])))

theorem flush_same (now : Nat) (c : Conn) : Same c (flush now c).1 := by
  unfold flush
  rcases flushSlots c.written c.slots with ⟨a, m, l⟩
  simp [Same]

theorem flushStream_same (now : Nat) (c : Conn) : Same c (flushStream cfg now c).1 := by
  unfold flushStream
  split
  · exact ⟨rfl, rfl, rfl, id⟩
  · split
    · rename_i o rest _
      dsimp only
      cases o.state <;> (repeat' split) <;> exact ⟨rfl, rfl, rfl, id⟩
    · exact ⟨rfl, rfl, rfl, id⟩

theorem flushSwitch_same (c : Conn) : Same c (flushSwitch c).1 := by
  unfold flushSwitch
  repeat' split
  all_goals simp_all [Same]

theorem receive_remembers (bytes : ByteArray) (c : Conn) (h : Remembers cfg c) :
    Remembers cfg (receive cfg bytes c) := by
  by_cases hcomp : (c.pos > 0 && (c.pos * 2 ≥ c.buffer.size || c.buffer.size + bytes.size > cfg.limits.message_max)) = true
  · exact remembers_start (by simp [receive, hcomp])
  · obtain ⟨h₁, h₂⟩ := h
    refine ⟨by simpa [receive, hcomp] using h₁, ?_⟩
    simp only [receive, hcomp, Bool.false_eq_true, ↓reduceIte]
    split at h₂
    · exact h₂.append bytes
    · obtain ⟨head, start, hr, hf, he, hk⟩ := h₂
      refine ⟨head, start, fun tail => ?_, hf, he, hk.append bytes⟩
      have := hr (bytes ++ tail)
      rw [← ByteArray.append_assoc] at this
      exact ⟨this.1,
        Eq.trans (b := streamHead? cfg { c with buffer := c.buffer ++ bytes ++ tail })
          (streamHead?_congr rfl rfl) this.2⟩

/-- What a connection remembers of the request it is reading stays true of its bytes. -/
theorem step_remembers (now : Nat) (c : Conn) (e : Event) (h : Remembers cfg c) :
    Remembers cfg (step cfg now c e).1 := by
  refine step_of (Keeps (Remembers cfg)) Keeps.trans
    (fun c => advance_of (Keeps (Remembers cfg)) Keeps.trans (fun fuel c h => take_remembers fuel c h)
      ?flush ?stream ?switch ?pump ?finish c)
    ?stay ?receive ?answer ?expire ?quiet ?close ?respond ?took ?pulled ?sent c e h
  case stay => exact fun _ h => h
  case flush => exact fun c h => h.same (flush_same now c)
  case stream => exact fun c h => h.same (flushStream_same now c)
  case switch => exact fun c h => h.same (flushSwitch_same c)
  case pump => exact fun c h => pump_remembers now c h
  case receive => exact fun c bytes _ _ _ h => receive_remembers bytes c h
  case close => exact fun _ h => h.same ⟨rfl, rfl, rfl, id⟩
  case sent => exact fun _ h => h.same ⟨rfl, rfl, rfl, id⟩
  case quiet => exact fun _ h => h.same ⟨rfl, rfl, rfl, fun _ => rfl⟩
  all_goals
    intros
    simp only [Keeps]
    intro h
    refine h.same ?_
    simp only [finish, answer, expire, respond, took, pulled, settle]
    repeat' split
    all_goals simp_all [Same]

/-- After any events, what a connection remembers is true of its bytes, if it was before them,
as it is of a connection that remembers nothing (`remembers_start`). -/
theorem run_remembers (c : Conn) (events : List (Nat × Event)) (h : Remembers cfg c) :
    Remembers cfg (run cfg c events).1 :=
  run_of (Keeps (Remembers cfg)) Keeps.trans (fun _ h => h) (fun now c e => step_remembers now c e)
    c events h

/-! Streams -/

/-- Whether a streamed head is writable does not depend on its date. -/
theorem dated_kept (date : Option String) (r : Response) : (dated date r).all Response.kept = true := by
  unfold dated
  split
  · split <;> simp [List.all_filter]
  · rfl

theorem dated_wireKept (date : Option String) (r : Response) :
    (dated date r).all Response.wireKept = true := by
  have h := List.all_eq_true.mp (dated_kept date r)
  refine List.all_eq_true.mpr fun f hf => ?_
  have hk := h f hf
  simp only [Response.kept, Bool.and_eq_true] at hk
  exact hk.1

theorem streamed_writable (close : Bool) (r : Response) (date : Option String) :
    (streamed close r date).writable = (streamed close r).writable := by
  simp only [Response.writable, streamed, List.all_append, dated_wireKept]
  rfl

/-- The bytes of a streamed response, its head, the chunk of each part and the last chunk, are
`Response.wireChunked`, and the client's reader reads them back as the head with the parts, in
order, as its body, as soon as the last chunk is there, whatever follows. -/
theorem read_streamed {close : Bool} {r : Response} (hs : streamable close r = true)
    (date : Option String := none)
    {parts : List ByteArray} (hparts : ∀ p ∈ parts, 0 < p.size ∧ p.size < 16 ^ 16)
    (hbody : (parts.foldl (· ++ ·) ByteArray.empty).size < 10 ^ 18) {limit : Nat}
    (hlimit : (streamHead close r date ++ parts.foldl (· ++ Response.chunk ·) ByteArray.empty
      ++ lastChunk).size ≤ limit) (tail : ByteArray) (ended : Bool) :
    Response.read limit (streamHead close r date ++ parts.foldl (· ++ Response.chunk ·)
        ByteArray.empty ++ lastChunk ++ tail) ended
      = .done (some { streamed close r date with
          headers := ("transfer-encoding", "chunked") :: Response.lowered (streamed close r date).headers
          body := parts.foldl (· ++ ·) ByteArray.empty }) := by
  have hw : streamHead close r date ++ parts.foldl (· ++ Response.chunk ·) ByteArray.empty ++ lastChunk
      = Response.wireChunked { streamed close r date with body := parts.foldl (· ++ ·) ByteArray.empty }
          parts :=
    rfl
  simp only [streamable, Response.noBodyStatus, Bool.and_eq_true, Bool.not_eq_true',
    Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq] at hs
  obtain ⟨⟨-, hwr⟩, ⟨h204, h304⟩⟩ := hs
  rw [← streamed_writable close r date] at hwr
  have hr : Response.writable
      { streamed close r date with body := parts.foldl (· ++ ·) ByteArray.empty } := by
    simp only [Response.writable, Response.noBodyStatus, streamed, Bool.and_eq_true,
      decide_eq_true_eq] at hwr ⊢
    obtain ⟨⟨⟨⟨h1, h2⟩, -⟩, -⟩, h5⟩ := hwr
    refine ⟨⟨⟨⟨h1, h2⟩, ?_⟩, hbody⟩, h5⟩
    simp [h204, h304]
  rw [hw] at hlimit ⊢
  exact Response.read_wireChunked hr ⟨h204, h304⟩ hparts rfl hlimit tail ended

/-- The answer to a request that streams that opens a stream makes its slot a stream whose head
is to be written first. -/
theorem respond_opens {seq : Nat} {c : Conn} {head : Request} {close : Bool}
    (hw : c.written ≤ seq) (h : c.slots[seq - c.written]? = some (.opened head false close))
    {r : Response} {mode : Stream.Mode} (hm : Stream.mode? r = some mode)
    (hs : streamable close r = true) (hend : c.ending = false) :
    (respond seq r c).slots = c.slots.set (seq - c.written)
      (.stream { head, events := mode == .events, close, pending := streamHead close r c.date
                 after := head.header? "last-event-id" }) := by
  simp [respond, hw, h, hm, hs, hend]

theorem respond_closed (seq : Nat) (r : Response) (c : Conn) :
    (respond seq r c).closed = c.closed := by
  unfold respond
  repeat' split
  all_goals rfl

theorem flushStream_closed {c : Conn} (h : c.closed = true) : flushStream cfg now c = (c, []) := by
  simp [flushStream, h]

theorem flushSwitch_closed {c : Conn} (h : c.closed = true) : flushSwitch c = (c, []) := by
  simp [flushSwitch, h]

theorem take_closed {c : Conn} (h : c.closed = true) (fuel : Nat) :
    take cfg now fuel c = (c, []) := by
  cases fuel <;> simp [take, h]

theorem pump_closed {c : Conn} (h : c.closed = true) : (pump cfg now c).1.closed = true := by
  unfold pump
  split <;> simp [h]

/-- After `quiet`, the answer that opens a stream makes its slot a stream already over: one of
events has ended, and its last chunk follows its head; one of bytes is cut short. -/
theorem respond_opens_ending {seq : Nat} {c : Conn} {head : Request} {close : Bool}
    (hw : c.written ≤ seq) (h : c.slots[seq - c.written]? = some (.opened head false close))
    {r : Response} {mode : Stream.Mode} (hm : Stream.mode? r = some mode)
    (hs : streamable close r = true) (hend : c.ending = true) :
    (respond seq r c).slots = c.slots.set (seq - c.written)
      (.stream { head, events := mode == .events, close, pending := streamHead close r c.date
                 after := head.header? "last-event-id"
                 state := if mode == .events then .ended else .cut }) := by
  simp [respond, hw, h, hm, hs, hend, Slot.stop]

/-- An answer to a request that is not waiting as one that streams or switches protocols
changes nothing. -/
theorem respond_ignored {seq : Nat} {c : Conn}
    (h : c.written ≤ seq → (∀ head headOnly close,
      c.slots[seq - c.written]? ≠ some (.opened head headOnly close))
      ∧ ∀ head, c.slots[seq - c.written]? ≠ some (.upgrading head)) (r : Response) :
    respond seq r c = c := by
  unfold respond
  split
  · rename_i hw
    split
    · rename_i head headOnly close e
      exact absurd e ((h hw).1 head headOnly close)
    · rename_i head e
      exact absurd e ((h hw).2 head)
    · rfl
  · rfl

/-- A part of bytes the system gives for the pull it was asked is to be written as its chunk,
after what came before it. -/
theorem pulled_part {seq index : Nat} {c : Conn} {o : Outflow} (hw : c.written ≤ seq)
    (h : c.slots[seq - c.written]? = some (.stream o)) (hask : o.asking = true)
    (hi : o.index = index) (hst : o.state = .going) (hev : o.events = false) {r : Response}
    {d : ByteArray} (hp : Stream.part r = .data d) (hd : d.size ≤ cfg.part_max) :
    (pulled cfg now seq index r c).slots = c.slots.set (seq - c.written)
      (.stream { o with asking := false, index := index + 1
                        pending := o.pending ++ Response.chunk d }) := by
  have hb : r.body = d := by
    unfold Stream.part at hp
    repeat' split at hp
    all_goals (cases hp <;> rfl)
  simp [pulled, hw, h, hask, hi, hst, hp, Outflow.accept, hev, hb, show ¬ cfg.part_max < d.size by omega]

/-- An answer to a pull that is not the one a stream waits for changes nothing. -/
theorem pulled_ignored {seq index : Nat} {c : Conn}
    (h : ∀ o, c.written ≤ seq → c.slots[seq - c.written]? = some (.stream o) →
      ¬(o.asking = true ∧ o.index = index ∧ o.state = .going)) (r : Response) :
    pulled cfg now seq index r c = c := by
  unfold pulled
  split
  · rename_i hw
    split
    · rename_i o e
      have := h o hw e
      split
      · rfl
      · rename_i hne
        simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', Bool.not_eq_false] at hne
        exact absurd ⟨hne.1.1, hne.1.2, hne.2⟩ this
    · rfl
  · rfl

/-- A part larger than `part_max` cuts its stream short. -/
theorem pulled_large {seq index : Nat} {c : Conn} {o : Outflow} (hw : c.written ≤ seq)
    (h : c.slots[seq - c.written]? = some (.stream o)) (hask : o.asking = true)
    (hi : o.index = index) (hst : o.state = .going) {r : Response} {d : ByteArray}
    (hp : Stream.part r = .data d) (hd : cfg.part_max < d.size) :
    (pulled cfg now seq index r c).slots = c.slots.set (seq - c.written)
      (.stream { o with asking := false, index := index + 1, state := .cut }) := by
  simp [pulled, hw, h, hask, hi, hst, hp, hd]

/-- A streamed response the system ended, at the front, writes what has come of it and then its
last chunk, and leaves. -/
theorem flushStream_ended {c : Conn} (hc : c.closed = false) {o : Outflow} {rest : List Slot}
    (hs : c.slots = .stream o :: rest) (hst : o.state = .ended) :
    (flushStream cfg now c).2
        = (if o.pending.isEmpty then [] else [.part c.written o.pending]) ++ [.write c.written lastChunk]
      ∧ (flushStream cfg now c).1.written = c.written + 1 ∧ (flushStream cfg now c).1.slots = rest := by
  unfold flushStream
  cases hp : o.pending.isEmpty <;> simp [hc, hs, hst, hp]

/-- A client that leaves ends the stream of events at the front, which writes its last chunk. -/
theorem step_ended_events {c : Conn} (hc : c.closed = false) {o : Outflow} {rest : List Slot}
    (hs : c.slots = .stream o :: rest) (he : o.events = true) (hst : o.state = .going) :
    .write c.written lastChunk ∈ (step cfg now c .ended).2 := by
  have hq : (quiet c).slots = .stream { o with state := .ended } :: rest.map (Slot.stop c.date) := by
    simp [quiet, hs, Slot.stop, hst, he]
  obtain ⟨hw, hsl, -, -, -, -, hcl⟩ := flush_eq now (quiet c)
  rcases e1 : flush now (quiet c) with ⟨c1, a1⟩
  rw [e1] at hw hsl hcl
  simp only [hq, flushSlots] at hw hsl
  have hc1 : c1.closed = false := by simpa [quiet] using hc ▸ hcl
  obtain ⟨hparts, -, -⟩ := flushStream_ended (cfg := cfg) (now := now) hc1 hsl rfl
  rcases e2 : flushStream cfg now c1 with ⟨c2, a2⟩
  rw [e2] at hparts
  simp only at hparts
  simp only [step, hc, Bool.false_eq_true, ↓reduceIte, advance, drain, e1, e2]
  simp [hparts, hw, quiet]

theorem advance_ending (now : Nat) {c : Conn} (h : c.ending = true) :
    (advance cfg now c).1.ending = true := by
  refine advance_of (Keeps fun c => c.ending = true) Keeps.trans
    (take_of (Keeps fun c => c.ending = true) Keeps.trans ?seen ?body ?stay ?settle ?refuse ?done ?begin
      ?upgrade) ?flush ?stream ?switch ?pump ?finish c h
  all_goals
    intros
    simp only [Keeps]
    intro hend
    try simp only [waitBody, settle, begin, beginUpgrade, flush, flushStream, flushSwitch, pump,
      finish]
    repeat' split
    all_goals simp_all

/-- Once `quiet` has run, streams end for good: no event makes the connection forget it. -/
theorem step_ending (now : Nat) {c : Conn} (h : c.ending = true) (e : Event) :
    (step cfg now c e).1.ending = true := by
  refine step_of (Keeps fun c => c.ending = true) Keeps.trans (fun c => advance_ending now)
    ?stay ?receive ?answer ?expire ?quiet ?close ?respond ?took ?pulled ?sent c e h
  all_goals
    intros
    simp only [Keeps]
    intro hend
    try simp only [receive, answer, expire, respond, took, pulled, settle, quiet]
    repeat' split
    all_goals simp_all

theorem advance_refused (now : Nat) {c : Conn} {s : Option Nat} (h : c.reading = false)
    (hs : c.refused = s) : (advance cfg now c).1.refused = s := by
  refine (advance_of (Keeps fun c => c.reading = false ∧ c.refused = s) Keeps.trans
    (take_of (Keeps fun c => c.reading = false ∧ c.refused = s) Keeps.trans ?seen ?body ?stay ?settle ?refuse
      ?done ?begin ?upgrade) ?flush ?stream ?switch ?pump ?finish c ⟨h, hs⟩).2
  all_goals
    intros
    simp only [Keeps]
    intro hk
    try simp only [waitBody, settle, begin, beginUpgrade, flush, flushStream, flushSwitch, pump,
      finish]
    repeat' split
    all_goals simp_all

/-- One that has stopped reading refuses nothing more: what it noted of its refusal, if it made
one, stays. Each refusal stops reading, so a connection makes at most one, and the loop counts
and logs it once. -/
theorem step_refused (now : Nat) {c : Conn} (h : c.reading = false) (e : Event) :
    (step cfg now c e).1.refused = c.refused := by
  refine (step_of (Keeps fun c' => c'.reading = false ∧ c'.refused = c.refused) Keeps.trans
    (fun c' hk => ⟨advance_quiet now c' hk.1, advance_refused now hk.1 hk.2⟩)
    ?stay ?receive ?answer ?expire ?quiet ?close ?respond ?took ?pulled ?sent c e ⟨h, rfl⟩).2
  all_goals
    intros
    simp only [Keeps]
    intro hk
    try simp only [receive, answer, expire, deadline, respond, took, pulled, settle, quiet]
    repeat' split
    all_goals simp_all

/-- A refusal is noted with its status as the refusal is made: by the reader, for the request at
the front of the bytes, or at a deadline, `408`. -/
theorem take_refused {c : Conn} {why : Refusal} (hc : c.closed = false) (hr : c.reading = true)
    (hi : c.inflow = none) (hl : c.slots.length < cfg.inflight_max) (hn : c.need ≤ c.buffer.size - c.pos)
    (hm : Remembers cfg c) (hu : upgradeHead? cfg c = none) (hs : streamHead? cfg c = none)
    (h : Request.read cfg.limits c.buffer c.pos = .refuse why) (fuel : Nat) :
    (take cfg now (fuel + 1) c).1.refused = some why.status := by
  have hmore : (look cfg c).2 = false := by
    cases hm' : (look cfg c).2
    · rfl
    · have := (look_more hm hm').2.2
      rw [h] at this
      cases this
  obtain ⟨seen, e⟩ := look_eq (cfg := cfg) c
  have hu' : upgradeHead? cfg (look cfg c).1 = none := by
    rw [e]
    exact (upgradeHead?_congr rfl rfl).trans hu
  have hs' : streamHead? cfg (look cfg c).1 = none := by
    rw [e]
    exact (streamHead?_congr rfl rfl).trans hs
  have h' : Request.read cfg.limits (look cfg c).1.buffer (look cfg c).1.pos = .refuse why := by
    rw [e]
    exact h
  simp [take, hc, hr, hi, Nat.not_le.mpr hl, Nat.not_lt.mpr hn, hmore, hu', hs', h']

theorem expire_refused {c : Conn} {t : Nat} (h : deadline cfg c = some t) (ht : t ≤ now)
    (hs : c.stage ≠ .idle) (hl : c.slots.length < cfg.inflight_max) :
    (expire cfg now c).refused = some 408 := by
  simp [expire, h, ht, hs, Nat.not_le.mpr hl]

/-- The server stopping records that streams end, as the client leaving does. -/
theorem step_stop_ending (now : Nat) {c : Conn} (hc : c.closed = false) :
    (step cfg now c .stop).1.ending = true ∧ (step cfg now c .ended).1.ending = true := by
  simp only [step, hc, Bool.false_eq_true, ↓reduceIte]
  exact ⟨advance_ending now rfl, advance_ending now rfl⟩

/-- After the server stops, a stream of events that opens at the front ends at once: it writes
its head and then its last chunk. -/
theorem step_responded_ending_events {c : Conn} (hc : c.closed = false) (hend : c.ending = true)
    {head : Request} {close : Bool} {rest : List Slot}
    (hs : c.slots = .opened head false close :: rest) {r : Response}
    (hm : Stream.mode? r = some .events) (hok : streamable close r = true) :
    .write c.written lastChunk ∈ (step cfg now c (.responded c.written r)).2 := by
  have hq : (respond c.written r c).slots
      = .stream { head, events := true, close, pending := streamHead close r c.date
                  after := head.header? "last-event-id", state := .ended } :: rest := by
    rw [respond_opens_ending (head := head) (close := close) (Nat.le_refl _) (by simp [hs]) hm hok
      hend]
    simp [hs]
  obtain ⟨hw, hsl, -, -, -, -, hcl⟩ := flush_eq now (respond c.written r c)
  rcases e1 : flush now (respond c.written r c) with ⟨c1, a1⟩
  rw [e1] at hw hsl hcl
  simp only [hq, flushSlots] at hw hsl
  have hc1 : c1.closed = false := by
    rw [hcl, respond_closed]
    exact hc
  obtain ⟨hparts, -, -⟩ := flushStream_ended (cfg := cfg) (now := now) hc1 hsl rfl
  rcases e2 : flushStream cfg now c1 with ⟨c2, a2⟩
  rw [e2] at hparts
  simp only at hparts
  simp only [step, hc, Bool.false_eq_true, ↓reduceIte, advance, drain, e1, e2]
  simp [hparts, hw, (respond_calm c.written r c).2.2.1]

/-- After the server stops, a stream of bytes that opens at the front is cut short at once: the
connection closes. -/
theorem step_responded_ending_bytes {c : Conn} (hc : c.closed = false) (hend : c.ending = true)
    {head : Request} {close : Bool} {rest : List Slot}
    (hs : c.slots = .opened head false close :: rest) {r : Response}
    (hm : Stream.mode? r = some .bytes) (hok : streamable close r = true) :
    .close ∈ (step cfg now c (.responded c.written r)).2
      ∧ (step cfg now c (.responded c.written r)).1.closed = true := by
  have hq : (respond c.written r c).slots
      = .stream { head, events := false, close, pending := streamHead close r c.date
                  after := head.header? "last-event-id", state := .cut } :: rest := by
    rw [respond_opens_ending (head := head) (close := close) (Nat.le_refl _) (by simp [hs]) hm hok
      hend]
    simp [hs]
  obtain ⟨-, hsl, -, -, -, -, hcl⟩ := flush_eq now (respond c.written r c)
  rcases e1 : flush now (respond c.written r c) with ⟨c1, a1⟩
  rw [e1] at hsl hcl
  simp only [hq, flushSlots] at hsl
  have hc1 : c1.closed = false := by
    rw [hcl, respond_closed]
    exact hc
  have hcut : .close ∈ (flushStream cfg now c1).2 ∧ (flushStream cfg now c1).1.closed = true := by
    unfold flushStream
    cases hp : (streamHead close r c.date).isEmpty <;> simp [hc1, hsl, hp]
  rcases e2 : flushStream cfg now c1 with ⟨c2, a2⟩
  rw [e2] at hcut
  obtain ⟨hclose, hc2⟩ := hcut
  have hc3 := (flush_eq now c2).2.2.2.2.2.2.trans hc2
  have hpump := pump_closed (cfg := cfg) (now := now) hc3
  rcases e5 : pump cfg now (flush now c2).1 with ⟨c5, a5⟩
  rw [e5] at hpump
  have hc6 := (flush_eq now c5).2.2.2.2.2.2.trans hpump
  have hc7 := (flush_eq now (flush now c5).1).2.2.2.2.2.2.trans hc6
  have hc8 : (finish (flush now (flush now c5).1).1).1.closed = true := by
    rcases finish_eq (flush now (flush now c5).1).1 with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> exact hc7
  simp only [step, hc, Bool.false_eq_true, ↓reduceIte, advance, drain, e1, e2,
    flushSwitch_closed hc3, take_closed hc3, e5, flushStream_closed hc6, flushSwitch_closed hc7]
  exact ⟨by simp [hclose], hc8⟩

/-- A streamed response going on, at the front, writes what has come of it; it asks for the next
part only when nothing written is unsent and no pull is with the system. -/
theorem flushStream_going {c : Conn} (hc : c.closed = false) {o : Outflow} {rest : List Slot}
    (hs : c.slots = .stream o :: rest) (hst : o.state = .going) :
    (∀ s b, .part s b ∈ (flushStream cfg now c).2 → s = c.written ∧ (b = o.pending ∨ b = heartbeatChunk))
      ∧ (∀ s k request, .pull s k request ∈ (flushStream cfg now c).2 →
          c.unsent = false ∧ o.pending.isEmpty ∧ o.asking = false ∧ s = c.written ∧ k = o.index
            ∧ request = Stream.pull o.head o.index o.after)
      ∧ (∀ s b, .write s b ∉ (flushStream cfg now c).2) := by
  unfold flushStream
  cases hp : o.pending.isEmpty <;> cases hu : c.unsent <;> cases ha : o.asking <;>
    simp [hc, hs, hst, hp, ha] <;> (repeat' split) <;> simp_all

/-- A stream not at the front writes nothing and asks for nothing. -/
theorem flushStream_other {c : Conn} (h : ∀ o rest, c.slots ≠ .stream o :: rest) :
    flushStream cfg now c = (c, []) := by
  unfold flushStream
  split
  · rfl
  · split
    · rename_i o rest hs
      exact absurd hs (h o rest)
    · rfl

/-- Of a body framed by its length, a piece is the bytes of the buffer from the connection's
position to where the piece ends, which is within what is left of the body; what is left after
it is the framing, and it is the last piece exactly when nothing is left. So the pieces of such a
body, one after another, are its bytes in order: the body the strict reader reads
(`Request.read` takes the `n` bytes after the head). -/
theorem gather_length {bytes : ByteArray} :
    ∀ {fuel pos taken left : Nat} {acc data : ByteArray} {stop : Nat}
      {framing : Inflow.Framing} {last : Bool}, 0 < left →
      Inflow.gather cfg bytes fuel pos taken (.length left) acc = .piece data stop framing last →
      pos ≤ stop ∧ stop ≤ pos + left ∧ data = acc ++ bytes.extract pos stop
        ∧ framing = .length (left - (stop - pos)) ∧ (last = true ↔ stop = pos + left)
  | 0, pos, taken, left, acc, data, stop, framing, last, hl, h => by
    simp only [Inflow.gather] at h
    split at h
    · cases h
    · cases h
      refine ⟨Nat.le_refl _, by omega, by simp, by simp, by simp; omega⟩
  | fuel + 1, pos, taken, left, acc, data, stop, framing, last, hl, h => by
    simp only [Inflow.gather, Inflow.next] at h
    by_cases hm0 : min (max 1 cfg.piece_max - acc.size) (min (bytes.size - pos) left) = 0
    · simp only [hm0, ↓reduceIte] at h
      split at h
      · cases h
      · cases h
        refine ⟨Nat.le_refl _, by omega, by simp, by simp, by simp; omega⟩
    · simp only [hm0, ↓reduceIte] at h
      split at h
      · cases h
        refine ⟨by omega, by omega, rfl, by simp, by simp; omega⟩
      · rename_i hnot
        have hlast : ¬ left = min (max 1 cfg.piece_max - acc.size) (min (bytes.size - pos) left) := by
          intro e
          apply hnot
          simp only [Bool.or_eq_true, decide_eq_true_eq]
          exact .inl e
        obtain ⟨h1, h2, h3, h4, h5⟩ := gather_length (by omega) h
        refine ⟨by omega, by omega, ?_, ?_, ?_⟩
        · rw [h3, ByteArray.append_assoc, ByteArray.extract_append_extract]
          congr 2 <;> omega
        · rw [h4]
          congr 1
          omega
        · rw [h5]
          omega

/-- A piece handed on is the next bytes of the body as `Inflow.gather` reads them at the
connection's position in its buffer, or the piece the system was too busy to take, offered
again; one at a time. -/
theorem pump_piece {c : Conn} {s k : Nat} {request : Request}
    (h : .piece s k request ∈ (pump cfg now c).2) :
    ∃ f, c.inflow = some f ∧ s = f.seq ∧ k = f.index
      ∧ ((f.asked = none ∧ ∃ data stop framing last,
            Inflow.gather cfg c.buffer (max 1 cfg.piece_max) c.pos f.taken f.framing .empty
              = .piece data stop framing last
            ∧ request = Stream.piece f.head k data last
            ∧ (pump cfg now c).1.inflow.bind (·.asked) = some (data, last))
        ∨ ∃ data last, f.asked = some (data, last) ∧ request = Stream.piece f.head k data last) := by
  unfold pump at h ⊢
  split at h
  · simp at h
  · rename_i f hf
    refine ⟨f, hf, ?_⟩
    split at h
    · simp at h
    · split at h
      · simp at h
      · split at h
        · rename_i data last ha
          split at h
          · simp only [List.mem_singleton, Action.piece.injEq] at h
            obtain ⟨rfl, rfl, rfl⟩ := h
            exact ⟨rfl, rfl, .inr ⟨data, last, ha, rfl⟩⟩
          · simp at h
        · rename_i ha
          dsimp only at h ⊢
          split at h
          · split at h <;> simp at h
          · simp at h
          · rename_i data stop framing last hg
            simp only [List.mem_append, List.mem_ite_nil_right, List.mem_singleton,
              Action.piece.injEq] at h
            rcases h with ⟨-, h⟩ | ⟨rfl, rfl, rfl⟩
            · cases h
            · refine ⟨rfl, rfl, .inl ⟨ha, data, stop, framing, last, hg, rfl, ?_⟩⟩
              repeat' split
              all_goals simp_all [settle]
              all_goals (split <;> rfl)

/-! What is written -/

private theorem fallback_writable (date : Option String := none) :
    (fallback date).writable = true := by
  have h1 : "X-Content-Type-Options".toLower = "x-content-type-options" := by
    rw [← String.toList_inj, String.toLower, String.toList_map]; decide
  have h2 : "Connection".toLower = "connection" := by
    rw [← String.toList_inj, String.toLower, String.toList_map]; decide
  have hns : (nosniff {}).all Response.wireKept = true := by
    simp only [nosniff, Response.header?, headerValue?, List.find?_nil, Option.map_none,
      Option.isSome_none, Bool.false_eq_true, ↓reduceIte, List.all_cons, List.all_nil,
      Response.wireKept, h1, Bool.and_true]
    decide
  have hcl : [("Connection", "close")].all Response.wireKept = true := by
    simp only [List.all_cons, List.all_nil, Response.wireKept, h2, Bool.and_true]
    decide
  have hdt := dated_wireKept date {}
  simp [fallback, Response.writable, Response.noBodyStatus, hns, hcl, hdt]

theorem sendable_writable (close : Bool) (r : Response) (date : Option String := none) :
    (sendable close r date).writable = true := by
  unfold sendable
  split
  · exact fallback_writable date
  · dsimp only
    split
    · assumption
    · exact fallback_writable date

/-- What a connection writes for a response to a request other than `HEAD` is read back by the
client's reader as that response, as soon as its last byte is there, whatever follows. -/
theorem read_encode (close : Bool) (r : Response) {limit : Nat} (date : Option String := none)
    (hlimit : (encode false close r date).size ≤ limit) (tail : ByteArray) (ended : Bool) :
    Response.read limit (encode false close r date ++ tail) ended
      = .done (some { sendable close r date with
          headers := (sendable close r date).wireOwnLowered
            ++ Response.lowered (sendable close r date).headers }) :=
  Response.read_wire (sendable_writable close r date) hlimit tail ended

/-- What is written for a response carries the date it is given, once, unless the response
has a `Date` of its own. -/
theorem sendable_date (close : Bool) (r : Response) {date : String} (hr : r.header? "date" = none)
    (hd : Response.kept ("Date", date) = true) :
    ("Date", date) ∈ (sendable close r (some date)).headers := by
  unfold sendable
  split
  · simp [fallback, dated, Response.header?, headerValue?, hd]
  · dsimp only
    split
    · simp [dated, hr, hd]
    · simp [fallback, dated, Response.header?, headerValue?, hd]

/-! Connections -/

/-- No more connections are open than the bound. -/
theorem Count.admit_le {n : Count} {connections_max : Nat} (h : n.count ≤ connections_max) :
    (n.admit connections_max).2.count ≤ connections_max := by
  unfold Count.admit
  split
  · rename_i hc
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hc
    exact hc.2
  · exact h

/-- None is taken while the server stops. -/
theorem Count.admit_stopping {n : Count} (h : n.stopping = true) (connections_max : Nat) :
    (n.admit connections_max).1 = false := by
  simp [Count.admit, h]

/-- Waking a front stream preserves the buffer bound invariant. -/
theorem wakeStream_bounded (c : Conn) (h : Bounded cfg c) : Bounded cfg c.wakeStream := by
  unfold wakeStream
  cases c.slots with
  | nil => exact h
  | cons s rest =>
    cases s with
    | stream o => dsimp only; split <;> exact h
    | _ => exact h

/-- Waking a front stream preserves what the connection remembers of its input buffer. -/
theorem wakeStream_remembers (c : Conn) (h : Remembers cfg c) : Remembers cfg c.wakeStream := by
  unfold wakeStream
  cases c.slots with
  | nil => exact h
  | cons s rest =>
    cases s with
    | stream o => dsimp only; split <;> exact h
    | _ => exact h

end Lanes.Http.Conn

namespace Lanes.Http.Stream

/-- A request whose headers' names are tokens, as every one a connection hands on from a client
(`Conn.run_handed`), is no piece and no pull. -/
theorem msg?_of_tokens {r : Request} (h : r.Tokens) : msg? r = none := by
  simp [msg?, h.lookup_colon (name := headName) (by decide)]

theorem msg?_piece (head : Request) {id index : Nat} (hid : id < 10 ^ 18)
    (hindex : index < 10 ^ 18) (data : ByteArray) (last : Bool) :
    msg? (tag (piece head index data last) id) = some (.piece id index data last) := by
  have hid : decimal? id.repr = some id := decimal?_toString hid
  have hindex : decimal? index.repr = some index := decimal?_toString hindex
  cases last <;> simp [msg?, tag, piece, List.lookup, headName, indexName, kindName, hid, hindex]

/-- A pull the server makes for a head read from a client is read as that pull: the client's
head names no event to resume after. -/
theorem msg?_pull {head : Request} (h : head.Tokens) {id index : Nat} (hid : id < 10 ^ 18)
    (hindex : index < 10 ^ 18) (after : Option String) :
    msg? (tag (pull head index after) id) = some (.pull id index after) := by
  have hid : decimal? id.repr = some id := decimal?_toString hid
  have hindex : decimal? index.repr = some index := decimal?_toString hindex
  have hafter : head.headers.lookup ":after" = none := h.lookup_colon (by decide)
  cases after <;>
    simp [msg?, tag, pull, List.lookup, headName, indexName, kindName, afterName, hid, hindex,
      hafter]

/-- An abort the server makes for a head entered under `id` reads back as `.abort id`. -/
theorem msg?_abort (head : Request) {id : Nat} (hid : id < 10 ^ 18) :
    msg? (tag (abort head) id) = some (.abort id) := by
  have hid : decimal? id.repr = some id := decimal?_toString hid
  simp [msg?, tag, abort, List.lookup, headName, kindName, hid]

end Lanes.Http.Stream
