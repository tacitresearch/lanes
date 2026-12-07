/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Web.Http.Streaming

/-! Proofs of what a core does with a connection's requests that stream (`Lanes/Web/Http/Streaming.lean`). -/

@[expose] public section

namespace Lanes.Http.Streaming

/-- A stream's head, once entered, is what its pieces and pulls are tagged with. -/
theorem Heads.lookup_enter (heads : Heads) (written seq id : Nat) :
    (heads.enter written seq id).lookup seq = some id := by
  simp [Heads.enter]

/-- The heads keep only the new one and those of requests not yet written. -/
theorem Heads.mem_enter {heads : Heads} {written seq id : Nat} {e : Nat × Nat}
    (h : e ∈ heads.enter written seq id) : e = (seq, id) ∨ written ≤ e.1 := by
  simp only [Heads.enter, List.mem_cons, List.mem_filter, decide_eq_true_eq] at h
  rcases h with h | ⟨_, h⟩
  · exact .inl h
  · exact .inr h

/-- A head of a request not yet written is kept when another stream's head enters. -/
theorem Heads.mem_enter_of {heads : Heads} {written seq id : Nat} {e : Nat × Nat}
    (h : e ∈ heads) (hw : written ≤ e.1) : e ∈ heads.enter written seq id := by
  simp [Heads.enter, h, hw]

/-- What the gate took for a stream's head is kept under the id it entered with. -/
theorem Heads.after_head (heads : Heads) (written id seq : Nat) (request : Request) :
    (heads.after written id (.enter seq request)).lookup seq = some id :=
  Heads.lookup_enter heads written seq id

/-- A pull of a stream whose head entered with `id` is asked under `id`, with its head and the
event it comes after as the connection gave them. -/
theorem ask_pull {heads : Heads} {seq index id : Nat} {head : Request} {after : Option String}
    (h : heads.lookup seq = some id) :
    ask heads (.pull seq index head after) = .pull seq index id head after := by
  simp [ask, h]

/-- A piece likewise, with its bytes and whether it is the last. -/
theorem ask_piece {heads : Heads} {seq index id : Nat} {head : Request} {data : ByteArray}
    {last : Bool} (h : heads.lookup seq = some id) :
    ask heads (.piece seq index head data last) = .piece seq index id head data last := by
  simp [ask, h]

/-- An abort of an open stream whose head entered with `id` is told under `id`. -/
theorem ask_abort {heads : Heads} {seq id : Nat} {head : Request}
    (h : heads.lookup seq = some id) :
    ask heads (.abort seq head) = .abort id := by
  simp [ask, h]

theorem ask_begin (heads : Heads) (seq : Nat) (request : Request) :
    ask heads (.begin seq request) = .enter seq request := rfl

theorem ask_submit (heads : Heads) (seq : Nat) (request : Request) :
    ask heads (.submit seq request) = .front seq request := rfl

/-- The answer to a pull is told as the answer to that pull of that request. -/
theorem event_pull (seq index : Nat) (r : Response) :
    (Kind.pull index).event seq r = .pulled seq index r := rfl

theorem event_piece (seq index : Nat) (r : Response) :
    (Kind.piece index).event seq r = .took seq index r := rfl

theorem event_head (seq : Nat) (r : Response) : Kind.head.event seq r = .responded seq r := rfl

theorem event_whole (seq : Nat) (r : Response) : Kind.whole.event seq r = .answered seq r := rfl

/-- The connection is told `sent` only once the socket has taken every byte written. -/
theorem sentDue_taken {unsent : Bool} {out sent : Nat} (h : sentDue unsent out sent = true) :
    out ≤ sent := by
  simp only [sentDue, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.2

/-- And it is told then, when it waits for it. -/
theorem sentDue_of {out sent : Nat} (h : out ≤ sent) : sentDue true out sent = true := by
  simp [sentDue, h]

/-- A request that may switch, answered `101`, hands its connection to the protocol with what was
read after its head. -/
theorem switches_switch {wants : Request → Bool} {seq : Nat} {head : Request} {r : Response}
    {rest : ByteArray} (hw : wants head = true) (h101 : r.status = 101) :
    switches wants (.switch seq head r rest) = some (head, r, rest) := by
  simp [switches, hw, h101]

/-- Only a handing over switches: no other action of a connection gives it to a protocol. -/
theorem switches_some {wants : Request → Bool} {a : Conn.Action} {x : Request × Response × ByteArray}
    (h : switches wants a = some x) :
    ∃ seq, a = .switch seq x.1 x.2.1 x.2.2 ∧ wants x.1 = true ∧ x.2.1.status = 101 := by
  cases a <;> simp [switches] at h
  rename_i seq head r rest
  obtain ⟨⟨hw, h101⟩, rfl⟩ := h
  exact ⟨seq, rfl, hw, h101⟩

end Lanes.Http.Streaming
