/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Web.Http.Streaming

/-! Proofs of what a core does with a connection's responses that stream (`Lanes/Web/Http/Streaming.lean`). -/

@[expose] public section

namespace Lanes.Http.Streaming

/-- A stream's head, once entered, is what its pulls are tagged with. -/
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

/-- A pull of a stream whose head entered with `id` is asked under `id`, with its head and the
event it comes after as the connection gave them. -/
theorem ask_pull {heads : Heads} {seq index id : Nat} {head : Request} {after : Option String}
    (h : heads.lookup seq = some id) :
    ask heads (.pull seq index head after) = .pull seq index id head after := by
  simp [ask, h]

theorem ask_submit (heads : Heads) (seq : Nat) (request : Request) :
    ask heads (.submit seq request) = .front seq request := rfl

/-- The answer to a pull is told as the answer to that pull of that request. -/
theorem event_pull (seq index : Nat) (part : Stream.Part) :
    (Kind.pull index).event seq part = .pulled seq index part := rfl

theorem event_whole (seq : Nat) (r : Response) : Kind.whole.event seq r = .answered seq r := rfl

/-- The connection is told `sent` only once the socket has taken every byte written. -/
theorem sentDue_taken {unsent : Bool} {out sent : Nat} (h : sentDue unsent out sent = true) :
    out ≤ sent := by
  simp only [sentDue, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.2

/-- And it is told then, when it waits for it. -/
theorem sentDue_of {out sent : Nat} (h : out ≤ sent) : sentDue true out sent = true := by
  simp [sentDue, h]

/-- A stream at the front other than the one held takes its place, and the one held is closed:
no wake of the stream that ended reaches the connection, and none of the next is lost. -/
theorem frontStream_replaces {id old : Nat} (h : old ≠ id) :
    frontStream (some id) (some old) = some (id, some old) := by
  simp [frontStream, h]

/-- The stream held stays, and nothing is closed, while it is the one at the front or the front's
head is not known. -/
theorem frontStream_keeps (id : Nat) :
    frontStream (some id) (some id) = some (id, none) ∧ frontStream none (some id) = some (id, none) := by
  simp [frontStream]

end Lanes.Http.Streaming
