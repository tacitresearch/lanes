/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Services.Redis.Conn

/-!
What the connection decides: when it closes it answers every command in flight `unknown`
(`Conn.fail_answers`); a reply goes to the oldest command in flight (`Conn.onValue_reply`); a command is sent only when the connection is open, with room, and has
a name, and is otherwise refused with the state unchanged (`Conn.submit_sent`,
`Conn.submit_refused`).
-/

@[expose] public section

namespace Lanes.Redis.Conn

variable (cfg : Config)

theorem fail_answers (c : Conn) (why : Closing) :
    (c.fail why).1.queue = [] ∧ (c.fail why).1.phase = .closed ∧
      ∀ id, Pending.command id ∈ c.queue → Action.reply id .unknown ∈ (c.fail why).2 := by
  refine ⟨rfl, rfl, fun id h => ?_⟩
  simp only [fail, List.mem_append, List.mem_filterMap]
  exact .inl ⟨_, h, rfl⟩

/-- A reply to a command goes to the oldest in flight; any other reply to a command is the
`unknown` of a connection that closes. -/
theorem onValue_reply (c : Conn) (v : Value) {id : Nat} {r : Reply}
    (h : Action.reply id r ∈ (onValue cfg c v).2) :
    (c.queue.head? = some (.command id) ∧ r = .value v) ∨ (.command id ∈ c.queue ∧ r = .unknown) := by
  have hfail : ∀ why, Action.reply id r ∈ (c.fail why).2 → .command id ∈ c.queue ∧ r = .unknown := by
    intro why h; simp only [fail, List.mem_append, List.mem_filterMap, List.mem_singleton] at h
    rcases h with ⟨a, ha, h⟩ | h
    · cases a <;> simp at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨ha, rfl⟩
    · cases h
  have hpush : ∀ items, Action.reply id r ∉ (onPush c items).2 := by
    intro items; unfold onPush; split <;> (try split) <;> simp
  cases hp : c.phase <;> cases v <;> simp only [onValue, hp] at h <;>
    first
    | (simp at h; done)
    | (exact absurd h (hpush _))
    | (right; exact hfail _ h)
    | (split at h <;> first | (simp at h; done) | (right; exact hfail _ h))
    | (rcases hq : c.queue with _ | ⟨x, xs⟩
       · right; simp only [hq] at h; exact hq ▸ hfail _ h
       · cases x with
         | command i =>
           left; simp only [hq, List.mem_singleton, Action.reply.injEq] at h
           obtain ⟨rfl, rfl⟩ := h; simp
         | subscription n =>
           simp only [hq] at h
           first
           | (simp at h; done)
           | (right; exact hq ▸ hfail _ h))

theorem submit_sent (c : Conn) (id : Nat) (command : Command) (hready : c.phase = .ready)
    (hname : command ≠ []) (hroom : c.queue.length < cfg.inflight_max) :
    submit cfg c id command = ({ c with queue := c.queue ++ [.command id] }, [.send (Command.encode command)]) := by
  simp [submit, hready, List.isEmpty_iff, hname, Nat.not_le.mpr hroom]

theorem submit_refused (c : Conn) (id : Nat) (command : Command)
    (h : ¬(c.phase = .ready ∧ command ≠ [] ∧ c.queue.length < cfg.inflight_max)) :
    ∃ why, submit cfg c id command = (c, [.reply id (.refused why)]) := by
  unfold submit
  by_cases hr : c.phase = .ready
  · by_cases hn : command.isEmpty
    · exact ⟨.invalid, by simp [hr, hn]⟩
    · have hl : cfg.inflight_max ≤ c.queue.length := by
        simp only [List.isEmpty_iff] at hn
        exact Nat.not_lt.mp fun hlt => h ⟨hr, hn, hlt⟩
      exact ⟨.busy, by simp [hr, hn, hl]⟩
  · exact ⟨.notReady, by simp [hr]⟩

end Lanes.Redis.Conn
