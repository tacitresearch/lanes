/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Lib.Mail.Smtp

/-!
What the SMTP client decides, of every step:

- a credential is sent only on a connection whose TLS was up before the step
  (`Conn.step_secret`), whatever the configuration;
- with TLS configured, nothing but `EHLO`, `STARTTLS` and `QUIT` is sent before TLS is up
  (`Conn.step_private`, under `Conn.Inv`, which every session keeps: `Conn.start_inv`,
  `Conn.step_inv`);
- `uncertain` is answered only once the message and its end were sent (`Conn.step_uncertain`),
  `sent` only to a `250` after them (`Conn.step_sent`), and after them a message is said not sent
  only when the server refused it (`Conn.step_failed_content`);
- what `DATA` sends reads back, as a server reads it (§4.5.2), as the message's lines
  (`Smtp.dataLines_stuff`).
-/

@[expose] public section

namespace Lanes.Smtp

open Lanes.Mail

namespace Conn

variable {cfg : Config} {env : Envelope} {body : Content}

/-! ## What each helper sends -/

theorem finish_sends {c : Conn} {a : Answer} {cmd : Command} (h : Action.send cmd ∈ (finish c a).2) :
    cmd = .quit := by
  simp [finish] at h; exact h

theorem abort_sends {c : Conn} {f : Failure} {why : String} {cmd : Command}
    (h : Action.send cmd ∈ (abort c f why).2) : False := by
  unfold abort at h; split at h <;> simp at h

theorem refuse_sends {c : Conn} {r : Reply} {cmd : Command} (h : Action.send cmd ∈ (refuse c r).2) :
    cmd = .quit := by
  unfold refuse at h; split at h <;> exact finish_sends h

theorem go_sends {c : Conn} {p : Phase} {cmd cmd' : Command} (h : Action.send cmd' ∈ (go c p cmd).2) :
    cmd' = cmd := by
  simp [go] at h; exact h

/-! ## Credentials only over TLS -/

theorem reply_secret {c : Conn} {r : Reply} {cmd : Command}
    (h : Action.send cmd ∈ (reply cfg env body c r).2) (hs : cmd.secret = true) : c.secured = true := by
  cases hp : c.phase <;>
    simp only [reply, hp, hello, secret, mailFrom, refuse, abort, finish, go] at h <;>
    (repeat' split at h) <;> simp_all [Command.secret]

theorem received_secret {c : Conn} {bytes : List UInt8} {cmd : Command}
    (h : Action.send cmd ∈ (received cfg env body c bytes).2) (hs : cmd.secret = true) :
    c.secured = true := by
  simp only [received] at h
  split at h
  · simp at h
  · exact (abort_sends h).elim
  · split at h
    · simp at h
    · exact (abort_sends h).elim
    · split at h
      · exact reply_secret (c := { c with buffer := [] }) h hs
      · exact (abort_sends h).elim

/-- A credential is sent only on a connection whose TLS was up before the step. -/
theorem step_secret {c : Conn} {e : Event} {cmd : Command}
    (h : Action.send cmd ∈ (step cfg env body c e).2) (hs : cmd.secret = true) : c.secured = true := by
  cases e with
  | received bytes => exact received_secret h hs
  | secured =>
    simp only [step] at h
    split at h
    · simp at h
    · cases go_sends h; simp [Command.secret] at hs
    · exact (abort_sends h).elim
  | insecure why => exact (abort_sends h).elim
  | ended => exact (abort_sends h).elim

/-! ## Nothing but `EHLO`, `STARTTLS` and `QUIT` before TLS -/

/-- Past `EHLO`, TLS is up, unless the configuration has none. -/
def Inv (cfg : Config) (c : Conn) : Prop :=
  c.phase.past = true → cfg.security = .none ∨ c.secured = true

theorem start_inv : Inv cfg (start cfg).1 := by
  unfold start Inv
  split <;> simp [Phase.past]

theorem abort_inv {c : Conn} {f : Failure} {why : String} (hc : Inv cfg c) :
    Inv cfg (abort c f why).1 := by
  unfold abort; split <;> simp_all [Inv, Phase.past]

theorem reply_inv {c : Conn} {r : Reply} (hc : Inv cfg c) : Inv cfg (reply cfg env body c r).1 := by
  unfold Inv at hc ⊢
  cases hp : c.phase <;>
    simp only [reply, hp, hello, secret, mailFrom, refuse, abort, finish, go] <;>
    (repeat' split) <;> simp_all [Phase.past] <;>
    cases hs : cfg.security <;> simp_all

theorem received_inv {c : Conn} {bytes : List UInt8} (hc : Inv cfg c) :
    Inv cfg (received cfg env body c bytes).1 := by
  simp only [received]
  split
  · exact hc
  · exact abort_inv hc
  · split
    · exact hc
    · exact abort_inv hc
    · split
      · exact reply_inv (c := { c with buffer := [] }) hc
      · exact abort_inv hc

/-- Every step keeps `Inv`. -/
theorem step_inv {c : Conn} (e : Event) (hc : Inv cfg c) : Inv cfg (step cfg env body c e).1 := by
  cases e with
  | received bytes => exact received_inv hc
  | secured =>
    simp only [step]
    split
    · simp [Inv, Phase.past]
    · simp [Inv, go, Phase.past]
    · exact abort_inv hc
  | insecure why => exact abort_inv hc
  | ended => exact abort_inv hc

theorem reply_private {c : Conn} {r : Reply} {cmd : Command} (hc : Inv cfg c)
    (h : Action.send cmd ∈ (reply cfg env body c r).2) (hp : cmd.public = false) :
    cfg.security = .none ∨ c.secured = true := by
  unfold Inv at hc
  cases hph : c.phase <;>
    simp only [reply, hph, hello, secret, mailFrom, refuse, abort, finish, go] at h <;>
    (repeat' split at h) <;> simp_all [Command.public, Phase.past] <;>
    cases hs : cfg.security <;> simp_all

/-- With TLS configured, nothing but `EHLO`, `STARTTLS` and `QUIT` is sent before TLS is up. -/
theorem step_private {c : Conn} {e : Event} {cmd : Command} (hc : Inv cfg c)
    (h : Action.send cmd ∈ (step cfg env body c e).2) (hp : cmd.public = false) :
    cfg.security = .none ∨ c.secured = true := by
  cases e with
  | received bytes =>
    simp only [step, received] at h
    split at h
    · simp at h
    · exact (abort_sends h).elim
    · split at h
      · simp at h
      · exact (abort_sends h).elim
      · split at h
        · exact reply_private (c := { c with buffer := [] }) hc h hp
        · exact (abort_sends h).elim
  | secured =>
    simp only [step] at h
    split at h
    · simp at h
    · cases go_sends h; simp [Command.public] at hp
    · exact (abort_sends h).elim
  | insecure why => exact (abort_sends h).elim
  | ended => exact (abort_sends h).elim

/-! ## Whether the message was sent -/

theorem abort_answers {c : Conn} {f : Failure} {why : String} {a : Answer}
    (h : Action.answer a ∈ (abort c f why).2) :
    (c.phase = .content ∧ a = .uncertain why) ∨ (c.phase ≠ .content ∧ a = .failed f) := by
  unfold abort at h; split at h <;> simp_all

/-- `uncertain` is answered only once the message and its end were sent. -/
theorem step_uncertain {c : Conn} {e : Event} {why : String}
    (h : Action.answer (.uncertain why) ∈ (step cfg env body c e).2) : c.phase = .content := by
  cases e <;> cases hp : c.phase <;>
    simp only [step, received, reply, hp, hello, secret, mailFrom, refuse, abort, finish, go,
      Phase.stage] at h <;>
    (repeat' split at h) <;> simp_all

/-- `sent` is answered only to a `250` after the message's end. -/
theorem step_sent {c : Conn} {e : Event} {r : Reply}
    (h : Action.answer (.sent r) ∈ (step cfg env body c e).2) : c.phase = .content ∧ r.code = 250 := by
  cases e <;> cases hp : c.phase <;>
    simp only [step, received, reply, hp, hello, secret, mailFrom, refuse, abort, finish, go,
      Phase.stage] at h <;>
    (repeat' split at h) <;> simp_all

/-- Once the message and its end were sent, it is said not sent only when the server refused it. -/
theorem step_failed_content {c : Conn} {e : Event} {f : Failure} (hc : c.phase = .content)
    (h : Action.answer (.failed f) ∈ (step cfg env body c e).2) : ∃ r, f = .refused .content r := by
  cases e <;>
    simp only [step, received, reply, hc, abort, finish] at h <;>
    (repeat' split at h) <;> simp_all

/-- The message is sent once, after `DATA`'s `354`, and the session then waits for its end's
reply. -/
theorem step_content {c : Conn} {e : Event} {b : Content}
    (h : Action.send (.content b) ∈ (step cfg env body c e).2) :
    c.phase = .data ∧ (step cfg env body c e).1.phase = .content := by
  cases e <;> cases hp : c.phase <;>
    simp only [step, received, reply, hp, hello, secret, mailFrom, refuse, abort, finish, go,
      Phase.stage] at h ⊢ <;>
    (repeat' split at h) <;> simp_all

end Conn

/-! ## Dot-stuffing -/

theorem takeLine_append {l rest : List UInt8} (hl : 10 ∉ l) :
    takeLine (l ++ 10 :: rest) = some (l, rest) := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    have hb : b ≠ 10 := fun e => hl (e ▸ List.mem_cons_self ..)
    have ih := ih (fun h => hl (List.mem_cons_of_mem b h))
    simp only [List.cons_append, takeLine, ih, Option.map_some]

theorem dropCr_append (l : List UInt8) : dropCr (l ++ [13]) = l := by
  simp [dropCr]

/-- A line as `stuff` writes it. -/
def dotted (l : List UInt8) : List UInt8 := if l.head? = some 46 then 46 :: l else l

theorem stuff_cons (l : List UInt8) (ls : List (List UInt8)) :
    stuff (l :: ls) = dotted l ++ 13 :: 10 :: stuff ls := by
  simp [stuff, dotted]

theorem dotted_ne {l : List UInt8} : dotted l ≠ [46] := by
  unfold dotted
  split
  · rename_i h
    cases l with
    | nil => simp at h
    | cons b rest => simp
  · rename_i h
    intro e
    subst e
    simp at h

theorem undot_dotted (l : List UInt8) :
    (if (dotted l).head? = some 46 then (dotted l).tail else dotted l) = l := by
  unfold dotted
  split <;> simp_all

theorem mem_dotted {l : List UInt8} {b : UInt8} (h : b ∈ dotted l) (hb : b ≠ 46) : b ∈ l := by
  unfold dotted at h
  split at h
  · simp only [List.mem_cons] at h
    rcases h with h | h
    · exact absurd h hb
    · exact h
  · exact h

/-- What `DATA` sends is read by a server, line by line up to the line `.`, as the message's
lines. -/
theorem dataLines_stuff : ∀ (lines : List (List UInt8)), (∀ l ∈ lines, 13 ∉ l ∧ 10 ∉ l) →
    ∀ fuel, lines.length < fuel → dataLines fuel (stuff lines) = some lines
  | [], _, fuel, hf => by
    cases fuel with
    | zero => simp at hf
    | succ n => simp [stuff, dataLines, takeLine, dropCr]
  | l :: ls, h, fuel, hf => by
    cases fuel with
    | zero => simp at hf
    | succ n =>
      have h10 : 10 ∉ dotted l ++ [13] := by
        intro m
        rcases List.mem_append.mp m with m | m
        · exact (h l (List.mem_cons_self ..)).2 (mem_dotted m (by decide))
        · simp at m
      have hrest := dataLines_stuff ls (fun x hx => h x (List.mem_cons_of_mem l hx)) n
        (by simp at hf; omega)
      rw [stuff_cons]
      have e : dotted l ++ 13 :: 10 :: stuff ls = (dotted l ++ [13]) ++ 10 :: stuff ls := by simp
      rw [e]
      simp only [dataLines, takeLine_append h10, dropCr_append, dotted_ne, ite_false, hrest,
        Option.map_some, undot_dotted]

end Lanes.Smtp
