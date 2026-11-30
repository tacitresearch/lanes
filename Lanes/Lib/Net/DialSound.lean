/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Lib.Net.Dial

/-! Proofs of how a client's connection on a loop reaches its server (`Lanes/Lib/Net/Dial.lean`). -/

@[expose] public section

namespace Lanes.Dial

/-- A lookup that found an address is what a new connection goes to. -/
theorem resolved_found (before : Option α) (a : α) : resolved before (some a) = some a := rfl

/-- A lookup that found none leaves the address found before. -/
theorem resolved_none (before : Option α) : resolved before none = before := by
  cases before <;> rfl

/-- In every run of a name's lookups, a new connection goes to the address the last lookup that
found one found, and to none only before any did. -/
theorem Lookups.latest_run (events : List Lookup) : (events.foldl Lookups.step {}).Latest := by
  suffices ∀ l : Lookups, l.Latest → (events.foldl Lookups.step l).Latest from this _ rfl
  induction events with
  | nil => exact fun _ h => h
  | cons e es ih =>
    intro l h
    apply ih
    obtain ⟨found⟩ := e
    cases found with
    | none => simpa [Lookups.step, Lookups.Latest, resolved_none] using h
    | some a => simp [Lookups.step, Lookups.Latest, resolved]

/-- Bytes the socket reads while the handshake runs go to the handshake, and never to the
connection as they came. -/
theorem route_shaking : route .shaking = .handshake := rfl

/-- The connection is told `secured` only by a handshake's end. -/
theorem shaken_up {s : Shake} : shaken s = .up ↔ s = .done := by
  cases s <;> simp [shaken]

theorem Dialing.sound_start : ({} : Dialing).Sound := by
  simp [Dialing.Sound]

theorem Dialing.sound_step (d : Dialing) (event : DialEvent) (h : d.Sound) :
    (d.step event).Sound := by
  obtain ⟨once, up, failed, clear, asked, shook, before⟩ := h
  obtain ⟨phase, ask, secured, insecure, clearAfter, shook'⟩ := d
  simp only at once up failed clear asked shook before
  cases event with
  | ask made =>
    cases ask <;> cases phase <;> cases made <;>
      simp_all [Dialing.step, Dialing.Sound, Dialing.enter, begin] <;> omega
  | read =>
    cases ask <;> cases phase <;>
      simp_all [Dialing.step, Dialing.Sound, route]
  | shake s =>
    cases ask <;> cases phase <;> cases s <;>
      simp_all [Dialing.step, Dialing.Sound, Dialing.enter, shaken] <;> omega

/-- In every run of a connection's TLS, it is told `secured` or `insecure` once at most,
`secured` only once the handshake is done, `insecure` once a session was not made or its
handshake failed, and it is never given the socket's bytes as they
came once it asked for TLS. -/
theorem Dialing.sound_run (events : List DialEvent) : (events.foldl Dialing.step {}).Sound := by
  suffices ∀ d : Dialing, d.Sound → (events.foldl Dialing.step d).Sound from this _ sound_start
  induction events with
  | nil => exact fun _ h => h
  | cons e es ih => exact fun d h => ih _ (Dialing.sound_step d e h)

end Lanes.Dial
