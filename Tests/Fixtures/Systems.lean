/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lanes

/-! Systems the tests of actors on cores run: a flood of messages, an actor with a timer that
rests, and a fan out to actors that hash. -/

namespace Tests.Systems

open Lanes

/-- Each actor sends itself notes and the other pings, which it answers with pongs. -/
inductive FloodMsg where
  | burst (n : Nat)
  | ping
  | pong
  | note
  deriving DecidableEq, Repr, Hashable

abbrev floodSig : Signature where
  Id := Fin 2
  Msg _ := FloodMsg
  In := Fin 2 × Nat

def flooder (self : Fin 2) : floodSig.Actor self (Nat × Nat) where
  init := (0, 0)
  step s
    | .burst n =>
      (s, (List.replicate n (.send self .note)) ++ (List.replicate n (.send (self + 1) .ping)))
    | .ping => (s, [.send (self + 1) .pong])
    | .pong => ((s.1, s.2 + 1), [])
    | .note => ((s.1 + 1, s.2), [])
  recover s := (s, [])

abbrev flood : System floodSig where
  State _ := Nat × Nat
  actor := flooder
  accept x := ⟨x.1, .burst x.2⟩

inductive ClockMsg where
  | echo (n : Nat)
  | arm (delay_ms : Nat)
  | disarm
  | tick
  deriving DecidableEq, Repr, Hashable

abbrev clockSig : Signature where
  Id := Unit
  Msg _ := ClockMsg
  In := ClockMsg
  Out := Nat

def tickOutput : Nat := 1000

def resting : clockSig.Actor () Nat where
  init := 0
  step s
    | .arm delay_ms => (s, [.after delay_ms .tick])
    | .tick => (s + 1, [.emit tickOutput])
    | _ => (s, [])
  recover s := (s, [])
  fresh s := s == 0
  fresh_recover _ h := by simp_all

abbrev restingSystem : System clockSig where
  State _ := Nat
  actor _ := resting
  accept x := ⟨(), x⟩

def mix : Nat → UInt64 → UInt64
  | 0, h => h
  | n + 1, h => mix n (mixHash h n.toUInt64)

abbrev fanSig : Signature where
  Id := Fin 17
  Msg _ := Nat × Nat
  In := Nat × Nat
  Out := Fin 17 × UInt64

/-- Actor 0 sends `(width, rounds)` on to actors 1 to `width`; the others hash `rounds` times. -/
abbrev fan : System fanSig where
  State _ := UInt64
  actor i := {
    init := 0
    step := fun s (width, rounds) =>
      if i = 0 then (s, (List.range width).map fun j => .send (Fin.ofNat 17 (j + 1)) (0, rounds))
      else
        let h := mix rounds (s + 1)
        (h, [.emit (i, h)]) }
  accept x := ⟨0, x⟩

end Tests.Systems
