/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Core.Inspect
public import Lanes.Db.Model

/-!
# The relay: the system of an application whose logic is a handler

An application whose requests are each one transaction of a `Handler Q A` needs no actor of its
own. `Relay.system Q A` is one actor that keeps nothing. It sends each request to the store as a
call under the request's own id, and answers with what the store answered: the answer of a call
that committed, that a call failed, or that its result is not known. `relay` is all it does. `Relay.port Q A` tells the store which outputs are calls and which inputs answer them.

The actor keeps nothing, so a restart forgets nothing. Theorems: `Lanes/Db/RelaySound.lean`,
and of the direct path behind the gate `Lanes/Web/Http/DirectSound.lean`.
-/

@[expose] public section

namespace Lanes.Db.Relay

inductive In (Q A : Type) where
  /-- A request, numbered by the server. -/
  | request (id : Nat) (q : Q)
  | store (reply : Reply A)
  deriving DecidableEq, Repr, Hashable

inductive Out (Q A : Type) where
  | call (c : Call Q)
  | answered (id : Nat) (a : A)
  /-- The store failed the request, which did not take effect. -/
  | failed (id : Nat)
  /-- The store's answer is not known: the request may or may not have taken effect. -/
  | unknown (id : Nat)
  deriving DecidableEq, Repr, Hashable

variable (Q A : Type) [DecidableEq Q] [DecidableEq A]

abbrev sig : Signature where
  Id := Unit
  Msg _ := In Q A
  In := In Q A
  Out := Out Q A

variable {Q A}

/-- The output an input is answered with. -/
def relay : In Q A → Out Q A
  | .request id q => .call ⟨id, q⟩
  | .store ⟨id, .committed a⟩ => .answered id a
  | .store ⟨id, .failed _⟩ => .failed id
  | .store ⟨id, .unknown⟩ => .unknown id

variable (Q A)

def front : (sig Q A).Actor () Unit where
  init := ()
  step _ x := ((), [.emit (relay x)])

abbrev system : System (sig Q A) where
  State _ := Unit
  actor _ := front Q A
  accept x := ⟨(), x⟩

/-- How the store sees the relay: its calls, and the inputs that answer them. -/
def port : Port (sig Q A) Q A where
  call
    | .call c => some c
    | _ => none
  reply r := .store r
  replied
    | .store r => some r
    | _ => none

instance [Repr Q] [Hashable Q] [Repr A] [Hashable A] : (sig Q A).Inspect := {}

instance : (system Q A).Inspect := {}

end Lanes.Db.Relay
