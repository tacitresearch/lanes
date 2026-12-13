/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lanes.Check
import Shop.Jobs

/-!
The charge worker's send decision (`Shop.Config.send`) beside a Stripe whose idempotency keys
expire, with time.

`World.now_ms` is Stripe's clock. Stripe forgets a key no earlier than `Stripe.keyLifetime_ms`
after it first took a request under it, and a request under a forgotten key is a payment of its
own. The shop reads clocks of its own: the stamp of an order when it is placed, and the worker's
clock when it decides an attempt. `skew` bounds how far each reading is from Stripe's clock at
the moment it counts: when the order is placed, and when Stripe receives the request the
reading decided, so it takes in the request's time on the way.

A payment is a key Stripe first took a request under (`World.keys`), kept or forgotten. The job
of an order's charge has the order's id and runs once, so its attempts are all of run
`⟨order, 0⟩` (`Shop.addOrder`).
-/

namespace Shop.Expiry

open Lanes Lanes.Db Lanes.Db.Jobs Lanes.Check

/-- A key Stripe first took a request under at `at_ms` by its clock, which made the payment of
`work`. Not `kept`, a request under it is a payment of its own. -/
structure Key where
  key : String
  work : Charge
  at_ms : Nat
  kept : Bool
  deriving DecidableEq, Repr, Hashable

structure World where
  /-- Stripe's clock. -/
  now_ms : Nat := 0
  /-- The charges of the orders placed, each with the shop's stamp of its placing. -/
  placed : List Charge := []
  keys : List Key := []
  /-- The orders with an attempt given up. -/
  unsent : List Int64 := []
  deriving DecidableEq, Repr, Hashable

inductive Step where
  /-- Stripe's clock moves on to `now_ms`. -/
  | tick (now_ms : Nat)
  /-- An order is placed, with its charge stamped by the shop's clock. -/
  | place (charge : Charge)
  /-- An attempt of a charge, decided at `read_ms` by the worker's clock. -/
  | attempt (charge : Charge) (read_ms : Nat)
  /-- Stripe forgets a key it has kept its lifetime. -/
  | forget (key : String)
  deriving DecidableEq, Repr, Hashable

/-- Whether a reading of the shop's clock is within `skew` of Stripe's. -/
def near (skew read_ms now_ms : Nat) : Bool := read_ms ≤ now_ms + skew && now_ms ≤ read_ms + skew

/-- The call of an attempt of a charge: under run 0 of the job of its order's id. -/
def call (c : Charge) : Lease.Call Charge := ⟨⟨c.order, 0⟩, c⟩

/-- Stripe forgets `key` where it has kept it its lifetime. -/
def forget (key : String) (now_ms : Nat) (k : Key) : Key :=
  if k.key = key ∧ k.at_ms + Stripe.keyLifetime_ms ≤ now_ms then { k with kept := false } else k

/-- The state after a step, or none where it may not be taken. `send` is the worker's decision
(`Config.send`). -/
def step (send : Lease.Call Charge → Nat → Send) (skew : Nat) (s : World) : Step → Option World
  | .tick now_ms => if s.now_ms < now_ms then some { s with now_ms } else none
  | .place c =>
    if near skew c.placed_ms.toNatClampNeg s.now_ms ∧ ∀ p ∈ s.placed, p.order ≠ c.order then
      some { s with placed := c :: s.placed }
    else none
  | .attempt c read_ms =>
    if c ∈ s.placed ∧ near skew read_ms s.now_ms then
      match send (call c) read_ms with
      | .send key _ =>
        if s.keys.any fun k => k.kept && k.key == key then some s
        else some { s with keys := ⟨key, c, s.now_ms, true⟩ :: s.keys }
      | .giveUp _ => some { s with unsent := if c.order ∈ s.unsent then s.unsent else c.order :: s.unsent }
    else none
  | .forget key =>
    if s.keys.any fun k => k.kept && k.key == key && decide (k.at_ms + Stripe.keyLifetime_ms ≤ s.now_ms)
    then some { s with keys := s.keys.map (forget key s.now_ms) }
    else none

/-- The shop's attempts beside Stripe, taking of the steps `offer` names those that may be
taken. -/
def machine (send : Lease.Call Charge → Nat → Send) (skew : Nat) (offer : World → List Step) :
    Machine World Step where
  init := [{}]
  next s := (offer s).filterMap fun l => (step send skew s l).map (l, ·)

/-- The payments Stripe made for `order`. -/
def payments (s : World) (order : Int64) : List Key := s.keys.filter (·.work.order == order)

end Shop.Expiry
