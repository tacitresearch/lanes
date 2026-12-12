import Lanes
import Lanes.Check
import Lanes.Testing
import Proofs.Expiry

/-! The charge worker's send decision beside a Stripe whose keys expire, at and one past the bound on the clocks' skew. -/

namespace Shop.ExpiryTests

open Lanes Lanes.Db Lanes.Check Shop Shop.Expiry

def config : Shop.Config := {}

def hour : Nat := 3600 * 1000

/-- The greatest skew `Shop.Expiry.charged_at_most_once` takes with `config`: six hours. -/
def skew_max : Nat := (Stripe.keyLifetime_ms - config.key_ms) / 2

/-- The times Stripe's clock moves through: around the key's time by the shop's clock under
either skew, and around the key's lifetime at Stripe. -/
def times : List Nat :=
  [6 * hour, 12 * hour, 18 * hour - 1, 18 * hour, 18 * hour + 1, 24 * hour - 1, 24 * hour,
    24 * hour + 1, 30 * hour, 36 * hour]

/-- What the shop's clock may read at `now_ms`: Stripe's time, or as far from it as `skew`. -/
def readings (skew now_ms : Nat) : List Nat := [now_ms - skew, now_ms, now_ms + skew].eraseDups

def offer (skew : Nat) (orders : List Int64) (s : World) : List Step :=
  times.map .tick
    ++ orders.flatMap (fun order => (readings skew s.now_ms).map fun r => .place ⟨order, 5, Int64.ofNat r⟩)
    ++ s.placed.flatMap (fun c => (readings skew s.now_ms).map fun r => .attempt c r)
    ++ s.keys.map (.forget ·.key)

/-- An attempt that is always sent: the worker without its guard. -/
def unguarded (call : Lease.Call Charge) (_ : Nat) : Send :=
  .send (Stripe.jobKey config.name call.run) (config.create call.work)

def twice (s : World) : Bool := s.placed.any fun c => (payments s c.order).length ≥ 2

def claims : List (Check.Property World) :=
  [ .always "no order is charged twice" fun s => !twice s,
    .sometimes "an order is charged" fun s => s.keys.length ≥ 1,
    .sometimes "Stripe forgets a key, and its order is still charged once" fun s =>
      s.keys.any (!·.kept) && !twice s,
    .sometimes "an attempt past its key's time is given up" fun s => !s.unsent.isEmpty,
    .sometimes "an order is charged while the shop's clock reads past Stripe's" fun s =>
      s.keys.any fun k => k.at_ms < k.work.placed_ms.toNatClampNeg ]

def check (send : Lease.Call Charge → Nat → Send) (skew : Nat) (orders : List Int64)
    (props : List (Check.Property World)) :=
  Check.search (machine send skew (offer skew orders)) props { states_max := 2_000_000 }
    fun
      | .tick _ => "tick"
      | .place _ => "place"
      | .attempt .. => "attempt"
      | .forget _ => "forget"

def results : List Lanes.Testing.Result :=
  let render (r : Check.Report World Step) := r.render reprStr reprStr
  let safe := check config.send skew_max [0, 1] claims
  let skewed := check config.send (skew_max + 1) [0]
    [.sometimes "an order is charged twice" twice]
  let bare := check unguarded 0 [0] [.sometimes "an order is charged twice" twice]
  [ .check "payments beside a Stripe whose keys expire: no order is charged twice with the clocks six hours apart"
      safe (render safe),
    .check "payments beside a Stripe whose keys expire: with the clocks a millisecond further apart an order is charged twice"
      skewed (render skewed),
    .check "payments beside a Stripe whose keys expire: without the worker's guard an order is charged twice"
      bare (render bare) ]

/-- The theorem `Shop.Expiry.charged_at_most_once` is of these runs, and of every other offer of
steps. -/
example (orders : List Int64) :
    (machine config.send skew_max (offer skew_max orders)).toSpec.Invariant fun s =>
      ∀ order, (payments s order).length ≤ 1 :=
  charged_at_most_once config skew_max (by decide) _

end Shop.ExpiryTests
