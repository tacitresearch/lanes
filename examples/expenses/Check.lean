/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Expenses.Web
import Lanes.Testing

/-!
Run by `lake test`. The model checks: one group of three, sent two expenses and two payments in
every order, with the plan asked for at the end; the balances add up to zero and the plan through
any member settles the group in every reachable state, as `Expenses.balanced` and
`Expenses.settles` prove for every group (Lanes rule 5.1: check before you prove). Then the front,
driven with no socket by `Http.Loopback`: an expense split three ways, the balances it leaves,
the plan, and the plan paid.
-/

open Lanes Expenses Expenses.Web

instance : (sig (Fin 1) Member).Inspect := {}
instance : (expenses (Fin 1) Member).Inspect := {}

abbrev Flat := expenses (Fin 1) Member
abbrev W := World Flat (List (Request (Fin 1) Member))

def requests : List (Request (Fin 1) Member) :=
  [ .expense 1 0 0 10 [0, 1, 2],
    .expense 2 0 1 5 [1, 2],
    .payment 3 0 ⟨2, 0, 3⟩,
    .payment 4 0 ⟨1, 1, 1⟩ ]

def group (w : W) : Group Member := w.state.state 0

def props : List (Check.Property W) :=
  [ .always "the balances add up to zero" fun w => balancedB (group w),
    .always "the plan through any member settles the group" fun w =>
      (Enum.values Member).all fun hub => settlesB (group w) hub,
    .sometimes "someone is owed a part of a cent" fun w =>
      (Enum.values Member).any fun m => ((group w).owed m * 100).den != 1,
    .sometimes "a member paying themselves is refused" fun w =>
      w.state.outbox.any fun r => r.req == 4 && r.outcome matches .refused _ ]

/-- A response's body. -/
def body (r : Except String Http.Response) : String :=
  match r with
  | .ok r => (String.fromUTF8? r.body).getD ""
  | .error _ => ""

/-- Ten split three ways, then the plan asked for and paid, through the front. -/
def throughTheFront : List (String × Bool) :=
  let lb := Http.Loopback.start (expenses GroupId Member) bridge
  let (lb, recorded) := lb.post ["groups", "1", "expenses"]
    [("payer", "0"), ("amount", "10"), ("among", "0"), ("among", "1"), ("among", "2")]
  let (lb, balances) := lb.get ["groups", "1", "balances"]
  let (lb, plan) := lb.get ["groups", "1", "plan", "0"]
  let (lb, _) := lb.post ["groups", "1", "payments"] [("src", "1"), ("dst", "0"), ("amount", "10/3")]
  let (lb, _) := lb.post ["groups", "1", "payments"] [("src", "2"), ("dst", "0"), ("amount", "10/3")]
  let (lb, square) := lb.get ["groups", "1", "plan", "2"]
  let (lb, other) := lb.get ["groups", "0", "balances"]
  let (lb, noGroup) := lb.get ["groups", "3", "balances"]
  let (_, bad) := lb.post ["groups", "1", "payments"] [("src", "1"), ("dst", "0"), ("amount", "x")]
  [ ("front: an expense is recorded", (body recorded).endsWith "Recorded.</span>"),
    ("front: the payer is owed two thirds of it, exactly",
      (body balances).contains "<td>Ana</td><td>is owed 6.67 (exactly 20/3)</td>"),
    ("front: the others owe a third each",
      (body balances).contains "<td>Cleo</td><td>owes 3.33 (exactly 10/3)</td>"),
    ("front: the plan through Ana is a payment from each of the others",
      (body plan).contains "<li>Ben pays Ana 3.33 (exactly 10/3)</li>"
        && (body plan).contains "<li>Cleo pays Ana 3.33 (exactly 10/3)</li>"),
    ("front: once the plan is paid, everyone is square", (body square).contains "Everyone is square."),
    ("front: another group is untouched", (body other).contains "<td>Ana</td><td>is owed 0.00</td>"),
    ("front: a group that does not exist is answered 404",
      match noGroup with
      | .ok r => r.status == 404
      | .error _ => false),
    ("front: an amount that is not one is answered 400",
      match bad with
      | .ok r => r.status == 400
      | .error _ => false) ]

def tests : List (String × Bool) :=
  let report := Check.system Flat { driver := Driver.anyOrder requests } props
  [ ("every order: every property holds in every reachable state", report.ok),
    ("every order: both sometimes properties have a witness", report.witnesses.length == 2) ]
    ++ throughTheFront
    ++ [ ("amounts: decimals and fractions are read exactly",
          parseAmount "12.5" == some (25 / 2) && parseAmount "0.05" == some (1 / 20)
            && parseAmount "10/3" == some (10 / 3) && parseAmount "1/0" == none
            && parseAmount "1.234" == none) ]

def main (args : List String) : IO UInt32 :=
  Lanes.Testing.report args (Lanes.Testing.Result.tests tests .check)
