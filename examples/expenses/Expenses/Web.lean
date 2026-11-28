/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes
public import Expenses

/-!
# The groups behind a web page

Three groups of three members, served over HTTP with a server-rendered page per group: the
balances, a form for an expense and one for a payment, and the plan that settles the group up.
The browser holds no logic: htmx swaps in the fragments the server sends.

Run with `lake exe expenses` (`Main.lean`) and open http://127.0.0.1:8080.
-/

@[expose] public section

namespace Expenses.Web

open Lanes
open scoped Lanes.Html

abbrev GroupId := Fin 3
abbrev Member := Fin 3

def name (m : Member) : String := #["Ana", "Ben", "Cleo"][m]

def toFin (n : Nat) : Option (Fin 3) := if h : n < 3 then some ⟨n, h⟩ else none

/-- An amount as people write it, `12`, `12.5` or `12.50`, or exactly, as a fraction: `10/3`. -/
def parseAmount (s : String) : Option Rat :=
  match s.splitOn "/" with
  | [num, den] => do
    let n ← num.toNat?
    let d ← den.toNat?
    if d = 0 then none
    return (n : Rat) / d
  | _ =>
    match s.splitOn "." with
    | [whole] => whole.toNat?.map (·)
    | [whole, frac] => do
      let w ← whole.toNat?
      let f ← frac.toNat?
      if frac.length > 2 then none
      return w + (f : Rat) / (10 ^ frac.length : Nat)
    | _ => none

/-- An amount to the nearest cent, and exactly when that is not exact: what a member is owed is
kept as a rational, so a third of ten is a third of ten. -/
def money (r : Rat) : String :=
  let cents := (r * 100 + 1 / 2).floor
  let a := cents.natAbs
  let sign := if cents < 0 then "-" else ""
  let pad := if a % 100 ≥ 10 then "" else "0"
  let rounded := s!"{sign}{a / 100}.{pad}{a % 100}"
  if (r * 100).den = 1 then rounded else s!"{rounded} (exactly {r})"

namespace Routes

def home : Http.Route Unit := .get .root
def group : Http.Route Nat := .get ("groups" /> .nat)
def balances : Http.Route (Nat × Unit) := .get ("groups" /> .append .nat (.seg "balances"))
def plan : Http.Route (Nat × Nat) := .get ("groups" /> .append .nat ("plan" /> .nat))
def expense : Http.Route (Nat × Unit) := .post ("groups" /> .append .nat (.seg "expenses"))
def payment : Http.Route (Nat × Unit) := .post ("groups" /> .append .nat (.seg "payments"))

end Routes

/-- Sent by a recorded expense or payment; the balances listen for it and reload. -/
def changed : String := "changed"

def MemberSelect (field : String) (selected : Member) : Html :=
  <select name={field}>
    {(List.finRange 3).map fun m =>
      if m = selected then <option value={toString m.val} selected="selected">{name m}</option>
      else <option value={toString m.val}>{name m}</option>}
  </select>

def ExpenseForm (g : GroupId) : Html :=
  <form {Hx.request Routes.expense (g.val, ())} {Hx.target "#result"}>
    <MemberSelect field="payer" selected={0}/>
    <label>" paid " <input name="amount" required="required"/></label>
    " for "
    {(List.finRange 3).map fun m =>
      <label><input type="checkbox" name="among" value={toString m.val} checked="checked"/>{name m}</label>}
    <button type="submit">"Record the expense"</button>
  </form>

def PaymentForm (g : GroupId) : Html :=
  <form {Hx.request Routes.payment (g.val, ())} {Hx.target "#result"}>
    <MemberSelect field="src" selected={1}/>
    " paid "
    <MemberSelect field="dst" selected={0}/>
    <label>" " <input name="amount" required="required"/></label>
    <button type="submit">"Record the payment"</button>
  </form>

def Page (g : GroupId) : Html :=
  <html lang="en">
    <head>
      <meta charset="utf-8"/>
      <title>"Shared expenses"</title>
      <script src="https://unpkg.com/htmx.org@2.0.4"></script>
    </head>
    <body>
      <h1>{s!"Group {g.val}"}</h1>
      <div {Hx.request Routes.balances (g.val, ())}
          {Hx.trigger [.load, .fromBody (.event changed)]}>"…"</div>
      <ExpenseForm g={g}/>
      <PaymentForm g={g}/>
      <p id="result"></p>
      <button {Hx.request Routes.plan (g.val, 0)} {Hx.target "#plan"}>"How do we settle up?"</button>
      <div id="plan"></div>
    </body>
  </html>

def OutcomeView : Outcome Member → Html
  | .recorded => <span class="ok">"Recorded."</span>
  | .refused reason => <span class="error">{reason}</span>
  | .balances owed =>
    <table>
      {owed.map fun (m, r) =>
        <tr><td>{name m}</td><td>{if r < 0 then s!"owes {money (-r)}" else s!"is owed {money r}"}</td></tr>}
    </table>
  | .plan [] => <p>"Everyone is square."</p>
  | .plan payments =>
    <ul>
      {payments.map fun p => <li>{s!"{name p.src} pays {name p.dst} {money p.amount}"}</li>}
    </ul>

def parseExpense (id : Http.ReqId) (g : GroupId) (r : Http.Request) :
    Option (Request GroupId Member) := do
  let payer ← r.field? "payer" >>= String.toNat? >>= toFin
  let amount ← r.field? "amount" >>= parseAmount
  let among ← (r.form.filter (·.1 == "among")).mapM fun (_, v) => v.toNat? >>= toFin
  return .expense id g payer amount among

def parsePayment (id : Http.ReqId) (g : GroupId) (r : Http.Request) :
    Option (Request GroupId Member) := do
  let src ← r.field? "src" >>= String.toNat? >>= toFin
  let dst ← r.field? "dst" >>= String.toNat? >>= toFin
  let amount ← r.field? "amount" >>= parseAmount
  return .payment id g ⟨src, dst, amount⟩

def notFound : Http.Response := .text "not found\n" 404
def invalid : Http.Response := .html (<span class="error">"Not a valid amount or member."</span>).render 400

def bridge : Http.Bridge (sig GroupId Member) where
  decode id r :=
    let inGroup (n : Nat) (f : GroupId → Except Http.Response (Request GroupId Member)) :=
      match toFin n with
      | some g => f g
      | none => .error notFound
    let parsed (o : Option (Request GroupId Member)) := match o with
      | some x => .ok x
      | none => .error invalid
    (Http.dispatch [
      Routes.home.handle fun () _ => .error (.html (Page 0).document),
      Routes.group.handle fun n _ => inGroup n fun g => .error (.html (Page g).document),
      Routes.balances.handle fun (n, ()) _ => inGroup n fun g => .ok (.balances id g),
      Routes.plan.handle fun (n, hub) _ => inGroup n fun g =>
        match toFin hub with
        | some hub => .ok (.settleUp id g hub)
        | none => .error notFound,
      Routes.expense.handle fun (n, ()) r => inGroup n fun g => parsed (parseExpense id g r),
      Routes.payment.handle fun (n, ()) r => inGroup n fun g => parsed (parsePayment id g r)
    ] r).getD (.error notFound)
  encode out :=
    let response := Http.Response.html (OutcomeView out.outcome).render
    some (out.req, match out.outcome with
      | .recorded => response.trigger changed
      | _ => response)

end Expenses.Web
