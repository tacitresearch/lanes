/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lanes
import Tests.Web

/-!
A system with actors of its own served on loops (`Http.serveActors`): the bank of
`Tests/Fixtures/BankWeb.lean`, its three accounts on three of four cores, over sockets. A
transfer's request comes to one core, its accounts live on others, and its answer goes back to
the core whose gate waits for it.
-/

namespace Tests.CoresHttp

open Lanes Lanes.Http Std.Async

def bank := Tests.Fixtures.Bank.bank Tests.Fixtures.BankWeb.Acct 100

def balance (port : UInt16) (k : Nat) : Async (Option Nat) := do
  let page ← Tests.Web.fetch port s!"/accounts/{k}"
  let some rest := (page.splitOn "<span>")[1]? | return none
  return (rest.splitOn "</span>")[0]? >>= String.toNat?

/-- Transfers among three accounts on several cores, many at once over separate connections:
every request is answered `200`, and the balances keep their sum. -/
def transfers : Async (List (String × Bool)) := do
  let running ← serveActors bank Tests.Fixtures.BankWeb.bridge { port := 0, cores := 4 }
    (home := fun k => k.val + 1)
  let some port := running.port | return [("actors on loops: the server reports its port", false)]
  let moves := (List.range 60).map fun n =>
    let src := n % 3
    let dst := (n + 1) % 3
    Tests.Web.fetch port "/transfer" (method := "POST") (body := s!"src={src}&dst={dst}&amount=1")
  let answers ← Async.concurrentlyAll moves.toArray
  let balances ← (List.range 3).mapM (balance port)
  running.stop
  return [
    ("actors on loops: every transfer between accounts on other cores is answered 200",
      answers.all (·.startsWith "HTTP/1.1 200")),
    ("actors on loops: the balances keep their sum",
      balances.all Option.isSome && (balances.filterMap id).foldl (· + ·) 0 == 300) ]

/-- A balance read comes back from the account's core to the request's, on each core. -/
def reads : Async (List (String × Bool)) := do
  let running ← serveActors bank Tests.Fixtures.BankWeb.bridge { port := 0, cores := 3 }
    (home := fun k => k.val)
  let some port := running.port | return [("actors on loops: the server reports its port", false)]
  let answers ← (List.range 12).mapM fun n => balance port (n % 3)
  running.stop
  return [("actors on loops: reads of accounts on each of three cores are answered",
    answers.all (· == some 100))]

def live : IO (List (String × Bool)) := do
  return (← (transfers).block) ++ (← (reads).block)

end Tests.CoresHttp
