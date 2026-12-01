/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Expenses.Web

/-!
The executable of the expenses example: `lake exe expenses [port]`. It imports no proof and no
Mathlib. The balances live as long as the process: a restart starts every group again from
nothing owed.
-/

open Lanes Expenses Expenses.Web in
def main (args : List String) : IO Unit := do
  let port := (args.head? >>= String.toNat?).getD 8080
  let config : Http.ServerConfig := { port := port.toUInt16 }
  let .ok server ← (Http.serve (.actors (expenses GroupId Member) bridge) config).block
    | throw (IO.userError "expenses: not started")
  IO.println s!"Shared expenses listening on http://127.0.0.1:{server.port.getD 0}"
  (← IO.getStdout).flush
  Lanes.block (server.stopOnSignal 10000)
