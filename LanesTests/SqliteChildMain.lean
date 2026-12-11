/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lanes.Services.Sqlite.IO.Database
import LanesTests.MemoryStore

/-!
The process `LanesTests/Sqlite/Store.lean` serves an `Router` on SQLite in, as an
application's `main` does (`Sqlite.Database.prepareSchema`, `Http.Site.serve`):
`lanesSqliteChild PATH`, on the file at `PATH` or on `:memory:`, on two cores with two offload
threads. It says on standard output the port it listens on, and stops when standard input ends.
-/

open Lanes Lanes.Db Lanes.Http Std.Async

local instance {S E : Type} [Db.DbState S] : Lanes.CmdKind (Db.TxnM S E) where
  cmdKind _ := "txn"

def main : List String → IO UInt32
  | [path] => do
    let migration := String.intercalate ";\n" (Sqlite.Sql.create LanesTests.MemoryStore.counts.table) ++ ";\n"
    let store ← Sqlite.Database.open path [("0001_counts.sql", migration)]
    let config : ServerConfig := { port := 0, cores := 2, offloadThreads := 2 }
    match ← (store.prepareSchema LanesTests.MemoryStore.StoreSchema.schema).block with
    | [] =>
      let running ← Http.serve (Site.serve LanesTests.MemoryStore.router (store.store LanesTests.MemoryStore.StoreSchema String) id) config
      let out ← IO.getStdout
      out.putStrLn s!"listening {running.port}"
      out.flush
      discard <| (← IO.getStdin).getLine
      running.stop.block
      store.close
      return 0
    | problems =>
      IO.eprintln s!"lanesSqliteChild: not started: {problems}"
      return 1
  | _ => do
    IO.eprintln "usage: lanesSqliteChild PATH"
    return 2
