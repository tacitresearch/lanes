/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lanes.Services.Sqlite.IO.Database
import Tests.PostgresSequenced
import Tests.Sqlite.Store

/-! A sequenced table in memory and on SQLite: rows written one after another, under keys that run the other way, are numbered in the order they were written, on SQLite by two stores on one file. -/

namespace Tests.Sqlite.Sequenced

open Lanes Lanes.Db
open Tests.PostgresSequenced (seqd program written)

def migration : String := String.intercalate ";\n" (seqd.tables.flatMap Sqlite.Sql.create) ++ ";\n"

def live : IO (List (String × Bool)) := do
  let want := (List.range 6).map (s!"m{·}")
  let memory ← Memory.Database.new
  let .ok m ← (Store.start memory (program true)).block | return [("sequenced stores: in memory, the program starts", false)]
  let inMemory ← written (fun q => (m.call q).block) (fun q => (m.call q).block)
  let unordered ← Memory.Database.new
  let .ok u ← (Store.start unordered (program false)).block | return [("sequenced stores: in memory, unordered starts", false)]
  let anyway ← written (fun q => (u.call q).block) (fun q => (u.call q).block)
  let path ← Tests.Sqlite.Store.tempFile "sequenced.db"
  let migrations := [("0001_sequenced.sql", migration)]
  let one ← Sqlite.Database.open path migrations
  let two ← Sqlite.Database.open path migrations
  let .ok a ← (Store.start one (program true)).block | return [("sequenced stores: on SQLite, the program starts", false)]
  let .ok b ← (Store.start two (program true)).block | return [("sequenced stores: on SQLite, a second store starts", false)]
  let onFile ← written (fun q => (a.call q).block) (fun q => (b.call q).block)
  return [
    ("sequenced stores: in memory, rows written one after another, under keys that run the other way "
      ++ "and ids in no order of time, are numbered in the order they were written", inMemory == some want),
    ("sequenced stores: in memory, which gives every call an order, the same holds of a program that "
      ++ "does not name its request ordered", anyway == some want),
    ("sequenced stores: on SQLite, rows written one after another by two stores on one file are numbered "
      ++ "in the order they were written", onFile == some want)]

end Tests.Sqlite.Sequenced
