/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Std.Data.String

/-! SQLite's values, what a statement answers, and what its result codes mean. -/

@[expose] public section

namespace Lanes.Sqlite

/-- A value as SQLite stores it. No table Lanes declares holds a float. -/
inductive Value where
  | null
  | int (i : Int64)
  | text (s : String)
  | blob (b : ByteArray)
  deriving DecidableEq, Inhabited

instance : Repr Value where
  reprPrec
    | .null, _ => "null"
    | .int i, _ => s!"int {i}"
    | .text s, _ => s!"text {s.quote}"
    | .blob b, _ => s!"blob {b.data.toList}"

/-- What a statement answered: its rows, or SQLite's extended result code and message. -/
inductive Answer where
  | rows (rows : Array (Array Value))
  | error (message : String) (code : UInt32)
  deriving Inhabited

/-- The bytes of a value a reply counts against `bytes_max`. -/
def Value.size : Value → Nat
  | .null => 0
  | .int _ => 8
  | .text s => s.utf8ByteSize
  | .blob b => b.size

/-- What the binding answers for a statement whose rows are `rows`: past `rows_max` rows, or once
the values read pass `bytes_max` bytes, `SQLITE_TOOBIG`. -/
def Answer.bounded (rows : List (Array Value)) (rows_max bytes_max : Nat) : Answer :=
  go rows #[] 0
where
  go : List (Array Value) → Array (Array Value) → Nat → Answer
    | [], done, _ => .rows done
    | row :: rest, done, total =>
      if done.size = rows_max then .error "more rows than rows_max" 18
      else
        let total := total + (row.toList.map Value.size).sum
        if bytes_max < total then .error "more bytes than bytes_max" 18
        else go rest (done.push row) total

/-! ## Result codes -/

/-- The primary result code of an extended one. -/
def primary (code : UInt32) : UInt32 := code &&& 0xff

def SQLITE_ERROR : UInt32 := 1
def SQLITE_BUSY : UInt32 := 5
def SQLITE_LOCKED : UInt32 := 6
def SQLITE_NOMEM : UInt32 := 7
def SQLITE_IOERR : UInt32 := 10
def SQLITE_CORRUPT : UInt32 := 11
def SQLITE_FULL : UInt32 := 13
def SQLITE_CANTOPEN : UInt32 := 14
def SQLITE_PROTOCOL : UInt32 := 15
def SQLITE_TOOBIG : UInt32 := 18
def SQLITE_CONSTRAINT : UInt32 := 19

end Lanes.Sqlite
