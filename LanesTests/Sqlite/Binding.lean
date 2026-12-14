/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lanes.Services.Sqlite.IO.Binding
import Lanes.Lib.Crypto.Native
import Lanes.Lib.Encoding.Digits
import LanesCli.Generated

/-!
The SQLite binding (`native/sqlite.c`) against the SQLite it links: values of each kind read back
as written, SQLite's result codes, where a reply stops against its Lean reference
(`Answer.bounded`), a lock held by another connection, a file kept across connections, and one
connection called from many threads. Then the vendored files against the checksums
`TRUST.md` gives them, and a program that does not import the service, which links none of it.
-/

namespace LanesTests.Sqlite.Binding

open Lanes Lanes.Sqlite

def rowsOf : Answer → Option (List (List Value))
  | .rows rs => some (rs.toList.map (·.toList))
  | .error .. => none

def codeOf : Answer → Option UInt32
  | .rows _ => none
  | .error _ code => some code

def same : Answer → Answer → Bool
  | .rows a, .rows b => a == b
  | .error m c, .error m' c' => m == m' && c == c'
  | _, _ => false

def table : String :=
  "CREATE TABLE t (k INTEGER NOT NULL, i INTEGER, s TEXT, b BLOB, PRIMARY KEY (k)) STRICT, WITHOUT ROWID"

def written : List (List Value) :=
  [[.int 1, .int (-9223372036854775808), .text "", .blob .empty],
   [.int 2, .int 9223372036854775807, .text "é 漢 🙂 \x00 after", .blob ⟨#[0, 255, 0, 1]⟩],
   [.int 3, .null, .null, .null]]

def values : IO (List (String × Bool)) := do
  let c ← Conn.open ":memory:" 0
  let made ← c.exec table
  let mut inserted := true
  for row in written do
    let done ← c.exec "INSERT INTO t VALUES (?1, ?2, ?3, ?4)" row.toArray
    inserted := inserted && (rowsOf done).isSome
  let read ← c.exec "SELECT k, i, s, b FROM t ORDER BY k"
  return [("sqlite: the version linked is the one vendored", version () == "3.52.0"),
    ("sqlite: a STRICT table without rowid is made", (rowsOf made).isSome),
    ("sqlite: integers at both ends, text with NUL and beyond the BMP, bytes and NULL read back",
      inserted && rowsOf read == some written)]

def codes : IO (List (String × Bool)) := do
  let c ← Conn.open ":memory:" 0
  discard <| c.exec table
  discard <| c.exec "INSERT INTO t (k) VALUES (1)"
  let unparsed ← c.exec "SELEC 1"
  let missing ← c.exec "SELECT * FROM nowhere"
  let twice ← c.exec "INSERT INTO t (k) VALUES (1)"
  let typed ← c.exec "INSERT INTO t (k) VALUES (?1)" #[.text "one"]
  let two ← c.exec "SELECT 1; SELECT 2"
  let extra ← c.exec "SELECT ?1" #[.int 1, .int 2]
  let nul ← c.exec "SELECT 7\x00; DROP TABLE t" #[]
  return [("sqlite: a statement that does not parse is SQLITE_ERROR", codeOf unparsed == some 1),
    ("sqlite: a table not there is SQLITE_ERROR", codeOf missing == some 1),
    ("sqlite: a key taken is SQLITE_CONSTRAINT_PRIMARYKEY", codeOf twice == some 1555),
    ("sqlite: text into an integer of a STRICT table is SQLITE_CONSTRAINT_DATATYPE",
      codeOf typed == some 3091),
    ("sqlite: text after the first statement is refused", codeOf two == some 21),
    ("sqlite: text after a NUL, which SQLite would not read, is refused", codeOf nul == some 21),
    ("sqlite: more parameters than the statement takes are refused", codeOf extra == some 25)]

/-- Rows of `n` blobs of `size` bytes each. -/
def blobs (n size : Nat) : List (Array Value) :=
  (List.range n).map fun i => #[.int i.toInt64, .blob ⟨Array.replicate size 7⟩, .text "é"]

def bounds : IO (List (String × Bool)) := do
  let c ← Conn.open ":memory:" 0
  discard <| c.exec "CREATE TABLE r (k INTEGER NOT NULL PRIMARY KEY, b BLOB NOT NULL, t TEXT NOT NULL) STRICT"
  let rows := blobs 4 100
  for row in rows do discard <| c.exec "INSERT INTO r VALUES (?1, ?2, ?3)" row
  let .ok s ← c.prepare "SELECT k, b, t FROM r ORDER BY k"
    | return [("sqlite: a scan is prepared", false)]
  let cases : List (Nat × Nat) :=
    [(4, 1000), (3, 1000), (0, 1000), (4, 440), (4, 439), (4, 110), (4, 109), (4, 108), (4, 0), (5, 440)]
  let mut agree := true
  for (rows_max, bytes_max) in cases do
    let got ← s.run #[] rows_max.toUSize bytes_max.toUSize
    agree := agree && same got (Answer.bounded rows rows_max bytes_max)
  let again ← s.run #[] 10 1000
  return [("sqlite: a reply stops where its Lean reference says, at each bound and one past it",
      agree),
    ("sqlite: a statement stopped at a bound runs again whole", rowsOf again == some (rows.map (·.toList)))]

def tempFile (name : String) : IO System.FilePath := do
  let dir ← IO.FS.createTempDir
  return dir / name

def locks : IO (List (String × Bool)) := do
  let path ← tempFile "locks.db"
  let a ← Conn.open path.toString 0
  let b ← Conn.open path.toString 0
  discard <| a.exec "PRAGMA journal_mode = WAL"
  discard <| a.exec "CREATE TABLE n (k INTEGER NOT NULL PRIMARY KEY) STRICT"
  let before ← a.autocommit
  let began ← a.exec "BEGIN IMMEDIATE"
  let inside ← a.autocommit
  let busy ← b.exec "BEGIN IMMEDIATE"
  let read ← b.exec "SELECT count(*) FROM n"
  discard <| a.exec "INSERT INTO n VALUES (1)"
  let committed ← a.exec "COMMIT"
  let after ← a.autocommit
  let later ← b.exec "BEGIN IMMEDIATE"
  discard <| b.exec "COMMIT"
  let c ← Conn.open path.toString 0
  let kept ← c.exec "SELECT k FROM n"
  -- A lock let go within the wait is waited for.
  let patient ← Conn.open path.toString 5000
  discard <| a.exec "BEGIN IMMEDIATE"
  let release ← IO.asTask (prio := .dedicated) do
    IO.sleep 200
    discard <| a.exec "COMMIT"
  let waited ← patient.exec "BEGIN IMMEDIATE"
  discard <| IO.wait release
  discard <| patient.exec "COMMIT"
  return [("sqlite: no transaction is open until BEGIN, and none after COMMIT",
      before && !inside && after && (rowsOf began).isSome && (rowsOf committed).isSome),
    ("sqlite: a second writer is SQLITE_BUSY while one holds the lock",
      (codeOf busy).map primary == some SQLITE_BUSY),
    ("sqlite: a reader of a WAL file is not blocked by a writer", rowsOf read == some [[.int 0]]),
    ("sqlite: the lock is had once the writer commits", (rowsOf later).isSome),
    ("sqlite: what was committed is read by a new connection to the file",
      rowsOf kept == some [[.int 1]]),
    ("sqlite: a lock let go within busy_ms is waited for", (rowsOf waited).isSome)]

def threads : IO (List (String × Bool)) := do
  let c ← Conn.open ":memory:" 0
  discard <| c.exec "CREATE TABLE n (k INTEGER NOT NULL PRIMARY KEY) STRICT"
  let tasks ← (List.range 8).mapM fun t => IO.asTask (prio := .dedicated) do
    for i in List.range 200 do
      discard <| c.exec "INSERT INTO n VALUES (?1)" #[.int (t * 1000 + i).toInt64]
  for t in tasks do discard <| IO.wait t
  let count ← c.exec "SELECT count(*) FROM n"
  return [("sqlite: one connection called from eight threads at once loses no write",
    rowsOf count == some [[.int 1600]])]

def openFails : IO (List (String × Bool)) := do
  let refused ← try discard <| Conn.open "/nonexistent-dir/x/y.db" 0; pure false
    catch _ => pure true
  return [("sqlite: a file that cannot be opened throws", refused)]

/-- Each third-party file `TRUST.md` lists has the SHA-256 it gives. -/
def vendored : IO (List (String × Bool)) := do
  let listed := Lanes.Cli.Generated.thirdParty (← IO.FS.readFile "TRUST.md")
  let mut agree := !listed.isEmpty
  for (path, sum) in listed do
    let bytes ← IO.FS.readBinFile path
    agree := agree && Bytes.hex (Sha256.hash bytes) == sum
  return [(s!"vendored: the {listed.length} third-party files TRUST.md lists (SQLite, htmx) have the checksums it gives",
    agree && listed.any (·.1.endsWith "htmx.min.js"))]

/-- `lanesStopChild` imports `Lanes` and no service: no symbol of SQLite is in it, while this
binary, which imports the service, has them. -/
def confined : IO (List (String × Bool)) := do
  let dir := (← IO.appPath).parent.getD "."
  let child ← IO.FS.readBinFile (dir / "lanesStopChild")
  let here ← IO.FS.readBinFile (← IO.appPath)
  let symbol := "sqlite3_prepare_v3".toUTF8
  return [("sqlite: a program that does not import the service links none of SQLite",
    !Lanes.Cli.Generated.occursIn symbol child && Lanes.Cli.Generated.occursIn symbol here)]

def utf8AndLargeBounds : IO (List (String × Bool)) := do
  let c ← Conn.open ":memory:" 0
  let invalid :=
    ["FF", "C080", "E08080", "EDA080", "F0808080", "F4908080", "E282", "80"]
  let mut rejected := true
  for hex in invalid do
    let r ← c.exec s!"SELECT CAST(X'{hex}' AS TEXT)"
    rejected := rejected && codeOf r == some 20
  let valid ← c.exec "SELECT CAST(X'00C280DFBFE0A080ED9FBFEE8080EFBFBFF0908080F48FBFBF' AS TEXT)"
  let validOk := match rowsOf valid with
    | some [[.text s]] => s.toUTF8.size == 25
    | _ => false
  let bigBlob ← c.exec "SELECT zeroblob(1000000)" #[] (bytes_max := 100)
  let bigText ← c.exec "SELECT printf('%.*c', 10000, 'a')" #[] (bytes_max := 100)
  return [
    ("sqlite: invalid UTF-8 in a TEXT column is refused with SQLITE_MISMATCH", rejected),
    ("sqlite: valid UTF-8 boundary sequences and NUL in a TEXT column read back", validOk),
    ("sqlite: a single blob or text column past bytes_max is refused with SQLITE_TOOBIG",
      codeOf bigBlob == some SQLITE_TOOBIG && codeOf bigText == some SQLITE_TOOBIG) ]

def live : IO (List (String × Bool)) :=
  return (← values) ++ (← codes) ++ (← bounds) ++ (← utf8AndLargeBounds) ++ (← locks) ++ (← threads)
    ++ (← openFails) ++ (← vendored) ++ (← confined)

end LanesTests.Sqlite.Binding
