/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Services.Sqlite.Basic

/-!
SQLite's connections and statements, bound in `native/sqlite.c` over the amalgamation in
`native/sqlite/`. A statement is run whole (`Stmt.run`): its parameters bound, stepped to its
end, its rows read, or SQLite's code and message. It decides nothing but where a reply stops:
past `rows_max` rows or `bytes_max` bytes of values it is `SQLITE_TOOBIG` (`Answer.bounded`
says which, `LanesTests/Sqlite/Binding.lean` checks it). A connection is safe to use from any
thread, one call at a time (`SQLITE_THREADSAFE=1`).
-/

public section

namespace Lanes.Sqlite

opaque ConnImpl : NonemptyType

/-- A connection to a database: a file, or one in memory. -/
def Conn : Type := ConnImpl.type

instance : Nonempty Conn := ConnImpl.property

opaque StmtImpl : NonemptyType

/-- A statement prepared on a connection, which it keeps parsed. -/
def Stmt : Type := StmtImpl.type

instance : Nonempty Stmt := StmtImpl.property

/-- A statement, or why it could not be prepared. -/
inductive Prepared where
  | ok (stmt : Stmt)
  | error (message : String) (code : UInt32)

/-- A connection to the file at `path`, made if it is not there, or to a database in memory of
its own for `:memory:`. A lock held by another connection is waited for up to `busy_ms`, then the
statement is answered `SQLITE_BUSY`. It throws when the file cannot be opened. -/
@[extern "lanes_sqlite_open"]
opaque Conn.open (path : @& String) (busy_ms : UInt32) : IO Conn

/-- One statement of `sql`; text after it is refused. -/
@[extern "lanes_sqlite_prepare"]
opaque Conn.prepare (c : @& Conn) (sql : @& String) : IO Prepared

/-- Whether no transaction is open on the connection. -/
@[extern "lanes_sqlite_autocommit"]
opaque Conn.autocommit (c : @& Conn) : IO Bool

/-- Run the statement with `params` for its `?1`, `?2`, …: its rows, or SQLite's code. -/
@[extern "lanes_sqlite_run"]
opaque Stmt.run (s : @& Stmt) (params : @& Array Value) (rows_max bytes_max : USize) : IO Answer

@[extern "lanes_sqlite_version"]
opaque version : Unit → String

/-- Prepare `sql` and run it once. -/
def Conn.exec (c : Conn) (sql : String) (params : Array Value := #[])
    (rows_max : USize := 10000) (bytes_max : USize := 67108864) : IO Answer := do
  match ← c.prepare sql with
  | .ok s => s.run params rows_max bytes_max
  | .error message code => return .error message code

end Lanes.Sqlite
