/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LanesTests.HttpPieces
import LanesTests.Oracle.Service.Pg
import LanesTests.Postgres
import LanesTests.Contention

/-! The default byte and row bounds of an HTTP connection and of PostgreSQL's driver: a case at
each bound, one past it, and the time at the bound against the time at a quarter of it. And the
time to replay a recorded run against the service model, for each state searched. And the
conflicts for each job claimed, with 1 to 8 claimers on one jobs table (`LanesTests/Contention.lean`). -/

namespace LanesTests.Bounds

open scoped Lanes.Testing.VacuousDb

open Lanes Lanes.Http Lanes.Postgres
open LanesTests.HttpPieces (filler chunks fastest ms atMost)

structure Case where
  name : String
  bound : Nat
  /-- Whether a message of this size is taken whole. -/
  takes : Nat → Bool
  /-- Whether a message of this size is refused as the bound says. -/
  refuses : Nat → Bool

/-- Nanoseconds for `count` messages of size `n`, the fastest of three runs; `none` if one was
not taken. -/
def Case.cost (c : Case) (count n : Nat) : IO (Option Nat) :=
  fastest fun _ => Nat.all count fun _ _ => c.takes n

def quarter_ns : Nat := 20000000

def Case.linear (c : Case) : IO Bool := do
  let once ← c.cost 1 (c.bound / 4)
  let count := quarter_ns / max 1 (once.getD quarter_ns) + 1
  let quarter ← c.cost count (c.bound / 4)
  let full ← c.cost count c.bound
  IO.eprintln s!"bounds: {c.name}: {count} of {c.bound}: {ms full}; of a quarter: {ms quarter}"
  -- Four times the size: linear is four times the time, quadratic sixteen.
  return atMost full ((8 * ·) <$> quarter)

def Case.run (c : Case) : IO (List (String × Bool)) := do
  return [(s!"bounds: {c.name} of {c.bound} is taken", c.takes c.bound),
    (s!"bounds: {c.name} of {c.bound + 1} is refused", c.refuses (c.bound + 1)),
    (s!"bounds: {c.name} costs time linear in its size, up to {c.bound}", ← c.linear)]

@[noinline] def squared (n : Nat) : Bool := Id.run do
  let mut sum := 0
  for i in [0:n] do
    for j in [0:n] do sum := sum ^^^ (i + j)
  return sum < 2 ^ 64

def quadratic : Case where
  name := "a reader that takes time quadratic in its message"
  bound := 2000
  takes n := squared n
  refuses _ := true

/-- The requests a connection hands on of `bytes`, received `piece` at a time, and the status it
refused them with. -/
@[noinline] def received (bytes : ByteArray) (piece : Nat) : Nat × Option Nat := Id.run do
  let mut c : Http.Conn := {}
  let mut count := 0
  let mut i := 0
  while i < bytes.size do
    let (c', actions) := c.step {} 0 (.received (bytes.extract i (i + piece)))
    c := c'
    count := count + actions.countP (· matches .submit ..)
    i := i + piece
  return (count, c.refused)

def http (name : String) (bound status piece : Nat) (request : Nat → ByteArray) : Case where
  name := name
  bound := bound
  takes n := received (request n) piece == (1, none)
  refuses n := received (request n) piece == (0, some status)

def get (target fields : ByteArray) : ByteArray :=
  "GET /".toUTF8 ++ target ++ " HTTP/1.1\r\nHost: h\r\n".toUTF8 ++ fields ++ "\r\n".toUTF8

def limits : Request.Limits := {}

def requests : List Case :=
  let line (n : Nat) := get (filler (n - 14) 97) .empty
  let head (n : Nat) := get .empty ("X: ".toUTF8 ++ filler (n - 32) 98 ++ "\r\n".toUTF8)
  let fields (n : Nat) := get .empty
    ((List.range (n - 1)).foldl (fun acc k => acc ++ s!"X{k}: b\r\n".toUTF8) .empty)
  let body (n : Nat) := get .empty s!"Content-Length: {n}\r\n".toUTF8 ++ filler n 99
  let chunked (n : Nat) := get .empty "Transfer-Encoding: chunked\r\n".toUTF8 ++ chunks n 1
    ++ "0\r\n\r\n".toUTF8
  [ http "http: a request line, a byte at a time" limits.line_max 414 1 line,
    http "http: a head, a byte at a time" limits.head_max 431 1 head,
    http "http: fields, a byte at a time" limits.fields_max 431 1 fields,
    http "http: a body, 4096 bytes at a time" limits.body_max 413 4096 body,
    http "http: chunks, a byte at a time" limits.chunks_max 413 1 chunked ]

def config : Postgres.Conn.Config := { user := "u", database := "d" }

/-- `LanesTests.Postgres.replyTo`, the reply's bytes received as the driver's IO
reads them: never more than the connection has room for, and at most `piece` at a time. -/
@[noinline] def replyTo (rows : List String) (piece : Nat := 65536) :
    List Postgres.Conn.Action × Bool := Id.run do
  let (c, _) := Postgres.Conn.submit config 1 (.statement { sql := "SELECT v FROM t" }) { phase := .ready }
  let reply := rows.map (fun v => Backend.dataRow [some v.toUTF8])
    ++ [.commandComplete s!"SELECT {rows.length}", .readyForQuery .idle]
  let bytes := reply.foldl (fun acc m => acc ++ m.encode) ByteArray.empty
  let mut c := c
  let mut actions := #[]
  let mut i := 0
  while i < bytes.size do
    let size := min (c.room config) piece
    if size == 0 then break
    let (c', now) := Postgres.Conn.step config c (.received (bytes.extract i (i + size)))
    c := c'
    actions := actions ++ now.toArray
    i := i + size
  return (actions.toList, c.reusable)

def rowsTaken (values : List String) (piece : Nat := 65536) : Bool :=
  match replyTo values piece with
  | ([.reply 1 (.rows r)], true) => r.rows.length == values.length
  | _ => false

def rowsRefused (values : List String) : Bool :=
  replyTo values == ([.reply 1 .tooLarge], true)

/-- A reply no connection answers: it is closed, and its request's outcome is unknown. -/
def closes (values : List String) (piece : Nat := 65536) : Bool :=
  let (actions, reusable) := replyTo values piece
  !reusable && actions.all (!· matches .reply _ (.rows _))

def value (n : Nat) : String := String.ofList (List.replicate n 'a')

/-- Rows whose `Conn.rowBytes` sum to `n`: four bytes of length each, and a million of value at
most. -/
def rowsOf (n : Nat) : List String :=
  List.replicate (n / 1000004) (value 1000000)
    ++ (if n % 1000004 < 4 then [] else [value (n % 1000004 - 4)])

def replies : List Case :=
  [ { name := "postgres: a reply's rows", bound := config.rows_max
      takes n := rowsTaken (List.replicate n "a"), refuses n := rowsRefused (List.replicate n "a") },
    { name := "postgres: a reply's bytes", bound := config.replyBytes_max
      takes n := (rowsOf n |>.map (·.utf8ByteSize + 4)).sum == n && rowsTaken (rowsOf n)
      refuses n := rowsRefused (rowsOf n) },
    -- A reader that copies what it holds at each piece fails here, and passes in 1024-byte pieces.
    { name := "postgres: a message, 128 bytes at a time", bound := config.message_max
      takes n := rowsTaken [value (n - 10)] 128, refuses n := closes [value (n - 10)] 128 } ]

/-! ## A recorded run against the service model -/

open LanesTests.Oracle.Service in
/-- `n` calls open at once, each adding a row of its own to tables of `Pg.fillerRows` rows, and
answered in the order called: the model runs them in every order. -/
def openAtOnce (n : Nat) : List Pg.Event :=
  let ids := List.range n
  ids.map (fun id => .inl { id, request := [.incr (Int64.ofNat id)] })
    ++ ids.map fun id => .inr { id, outcome := .ok [.row none, .flag true] }

open LanesTests.Oracle.Service in
/-- The states searched to replay `openAtOnce n`, and the nanoseconds of the fastest of three
replays; `none` if the model refused one. -/
def replayCost (n : Nat) : IO (Nat × Option Nat) := do
  let events := openAtOnce n
  let cost ← fastest fun _ => Pg.allowsFrom Pg.filler events
  return ((StoreTrace.search Pg.stepsTxn Pg.filler events).states, cost)

def replay : IO (List (String × Bool)) := do
  let (few, fewCost) ← replayCost 3
  let (many, manyCost) ← replayCost 5
  IO.eprintln s!"bounds: a recorded run of 5 calls open at once: {many} states in {ms manyCost}; of 3: {few} states in {ms fewCost}"
  -- Twenty times the states: comparing each with every other is twenty times the time for each.
  return [(s!"bounds: a recorded run against the service model costs time linear in the states searched, up to {many}",
    few < many && atMost ((· * few) <$> manyCost) ((8 * · * many) <$> fewCost))]

def tests : IO (List (String × Bool)) := do
  return (← (requests ++ replies).mapM (·.run)).flatten
    ++ (← replay)
    ++ (← LanesTests.Contention.large)
    ++ [("bounds: a reader that takes quadratic time is found", !(← quadratic.linear))]

end LanesTests.Bounds
