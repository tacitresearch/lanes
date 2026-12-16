/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lanes

/-! What `lanes_data` derives. JSON: what is written reads back, in the documented shape, and
what Lean's own derived encoders write reads too. Rows: the schema a `table` line declares, and
rows that read back. The laws are proved; these run the compiled code and pin the wire format.
Then `Enum`, and `LawfulBEq` for a structure holding a function; and what the command accepts:
constructors named by keywords, arguments named like their constructor, default values and
subtypes, with the errors it gives. -/

namespace LanesTests.Derive

open Lanes

lanes_data structure Point where
  x : Int
  y : Int
  label : Option String
  deriving DecidableEq, ToJson, FromJson

lanes_data inductive Shape where
  | dot
  | circle (centre : Point) (radius : Nat)
  | path (points : List Point) (closed : Bool)
  deriving DecidableEq, ToJson, FromJson

lanes_data inductive Slot (A : Type) where
  | empty
  | held (owner : A) (count : Fin 2)
  deriving DecidableEq, Repr, Enum, ToJson, FromJson

lanes_data structure Pair (A : Type) where
  first : A
  second : Bool
  deriving DecidableEq, Enum

lanes_data structure Table (V : Type) where
  rows : Fin 2 → Nat
  version : Nat
  default : V
  deriving LawfulBEq

lanes_data inductive Door where
  | open (wide : Bool)
  | close
  | «end»
  deriving DecidableEq, Repr, Enum, ToJson, FromJson

lanes_data inductive Ask where
  | ask (ask : Shape)
  | both (both : Bool) (ask : Door)
  deriving DecidableEq, ToJson, FromJson

lanes_data structure Tally where
  hits : Nat := 0
  doors : List Door := [.close]
  owner : String
  deriving DecidableEq, ToJson, FromJson

def Handle.valid (s : String) : Bool :=
  0 < s.length && s.toList.all Char.isLower

abbrev Handle := {s : String // Handle.valid s}

lanes_data structure Member where
  handle : Handle
  rank : {k : Fin 4 // k ≠ 0}
  deriving DecidableEq, Repr, Hashable, ToJson, FromJson, LawfulBEq

example : PlainJson Shape := inferInstance
example : PlainJson (Slot Tally) := inferInstance
example : PlainJson Member := inferInstance

/-- A raw `Json` field may hold an unsorted object, so its type is not `PlainJson`. -/
lanes_data structure Raw where
  body : Json
  deriving ToJson, FromJson

example : True := by
  fail_if_success (have : PlainJson Raw := inferInstance)
  trivial

/-- A parameter inside `Option` needs `NonNullJson`, which `Option`'s own law asks. -/
lanes_data structure Maybe (A : Type) where
  value : Option A
  deriving DecidableEq, ToJson, FromJson

/--
error: lanes_data: this type names `text`, and `ToJson`, `FromJson` takes each field by its type
alone. Put the property in the type of `text` instead, as a subtype `{x : α // p x}`, or both in
a sigma type.
-/
#guard_msgs (whitespace := lax) in
lanes_data structure Checked where
  text : String
  valid : Handle.valid text = true
  deriving ToJson, FromJson

/--
error: lanes_data: `ToJson` and `FromJson` are derived together, with the law that one reads back
what the other writes
-/
#guard_msgs (whitespace := lax) in
lanes_data structure Half where
  n : Nat
  deriving ToJson

/-! ### A table -/

/-- The key is not the first field: the columns are the key's, then the rest. -/
lanes_data structure Account where
  email : String
  id : Int64
  avatar : Option ByteArray := none
  admin : Bool := false
  createdAt : Int64
  deriving DecidableEq
  table accounts key id
    unique index byEmail on email
    index recent "accounts_new" on createdAt, id

/-- error: lanes_data: the structure has no field `name` -/
#guard_msgs in
lanes_data structure Named where
  id : Int64
  table nameds key id
    index byName on name

/--
error: lanes_data: a table is declared by a line after `deriving`: `table todos key id`, then
`index byOwner on owner` lines
-/
#guard_msgs (whitespace := lax) in
lanes_data structure Wrong where
  id : Int64
  deriving TableOf

/-- error: lanes_data: duplicate key column `id` -/
#guard_msgs in
lanes_data structure DupKey where
  id : Int64
  table dupKeys key id, id

/-- error: lanes_data: duplicate column `owner` in index `byOwner` -/
#guard_msgs in
lanes_data structure DupIdxCol where
  id : Int64
  owner : Int64
  table dupIdxCols key id
    index byOwner on owner, owner

/-- Shadowed subtype binder `{ s : String // ... }` after a field named `s` is accepted. -/
lanes_data structure Shadowed where
  s : String
  handle : { s : String // Handle.valid s }
  deriving DecidableEq, ToJson, FromJson

/-- Implicit type parameter `{A : Type}` and universe-polymorphic `(B : Type u)`. -/
lanes_data structure ImplicitBox {A : Type} where
  item : A
  deriving DecidableEq, ToJson, FromJson

/-- Nullary enum deriving `Db.Scalar`. -/
lanes_data inductive OrderStatus where
  | placed
  | paid
  | refunded
  deriving DecidableEq, Repr, Hashable, Enum, ToJson, FromJson, Scalar

/-- Acronym `snake_case`, subtype column, `Scalar` enum column, and typed `TableCodec`/`Column`. -/
lanes_data structure Ticket where
  ticketID : Int64
  userID : Int64
  handle : Handle
  status : OrderStatus
  htmlParser : Option String := none
  deriving DecidableEq, Repr
  table tickets key ticketID
    index byUser on userID, status

/-- A generic container whose `Option` does not directly wrap `α` does not need `NonNullJson α`. -/
lanes_data structure IndirectOption (α : Type) where
  tag : Option Int
  items : Option (List α)
  payload : α
  deriving DecidableEq, Repr, ToJson, FromJson

/-- error: lanes_data: duplicate SQL column name `user_id` -/
#guard_msgs in
lanes_data structure BadColCollision where
  userId : Int64
  user_id : Int64
  deriving DecidableEq
  table badCols key userId

/-- error: lanes_data: index name `col` is reserved -/
#guard_msgs in
lanes_data structure BadReservedCol where
  id : Int64
  x : Int64
  deriving DecidableEq
  table badReservedCol key id
    index col on x

/-- error: lanes_data: duplicate SQL index name `by_x` -/
#guard_msgs in
lanes_data structure BadDupSqlIdx where
  id : Int64
  x : Int64
  y : Int64
  deriving DecidableEq
  table badDupSqlIdx key id
    index byX on x
    index by_x on y

/-- error: lanes_data: duplicate or colliding index name `foo` -/
#guard_msgs in
lanes_data structure BadKeyHandleCollision where
  id : Int64
  x : Int64
  y : Int64
  deriving DecidableEq
  table badKeyHandle key id
    index foo on x
    index foo on y

/-- The law, for any value. -/
example (a : Account) : accounts.ofRow (accounts.toRow a) = some a := accounts.ofRow_toRow a
example (s : Shape) : fromJson? (toJson s) = .ok s := fromJson?_toJson s
example (m : Maybe (Slot Nat)) : fromJson? (toJson m) = .ok m := fromJson?_toJson m
example (io : IndirectOption (Option Nat)) : fromJson? (toJson io) = .ok io := fromJson?_toJson io
example (t : Ticket) : tickets.ofRow (tickets.toRow t) = some t := tickets.ofRow_toRow t
example (t : Ticket) : tickets.encodeKey (tickets.keyOf t) = tickets.table.keyOf (tickets.toRow t) :=
  tickets.encodeKey_keyOf t

lanes_data structure DurableRow where
  id : Int64
  val : String
  deriving DecidableEq, Repr, Hashable
  table durableRows key id

lanes_data structure CacheRow where
  key : String
  score : Int64
  deriving DecidableEq, Repr, Hashable
  unlogged table cacheRows key key

lanes_data structure LiveFeedRow where
  id : Int64
  msg : String
  deriving DecidableEq, Repr, Hashable
  live table liveFeedRows key id

lanes_data structure PresenceRow where
  user : String
  seenAt : Int64
  deriving DecidableEq, Repr, Hashable
  unlogged live table presenceRows key user

lanes_data schema EphemDb where
  durable : durableRows
  cache : cacheRows
  feed : liveFeedRows
  presence : presenceRows

def shapes : List Shape :=
  [ .dot, .circle ⟨-3, 4, some "a/b é"⟩ 7, .path [] true,
    .path [⟨0, 0, none⟩, ⟨1, -1, some ""⟩, ⟨-2000000, 5, some "x"⟩] false ]

def roundTrips {α : Type} [ToJson α] [FromJson α] [DecidableEq α] (a : α) : Bool :=
  match (Json.parse (toJson a).compress).toOption.map fromJson? with
  | some (.ok b) => decide (b = a)
  | _ => false

def reads {α : Type} [FromJson α] [DecidableEq α] (text : String) (a : α) : Bool :=
  match (Json.parse text).toOption.map fromJson? with
  | some (.ok b) => decide (b = a)
  | _ => false

def refuses (α : Type) [FromJson α] (text : String) : Bool :=
  match (Json.parse text).toOption.map (fromJson? (α := α)) with
  | some (.ok _) => false
  | _ => true

def alice : Account :=
  { email := "alice@example.com", id := 7, createdAt := -1, avatar := some "x".toUTF8 }

lanes_data structure BlobRow where
  id : Int64
  payload : ByteArray
  deriving DecidableEq, Repr, Hashable
  table blobRows key id

lanes_data schema BlobDb where
  blobRows

def tests : List (String × Bool) :=
  [ ("json: a structure and an inductive type read back from their text",
      shapes.all roundTrips && roundTrips (Slot.held (3 : Nat) 1) && roundTrips (Slot.empty : Slot Nat)),
    ("json: a structure is an object of its fields, and a field that is null is left out",
      (toJson (Point.mk 1 (-2) none)).compress == "{\"x\":1,\"y\":-2}"
        && (toJson (Point.mk 1 2 (some "a"))).compress == "{\"label\":\"a\",\"x\":1,\"y\":2}"),
    ("json: a constructor is its name, or an object of its name holding its arguments",
      (toJson Shape.dot).compress == "\"dot\""
        && (toJson (Shape.path [] true)).compress == "{\"path\":{\"closed\":true,\"points\":[]}}"
        && (toJson (Door.open false)).compress == "{\"open\":{\"wide\":false}}"
        && (toJson Door.end).compress == "\"end\""),
    ("json: what Lean's derived encoders write reads back: nulls, and arguments as an object",
      reads "{\"x\":1,\"y\":2,\"label\":null}" (Point.mk 1 2 none)
        && reads "{\"dot\":{}}" Shape.dot
        && reads "{\"circle\":{\"centre\":{\"x\":0,\"y\":0},\"radius\":3}}"
          (Shape.circle ⟨0, 0, none⟩ 3)),
    ("json: a missing field, a field of the wrong type, another name or another shape is refused",
      refuses Point "{\"x\":1}" && refuses Point "{\"x\":1,\"y\":\"2\"}" && refuses Point "[1,2]"
        && refuses Shape "\"square\"" && refuses Shape "{\"dot\":{},\"path\":{}}"
        && refuses Shape "\"circle\"" && refuses Shape "3"),
    ("json: a parameter's instance is the one used",
      (toJson (Slot.held "ab" 1)).compress == "{\"held\":{\"count\":1,\"owner\":\"ab\"}}"
        && roundTrips (Maybe.mk (some (Slot.empty : Slot Nat)))
        && (toJson (Maybe.mk (none : Option Nat))).compress == "{}"),
    ("enum: lanes_data lists every value of an inductive type and of a structure, once each",
      Enum.all (α := Slot Bool)
          == [.empty, .held false 0, .held false 1, .held true 0, .held true 1]
        && (Enum.all (α := Pair (Slot Bool))).length == 10
        && (Enum.all (α := Pair (Slot Bool))).eraseDups.length == 10),
    ("beq: a structure holding a function is compared at every argument",
      let table : Table (Option Nat) := { rows := fun k => k.val, version := 1, default := none }
      table == { table with rows := fun k => k.val + 0 }
        && !(table == { table with rows := fun k => if k = 1 then 2 else k.val })
        && !(table == { table with version := 2 })),
    ("lanes_data: a constructor may be named by a keyword, as in `inductive`",
      Enum.all (α := Door) == [.open false, .open true, .close, .end]
        && Enum.all.all fun (door : Door) => roundTrips door),
    ("lanes_data: an argument may be named like its constructor",
      [Ask.ask (.circle ⟨1, 2, none⟩ 3), .both true .end].all roundTrips),
    ("lanes_data: fields with defaults are left out of a structure instance, and written",
      let tally : Tally := { owner := "o" }
      tally.hits == 0 && tally.doors == [.close] && roundTrips tally
        && (toJson tally).compress == "{\"doors\":[\"close\"],\"hits\":0,\"owner\":\"o\"}"),
    ("subtype: a value is written as its value, and read back only with its property",
      let member : Member := ⟨⟨"ada", rfl⟩, ⟨2, by decide⟩⟩
      roundTrips member
        && (toJson member).compress == "{\"handle\":\"ada\",\"rank\":2}"
        && refuses Member "{\"handle\":\"Ada\",\"rank\":2}"
        && refuses Member "{\"handle\":\"ada\",\"rank\":0}"
        && member == { member with handle := ⟨"ada", rfl⟩ }
        && (Enum.all (α := {k : Fin 4 // k ≠ 0})).map (·.val) == [1, 2, 3]),
    ("table: the key's columns come first, names are snake_case, an index's name is snake_case without repeating the table's",
      accounts.table == {
        name := "accounts", key := 1,
        columns := [{ name := "id", ty := .int }, { name := "email", ty := .text },
          { name := "avatar", ty := .bytes, nullable := true }, { name := "admin", ty := .bool },
          { name := "created_at", ty := .int }],
        indexes := [{ name := "by_email", columns := [1], unique := true },
          { name := "accounts_new", columns := [4, 0] }] }
        && accounts.table.valid && accounts.byEmail.unique && !accounts.recent.unique),
    ("table: a row is the values in the columns' order, `none` as NULL, and reads back",
      accounts.toRow alice
          == [.int 7, .text "alice@example.com", .bytes "x".toUTF8, .bool false, .int (-1)]
        && (accounts.toRow { alice with avatar := none }).contains .null
        && accounts.ofRow (accounts.toRow alice) == some alice
        && accounts.ofRow (accounts.toRow { alice with avatar := none })
          == some { alice with avatar := none }),
    ("table: a row of other types, or of another length, does not read",
      accounts.ofRow [.int 7, .text "a", .null, .bool false] == none
        && accounts.ofRow (accounts.toRow alice ++ [.null]) == none
        && accounts.ofRow [.text "7", .text "a", .null, .bool false, .int 0] == none
        && accounts.ofRow [.int 7, .null, .null, .bool false, .int 0] == none),
    ("lanes_data: shadowed subtype binders and implicit type params derive cleanly",
      roundTrips (Shadowed.mk "hi" ⟨"ada", rfl⟩)
        && roundTrips (ImplicitBox.mk (42 : Nat))),
    ("lanes_data: acronym snake_case, Scalar enums, subtype columns, and typed TableCodec/Column",
      let t : Ticket := { ticketID := 1, userID := 9, handle := ⟨"ada", rfl⟩, status := .paid }
      tickets.table.columns.map (·.name) == ["ticket_id", "user_id", "handle", "status", "html_parser"]
        && tickets.ofRow (tickets.toRow t) == some t
        && tickets.ofRow [.int 1, .int 9, .text "ADA", .text "paid", .null] == none
        && tickets.ofRow [.int 1, .int 9, .text "ada", .text "bogus", .null] == none
        && tickets.encodeKey 1 == [.int 1]
        && tickets.byUser.columns == [1, 3]
        && tickets.col.status.encode .paid == .text "paid"),
    ("lanes_data: unlogged/live table DDL, Table.live, clearUnlogged, auto-Hashable schema, and TableMap.Every",
      let s0 : EphemDb :=
        { durable := (∅ : Db.TableMap Int64 DurableRow).upsert 1 { id := 1, val := "keep" }
          cache := (∅ : Db.TableMap String CacheRow).upsert "k" { key := "k", score := 7 }
          feed := (∅ : Db.TableMap Int64 LiveFeedRow).upsert 2 { id := 2, msg := "hi" }
          presence := (∅ : Db.TableMap String PresenceRow).upsert "u" { user := "u", seenAt := 9 } }
      let s1 := s0.clearUnlogged
      let ddl := EphemDb.postgresDdl
      let h0 := hash s0
      let h1 := hash s1
      durableRows.table.unlogged == false && durableRows.table.live == false
        && cacheRows.table.unlogged == true && cacheRows.table.live == false
        && liveFeedRows.table.unlogged == false && liveFeedRows.table.live == true
        && presenceRows.table.unlogged == true && presenceRows.table.live == true
        && ddl.contains "CREATE TABLE \"durable_rows\""
        && ddl.contains "CREATE UNLOGGED TABLE \"cache_rows\""
        && ddl.contains "CREATE UNLOGGED TABLE \"presence_rows\""
        && s1.durable == s0.durable
        && s1.feed == s0.feed
        && s1.cache == ∅
        && s1.presence == ∅
        && h0 != h1
        && decide (s0.cache.Every fun r => r.score > 0)
        && !decide (s0.cache.Every fun r => r.score > 10)),
    ("hashable: ByteArray hashes deterministically and lanes_data BLOB rows/schemas derive Hashable",
      let a1 := "hello".toUTF8
      let a2 := "hello".toUTF8
      let b := "world".toUTF8
      let r1 : BlobRow := { id := 1, payload := a1 }
      let r2 : BlobRow := { id := 1, payload := a2 }
      let r3 : BlobRow := { id := 1, payload := b }
      let db1 : BlobDb := { blobRows := (∅ : Db.TableMap Int64 BlobRow).upsert 1 r1 }
      let db2 : BlobDb := { blobRows := (∅ : Db.TableMap Int64 BlobRow).upsert 1 r2 }
      let db3 : BlobDb := { blobRows := (∅ : Db.TableMap Int64 BlobRow).upsert 1 r3 }
      hash a1 == hash a2
        && hash a1 != hash b
        && hash r1 == hash r2
        && hash r1 != hash r3
        && hash db1 == hash db2
        && hash db1 != hash db3) ]

namespace ShadowCheck.Lanes

lanes_data inductive VarCtor where
  | x (x : Nat)
  | s
  deriving DecidableEq, _root_.Lanes.Json.ToJson, _root_.Lanes.Json.FromJson

lanes_data inductive SmallScalar where
  | s
  | x
  | a
  deriving DecidableEq, _root_.Lanes.ToJson, _root_.Lanes.FromJson, _root_.Lanes.Db.Scalar

lanes_data structure ShadowRow where
  id : Int64
  tag : SmallScalar
  deriving DecidableEq, _root_.Lanes.Json.ToJson, _root_.Lanes.Json.FromJson
  table shadowRows key id

example (v : VarCtor) : _root_.Lanes.FromJson.fromJson? (_root_.Lanes.ToJson.toJson v) = .ok v :=
  _root_.Lanes.LawfulJson.fromJson?_toJson v
example (r : ShadowRow) : shadowRows.ofRow (shadowRows.toRow r) = some r :=
  shadowRows.ofRow_toRow r

end ShadowCheck.Lanes

end LanesTests.Derive
