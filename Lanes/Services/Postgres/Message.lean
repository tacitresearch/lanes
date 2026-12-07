/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Services.Postgres.Bytes

/-!
# PostgreSQL's messages

The messages of the frontend/backend protocol, version 3.0, that a client of the extended query
protocol in text format sends (`Frontend`) and receives (`Backend`), as data; their bytes
(`Frontend.encode`, `Backend.encode`); what bytes are as messages (`Backend.decode`,
`Frontend.decode`); `CancelRequest` (`cancelRequest`); and the frames they come in, a type byte
and a length of four bytes that counts itself (`Frame.read`).

`Backend.decode` and `Frontend.encode` operate directly on `ByteArray` without intermediate
`List UInt8` conversions; `Lanes/Services/Postgres/MessageSound.lean` proves equivalence with
the `List UInt8` specifications (`Backend.decode_eq_decodeBody`, `Frontend.encode_eq_wire`) and
round trips for every message within its bounds (`Backend.read_encode`, `Frontend.decode_encode`).
-/

@[expose] public section

namespace Lanes.Postgres

/-- The state of the transaction that `ReadyForQuery` reports. -/
inductive TxStatus where
  | idle
  | inTx
  | failed
  deriving DecidableEq, Repr, Hashable

def TxStatus.byte : TxStatus → UInt8
  | .idle => 73
  | .inTx => 84
  | .failed => 69

def TxStatus.ofByte (b : UInt8) : Option TxStatus :=
  if b = 73 then some .idle else if b = 84 then some .inTx else if b = 69 then some .failed
  else none

/-- A column of a `RowDescription`. -/
structure Column where
  name : String
  table : Nat := 0
  position : Nat := 0
  type : Nat
  size : Nat
  modifier : Nat
  format : Nat := 0
  deriving DecidableEq, Repr, Hashable

/-- A field of an `ErrorResponse` or a `NoticeResponse`: its code (`C` for the SQLSTATE, `M`
for the message, `S` for the severity, …) and its value. -/
structure Field where
  code : UInt8
  value : String
  deriving DecidableEq, Repr, Hashable

inductive Backend where
  | authOk
  | authCleartext
  | authMd5 (salt : ByteArray)
  | authSasl (mechanisms : List String)
  | authSaslContinue (data : ByteArray)
  | authSaslFinal (data : ByteArray)
  | parameterStatus (name value : String)
  | backendKeyData (pid secret : Nat)
  | readyForQuery (status : TxStatus)
  | parseComplete
  | bindComplete
  | closeComplete
  | noData
  | portalSuspended
  | emptyQuery
  | rowDescription (columns : List Column)
  | dataRow (values : List (Option ByteArray))
  | commandComplete (tag : String)
  | errorResponse (fields : List Field)
  | noticeResponse (fields : List Field)
  | parameterDescription (types : List Nat)
  /-- A `NOTIFY` on a channel the session listens on, from the backend `pid`; it may come at any
  moment, between the answers to a request. -/
  | notificationResponse (pid : Nat) (channel payload : String)
  /-- `NegotiateProtocolVersion` (`'v'`): newest minor protocol version and unrecognized startup
  options reported by the server. -/
  | negotiateProtocolVersion (minorVersion : Nat) (unrecognized : List String)
  deriving DecidableEq

inductive Frontend where
  /-- The start-up message, protocol 3.0, with its parameters (`user`, `database`, …). -/
  | startup (params : List (String × String))
  | password (password : String)
  | saslInitial (mechanism : String) (data : ByteArray)
  | saslResponse (data : ByteArray)
  /-- A query of the simple protocol. -/
  | query (sql : String)
  | parse (statement sql : String) (types : List Nat)
  | bind (portal statement : String) (formats : List Nat) (params : List (Option ByteArray))
      (results : List Nat)
  | describe (portal : Bool) (name : String)
  | close (portal : Bool) (name : String)
  | execute (portal : String) (rows : Nat)
  | sync
  | terminate
  deriving DecidableEq

def protocol30 : Nat := 196608

/-- PostgreSQL out-of-band `CancelRequest` magic code (`0x04D2162E`). -/
private def cancelRequestCode : Nat := 80877102

/-! ## Direct `ByteArray` builders & cursor readers -/

def pushU16 (out : ByteArray) (n : Nat) : ByteArray :=
  (out.push (n / 256 % 256).toUInt8).push (n % 256).toUInt8

def pushU32 (out : ByteArray) (n : Nat) : ByteArray :=
  (((out.push (n / 16777216 % 256).toUInt8).push (n / 65536 % 256).toUInt8).push
    (n / 256 % 256).toUInt8).push (n % 256).toUInt8

def pushStr (out : ByteArray) (s : String) : ByteArray :=
  (out ++ s.toByteArray).push 0

def pushParam (out : ByteArray) (p : String × String) : ByteArray :=
  pushStr (pushStr out p.1) p.2

def pushValue (out : ByteArray) : Option ByteArray → ByteArray
  | none => pushU32 out 0xFFFFFFFF
  | some v => pushU32 out v.size ++ v

def pushList16 {α : Type} (push : ByteArray → α → ByteArray) (out : ByteArray) (as : List α) :
    ByteArray :=
  as.foldl push (pushU16 out as.length)

def pushTerminated {α : Type} (push : ByteArray → α → ByteArray) (out : ByteArray) (as : List α) :
    ByteArray :=
  (as.foldl push out).push 0

/-- Out-of-band PostgreSQL `CancelRequest`: 16 bytes (length 16, code 80877102, pid, secret). -/
@[no_expose] def cancelRequest (pid secret : Nat) : ByteArray :=
  pushU32 (pushU32 (pushU32 (pushU32 (ByteArray.emptyWithCapacity 16) 16) cancelRequestCode) pid)
    secret

abbrev BaRead (α : Type) := ByteArray → Nat → Option (α × Nat)

private def baByte : BaRead UInt8 := fun b pos =>
  (b[pos]?).map fun byte => (byte, pos + 1)

private def baU16 : BaRead Nat := fun b pos =>
  match b[pos]?, b[pos + 1]? with
  | some a, some c => some (a.toNat * 256 + c.toNat, pos + 2)
  | _, _ => none

private def baU32 : BaRead Nat := fun b pos =>
  match b[pos]?, b[pos + 1]?, b[pos + 2]?, b[pos + 3]? with
  | some a, some c, some d, some e =>
    some (((a.toNat * 256 + c.toNat) * 256 + d.toNat) * 256 + e.toNat, pos + 4)
  | _, _, _, _ => none

def baFindNul (b : ByteArray) : Nat → Nat → Option Nat
  | 0, _ => none
  | fuel + 1, i =>
    match b[i]? with
    | none => none
    | some byte => if byte = 0 then some i else baFindNul b fuel (i + 1)

private def baStr : BaRead String := fun b pos => do
  let nul ← baFindNul b (b.size - pos) pos
  let s ← String.fromUTF8? (b.extract pos nul)
  pure (s, nul + 1)

private def baParam : BaRead (String × String) := fun b pos => do
  let (name, pos) ← baStr b pos
  let (value, pos) ← baStr b pos
  pure ((name, value), pos)

private def baValue : BaRead (Option ByteArray) := fun b pos => do
  let (n, pos) ← baU32 b pos
  if n = 0xFFFFFFFF then pure (none, pos)
  else if pos + n ≤ b.size then pure (some (b.extract pos (pos + n)), pos + n)
  else none

private def baMany {α : Type} (r : BaRead α) : Nat → BaRead (List α)
  | 0, _, pos => some ([], pos)
  | n + 1, b, pos => do
    let (a, pos) ← r b pos
    let (as, pos) ← baMany r n b pos
    pure (a :: as, pos)

private def baList16 {α : Type} (r : BaRead α) : BaRead (List α) := fun b pos => do
  let (n, pos) ← baU16 b pos
  baMany r n b pos

def baTerminated {α : Type} (r : BaRead α) : Nat → BaRead (List α)
  | 0, _, _ => none
  | fuel + 1, b, pos =>
    match b[pos]? with
    | none => none
    | some byte =>
      if byte = 0 then some ([], pos + 1)
      else do
        let (a, pos) ← r b pos
        let (as, pos) ← baTerminated r fuel b pos
        pure (a :: as, pos)

private def baWhole {α : Type} (r : BaRead α) (b : ByteArray) (pos : Nat := 0) : Option α :=
  match r b pos with
  | some (a, endPos) => if endPos == b.size then some a else none
  | none => none

/-! ## Fields -/

def Column.put (c : Column) : List UInt8 :=
  putStr c.name ++ putU32 c.table ++ putU16 c.position ++ putU32 c.type ++ putU16 c.size
    ++ putU32 c.modifier ++ putU16 c.format

def Column.get : Parse Column := fun bytes => do
  let (name, bytes) ← getStr bytes
  let (table, bytes) ← getU32 bytes
  let (position, bytes) ← getU16 bytes
  let (type, bytes) ← getU32 bytes
  let (size, bytes) ← getU16 bytes
  let (modifier, bytes) ← getU32 bytes
  let (format, bytes) ← getU16 bytes
  pure ({ name, table, position, type, size, modifier, format }, bytes)

private def Column.baGet : BaRead Column := fun b pos => do
  let (name, pos) ← baStr b pos
  let (table, pos) ← baU32 b pos
  let (position, pos) ← baU16 b pos
  let (type, pos) ← baU32 b pos
  let (size, pos) ← baU16 b pos
  let (modifier, pos) ← baU32 b pos
  let (format, pos) ← baU16 b pos
  pure ({ name, table, position, type, size, modifier, format }, pos)

private def Column.Ok (c : Column) : Prop :=
  Plain c.name ∧ c.table < 4294967296 ∧ c.position < 65536 ∧ c.type < 4294967296
    ∧ c.size < 65536 ∧ c.modifier < 4294967296 ∧ c.format < 65536

def Field.put (f : Field) : List UInt8 := f.code :: putStr f.value

def Field.get : Parse Field := fun bytes => do
  let (code, bytes) ← byte bytes
  let (value, bytes) ← getStr bytes
  pure ({ code, value }, bytes)

private def Field.baGet : BaRead Field := fun b pos => do
  let (code, pos) ← baByte b pos
  let (value, pos) ← baStr b pos
  pure ({ code, value }, pos)

def Field.Ok (f : Field) : Prop := f.code ≠ 0 ∧ Plain f.value

def getFields (bytes : List UInt8) : Option (List Field) :=
  whole (getTerminated Field.get bytes.length) bytes

def getNames (bytes : List UInt8) : Option (List String) :=
  whole (getTerminated getStr bytes.length) bytes

/-- A name in a list ended by an empty one, as SASL's mechanisms and the start-up's parameters
are. -/
def Named (s : String) : Prop := Plain s ∧ s ≠ ""

def putParam (p : String × String) : List UInt8 := putStr p.1 ++ putStr p.2

def getParam : Parse (String × String) := fun bytes => do
  let (name, bytes) ← getStr bytes
  let (value, bytes) ← getStr bytes
  pure ((name, value), bytes)

/-! ## The backend's messages -/

namespace Backend

def tag : Backend → UInt8
  | authOk | authCleartext | authMd5 _ | authSasl _ | authSaslContinue _ | authSaslFinal _ => 82
  | parameterStatus .. => 83
  | backendKeyData .. => 75
  | readyForQuery _ => 90
  | parseComplete => 49
  | bindComplete => 50
  | closeComplete => 51
  | noData => 110
  | portalSuspended => 115
  | emptyQuery => 73
  | rowDescription _ => 84
  | dataRow _ => 68
  | commandComplete _ => 67
  | errorResponse _ => 69
  | noticeResponse _ => 78
  | parameterDescription _ => 116
  | notificationResponse .. => 65
  | negotiateProtocolVersion .. => 118

def body : Backend → List UInt8
  | authOk => putU32 0
  | authCleartext => putU32 3
  | authMd5 salt => putU32 5 ++ salt.data.toList
  | authSasl mechanisms => putU32 10 ++ putTerminated putStr mechanisms
  | authSaslContinue data => putU32 11 ++ data.data.toList
  | authSaslFinal data => putU32 12 ++ data.data.toList
  | parameterStatus name value => putStr name ++ putStr value
  | backendKeyData pid secret => putU32 pid ++ putU32 secret
  | readyForQuery status => [status.byte]
  | parseComplete | bindComplete | closeComplete | noData | portalSuspended | emptyQuery => []
  | rowDescription columns => putList16 Column.put columns
  | dataRow values => putList16 putValue values
  | commandComplete tag => putStr tag
  | errorResponse fields | noticeResponse fields => putTerminated Field.put fields
  | parameterDescription types => putList16 putU32 types
  | notificationResponse pid channel payload => putU32 pid ++ putParam (channel, payload)
  | negotiateProtocolVersion minor unrecognized =>
    putU32 minor ++ putU32 unrecognized.length ++ unrecognized.flatMap putStr

@[no_expose] def Ok : Backend → Prop
  | authMd5 salt => salt.size = 4
  | authSasl mechanisms => ∀ m ∈ mechanisms, Named m
  | parameterStatus name value => Plain name ∧ Plain value
  | backendKeyData pid secret => pid < 4294967296 ∧ secret < 4294967296
  | rowDescription columns => columns.length < 65536 ∧ ∀ c ∈ columns, c.Ok
  | dataRow values => values.length < 65536 ∧ ∀ v ∈ values, ValueOk v
  | commandComplete tag => Plain tag
  | errorResponse fields | noticeResponse fields => ∀ f ∈ fields, f.Ok
  | parameterDescription types => types.length < 65536 ∧ ∀ t ∈ types, t < 4294967296
  | notificationResponse pid channel payload => pid < 4294967296 ∧ Plain channel ∧ Plain payload
  | negotiateProtocolVersion minor unrecognized =>
    minor < 4294967296 ∧ unrecognized.length < 4294967296 ∧ ∀ o ∈ unrecognized, Plain o
  | _ => True

def decodeAuth (bytes : List UInt8) : Option Backend :=
  match getU32 bytes with
  | some (0, []) => some authOk
  | some (3, []) => some authCleartext
  | some (5, salt) => if salt.length = 4 then some (authMd5 ⟨salt.toArray⟩) else none
  | some (10, rest) => (getNames rest).map authSasl
  | some (11, data) => some (authSaslContinue ⟨data.toArray⟩)
  | some (12, data) => some (authSaslFinal ⟨data.toArray⟩)
  | _ => none

def decodeBody (tag : UInt8) (bytes : List UInt8) : Option Backend :=
  if tag = 82 then decodeAuth bytes
  else if tag = 83 then (whole getParam bytes).map fun (n, v) => parameterStatus n v
  else if tag = 75 then
    (whole (fun b => do
      let (pid, b) ← getU32 b
      let (secret, b) ← getU32 b
      pure ((pid, secret), b)) bytes).map fun (p, s) => backendKeyData p s
  else if tag = 90 then
    match bytes with
    | [b] => (TxStatus.ofByte b).map readyForQuery
    | _ => none
  else if tag = 84 then (whole (getList16 Column.get) bytes).map rowDescription
  else if tag = 68 then (whole (getList16 getValue) bytes).map dataRow
  else if tag = 67 then (whole getStr bytes).map commandComplete
  else if tag = 69 then (getFields bytes).map errorResponse
  else if tag = 78 then (getFields bytes).map noticeResponse
  else if tag = 116 then (whole (getList16 getU32) bytes).map parameterDescription
  else if tag = 65 then
    (whole (fun b => do
      let (pid, b) ← getU32 b
      let (p, b) ← getParam b
      pure ((pid, p), b)) bytes).map fun (pid, channel, payload) => notificationResponse pid channel payload
  else if tag = 118 then
    (whole (fun b => do
      let (minor, b) ← getU32 b
      let (count, b) ← getU32 b
      let (unrecognized, b) ← many getStr count b
      pure ((minor, unrecognized), b)) bytes).map fun (m, u) => negotiateProtocolVersion m u
  else if bytes = [] then
    if tag = 49 then some parseComplete
    else if tag = 50 then some bindComplete
    else if tag = 51 then some closeComplete
    else if tag = 110 then some noData
    else if tag = 115 then some portalSuspended
    else if tag = 73 then some emptyQuery
    else none
  else none

private def decodeAuthBa (b : ByteArray) : Option Backend :=
  match baU32 b 0 with
  | some (0, pos) => if pos == b.size then some authOk else none
  | some (3, pos) => if pos == b.size then some authCleartext else none
  | some (5, pos) => if b.size - pos == 4 then some (authMd5 (b.extract pos b.size)) else none
  | some (10, pos) =>
    (baWhole (baTerminated baStr (b.size - pos)) b pos).map authSasl
  | some (11, pos) => some (authSaslContinue (b.extract pos b.size))
  | some (12, pos) => some (authSaslFinal (b.extract pos b.size))
  | _ => none

/-- The message in a frame's body, decoded directly from `ByteArray` without `List UInt8` conversion. -/
@[no_expose] def decode (tag : UInt8) (body : ByteArray) : Option Backend :=
  if tag = 82 then decodeAuthBa body
  else if tag = 83 then (baWhole baParam body).map fun (n, v) => parameterStatus n v
  else if tag = 75 then
    (baWhole (fun b pos => do
      let (pid, pos) ← baU32 b pos
      let (secret, pos) ← baU32 b pos
      pure ((pid, secret), pos)) body).map fun (p, s) => backendKeyData p s
  else if tag = 90 then
    if body.size == 1 then (body[0]?).bind fun b => (TxStatus.ofByte b).map readyForQuery
    else none
  else if tag = 84 then (baWhole (baList16 Column.baGet) body).map rowDescription
  else if tag = 68 then (baWhole (baList16 baValue) body).map dataRow
  else if tag = 67 then (baWhole baStr body).map commandComplete
  else if tag = 69 then (baWhole (baTerminated Field.baGet body.size) body).map errorResponse
  else if tag = 78 then (baWhole (baTerminated Field.baGet body.size) body).map noticeResponse
  else if tag = 116 then (baWhole (baList16 baU32) body).map parameterDescription
  else if tag = 65 then
    (baWhole (fun b pos => do
      let (pid, pos) ← baU32 b pos
      let (p, pos) ← baParam b pos
      pure ((pid, p), pos)) body).map fun (pid, channel, payload) => notificationResponse pid channel payload
  else if tag = 118 then
    (baWhole (fun b pos => do
      let (minor, pos) ← baU32 b pos
      let (count, pos) ← baU32 b pos
      let (unrecognized, pos) ← baMany baStr count b pos
      pure ((minor, unrecognized), pos)) body).map fun (m, u) => negotiateProtocolVersion m u
  else if body.size == 0 then
    if tag = 49 then some parseComplete
    else if tag = 50 then some bindComplete
    else if tag = 51 then some closeComplete
    else if tag = 110 then some noData
    else if tag = 115 then some portalSuspended
    else if tag = 73 then some emptyQuery
    else none
  else none

end Backend

/-! ## The frontend's messages -/

namespace Frontend

/-- What the server expects next, which says what a `p` message is. -/
inductive Expect where
  | startup
  | password
  | saslInitial
  | saslResponse
  | query
  deriving DecidableEq

def expect : Frontend → Expect
  | startup _ => .startup
  | password _ => .password
  | saslInitial .. => .saslInitial
  | saslResponse _ => .saslResponse
  | _ => .query

def tag : Frontend → UInt8
  | startup _ => 0
  | password _ | saslInitial .. | saslResponse _ => 112
  | query _ => 81
  | parse .. => 80
  | bind .. => 66
  | describe .. => 68
  | close .. => 67
  | execute .. => 69
  | sync => 83
  | terminate => 88

def body : Frontend → List UInt8
  | startup params => putU32 protocol30 ++ putTerminated putParam params
  | password p => putStr p
  | saslInitial mechanism data => putStr mechanism ++ putU32 data.size ++ data.data.toList
  | saslResponse data => data.data.toList
  | query sql => putStr sql
  | parse statement sql types => putStr statement ++ putStr sql ++ putList16 putU32 types
  | bind portal statement formats params results =>
    putStr portal ++ putStr statement ++ putList16 putU16 formats ++ putList16 putValue params
      ++ putList16 putU16 results
  | describe portal name => (if portal then 80 else 83) :: putStr name
  | close portal name => (if portal then 80 else 83) :: putStr name
  | execute portal rows => putStr portal ++ putU32 rows
  | sync | terminate => []

def encodeBody : Frontend → ByteArray
  | startup params => pushTerminated pushParam (pushU32 .empty protocol30) params
  | password p => pushStr .empty p
  | saslInitial mechanism data => pushU32 (pushStr .empty mechanism) data.size ++ data
  | saslResponse data => data
  | query sql => pushStr .empty sql
  | parse statement sql types =>
    pushList16 pushU32 (pushStr (pushStr .empty statement) sql) types
  | bind portal statement formats params results =>
    let b := pushStr (pushStr .empty portal) statement
    let b := pushList16 pushU16 b formats
    let b := pushList16 pushValue b params
    pushList16 pushU16 b results
  | describe portal name => pushStr ((ByteArray.emptyWithCapacity (name.utf8ByteSize + 2)).push (if portal then 80 else 83)) name
  | close portal name => pushStr ((ByteArray.emptyWithCapacity (name.utf8ByteSize + 2)).push (if portal then 80 else 83)) name
  | execute portal rows => pushU32 (pushStr .empty portal) rows
  | sync | terminate => .empty

def Ok : Frontend → Prop
  | startup params => ∀ p ∈ params, Named p.1 ∧ Plain p.2
  | password p => Plain p
  | saslInitial mechanism data => Plain mechanism ∧ data.size < 0x80000000
  | query sql => Plain sql
  | parse statement sql types =>
    Plain statement ∧ Plain sql ∧ types.length < 65536 ∧ ∀ t ∈ types, t < 4294967296
  | bind portal statement formats params results =>
    Plain portal ∧ Plain statement ∧ (formats.length < 65536 ∧ ∀ f ∈ formats, f < 65536)
      ∧ (params.length < 65536 ∧ ∀ v ∈ params, ValueOk v)
      ∧ (results.length < 65536 ∧ ∀ f ∈ results, f < 65536)
  | describe _ name => Plain name
  | close _ name => Plain name
  | execute portal rows => Plain portal ∧ rows < 4294967296
  | _ => True

/-- The bytes of a message: the start-up message has no type byte. -/
def wire (m : Frontend) : List UInt8 :=
  match m with
  | startup _ => putU32 (m.body.length + 4) ++ m.body
  | _ => m.tag :: putU32 (m.body.length + 4) ++ m.body

/-- Encode a frontend message directly to `ByteArray` without `List UInt8` conversion. -/
def encode (m : Frontend) : ByteArray :=
  let b := m.encodeBody
  match m with
  | startup _ => pushU32 (ByteArray.emptyWithCapacity (b.size + 4)) (b.size + 4) ++ b
  | _ => pushU32 ((ByteArray.emptyWithCapacity (b.size + 5)).push m.tag) (b.size + 4) ++ b

/-- Append an encoded frontend message directly into `out`. -/
def pushWire (out : ByteArray) (m : Frontend) : ByteArray :=
  let b := m.encodeBody
  match m with
  | startup _ => pushU32 out (b.size + 4) ++ b
  | _ => pushU32 (out.push m.tag) (b.size + 4) ++ b

def decodeBody (expect : Expect) (tag : UInt8) (bytes : List UInt8) : Option Frontend :=
  match expect with
  | .startup => none
  | .password => if tag = 112 then (whole getStr bytes).map password else none
  | .saslInitial =>
    if tag = 112 then
      (whole (fun b => do
        let (mechanism, b) ← getStr b
        let (n, b) ← getU32 b
        let (data, b) ← take n b
        pure ((mechanism, data), b)) bytes).map fun (m, d) => saslInitial m ⟨d.toArray⟩
    else none
  | .saslResponse => if tag = 112 then some (saslResponse ⟨bytes.toArray⟩) else none
  | .query =>
    if tag = 81 then (whole getStr bytes).map query
    else if tag = 80 then
      (whole (fun b => do
        let (statement, b) ← getStr b
        let (sql, b) ← getStr b
        let (types, b) ← getList16 getU32 b
        pure (parse statement sql types, b)) bytes)
    else if tag = 66 then
      (whole (fun b => do
        let (portal, b) ← getStr b
        let (statement, b) ← getStr b
        let (formats, b) ← getList16 getU16 b
        let (params, b) ← getList16 getValue b
        let (results, b) ← getList16 getU16 b
        pure (bind portal statement formats params results, b)) bytes)
    else if tag = 68 then
      match bytes with
      | k :: rest =>
        if k = 80 then (whole getStr rest).map (describe true)
        else if k = 83 then (whole getStr rest).map (describe false)
        else none
      | [] => none
    else if tag = 67 then
      match bytes with
      | k :: rest =>
        if k = 80 then (whole getStr rest).map (close true)
        else if k = 83 then (whole getStr rest).map (close false)
        else none
      | [] => none
    else if tag = 69 then
      (whole (fun b => do
        let (portal, b) ← getStr b
        let (rows, b) ← getU32 b
        pure (execute portal rows, b)) bytes)
    else if bytes = [] then
      if tag = 83 then some sync else if tag = 88 then some terminate else none
    else none

def decodeStartup (bytes : List UInt8) : Option Frontend :=
  match getU32 bytes with
  | some (n, body) =>
    if n = body.length + 4 then
      match getU32 body with
      | some (v, rest) =>
        if v = protocol30 then (whole (getTerminated getParam rest.length) rest).map startup
        else none
      | none => none
    else none
  | none => none

/-- One whole message, as a server reads it when it expects `expect`. -/
def decode (expect : Expect) (bytes : ByteArray) : Option Frontend :=
  match expect, bytes.data.toList with
  | .startup, list => decodeStartup list
  | _, tag :: rest =>
    match getU32 rest with
    | some (n, body) => if n = body.length + 4 then decodeBody expect tag body else none
    | none => none
  | _, [] => none

end Frontend

/-! ## Frames -/

namespace Backend

def wire (m : Backend) : List UInt8 := m.tag :: putU32 (m.body.length + 4) ++ m.body

def encode (m : Backend) : ByteArray := ⟨m.wire.toArray⟩

end Backend

inductive Frame where
  | more
  /-- A frame of type `tag`; the next starts at `next`. -/
  | done (tag : UInt8) (body : ByteArray) (next : Nat)
  /-- A length below four, which cannot be, or above `message_max`. -/
  | refuse


/-- The frame at `pos` in `buffer`, if it is all there. `message_max` bounds its length, which
counts the four bytes of the length and not the type byte. -/
def Frame.read (message_max : Nat) (buffer : ByteArray) (pos : Nat) : Frame :=
  match buffer[pos]?, buffer[pos + 1]?, buffer[pos + 2]?, buffer[pos + 3]?, buffer[pos + 4]? with
  | some tag, some a, some b, some c, some d =>
    let length := ((a.toNat * 256 + b.toNat) * 256 + c.toNat) * 256 + d.toNat
    if length < 4 ∨ message_max < length then .refuse
    else if pos + 1 + length ≤ buffer.size then
      .done tag (buffer.extract (pos + 5) (pos + 1 + length)) (pos + 1 + length)
    else .more
  | _, _, _, _, _ => .more

end Lanes.Postgres
