/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Web.Http.Basic
public import Lanes.Web.Http.Grammar

/-!
HTTP/1.1 on the wire, as pure functions: a request as the bytes a client sends, and the bytes a
server answers with as a response. The client adapter (`Lanes.Web.IO.Client`) only moves these
bytes over a socket, and asks `Response.Reader.receive` at each arrival whether to go on: it reads
the response from its start only once an answer is due.

The writer frames the request itself: the caller's headers cannot change where the message ends
or add a line (`Request.fields_framing`, `Request.head_plain`). The reader is total, never
reads outside the bytes it is given, and answers `none` to anything it does not understand.
`Response.wire` and `Response.wireChunked` write responses the way a server does, so that
`Lanes.Web.Http.WireSound` can say what the reader makes of them and of every start of them.
-/

@[expose] public section

namespace Lanes.Http

/-- Whether a header of this name says where a message ends or whom it is for. The writer
sets those itself. -/
def frames (name : String) : Bool :=
  ["host", "connection", "content-length", "transfer-encoding"].contains name.toLower

namespace Request

def target (r : Request) : String :=
  let pairs := r.query.map fun (k, v) => percentEncode k ++ "=" ++ percentEncode v
  let query := if pairs.isEmpty then "" else "?" ++ "&".intercalate pairs
  "/" ++ "/".intercalate (r.path.map percentEncode) ++ query

/-- Whether one of the caller's headers is written. It is left out if its name is not a token,
if its value has a control character other than tab, or if it `frames` the message. -/
def kept (field : String × String) : Bool :=
  token field.1 && field.2.toList.all plain && !frames field.1

/-- The headers as written: the writer's own, then the caller's. -/
def fields (r : Request) (host : String) : List (String × String) :=
  [("Host", host), ("Connection", "close"), ("Content-Length", toString r.body.size)]
    ++ r.headers.filter kept

def head (r : Request) (host : String) : List String :=
  let method := match r.method with
    | .get => "GET" | .head => "HEAD" | .post => "POST" | .put => "PUT" | .patch => "PATCH" | .delete => "DELETE" | .options => "OPTIONS"
  (method ++ " " ++ r.target ++ " HTTP/1.1")
    :: (r.fields host).map fun (name, value) => name ++ ": " ++ value

/-- The bytes of a request to `host`: the lines of the head, each ended by CRLF, a blank line
and the body. `none` for a host that is empty or has a character that is not visible ASCII.
The path and query are escaped. -/
def wire (r : Request) (host : String) : Option ByteArray :=
  if host != "" && host.toList.all visible then
    some (("\r\n".intercalate (r.head host) ++ "\r\n\r\n").toUTF8 ++ r.body)
  else none

end Request

private theorem toLower_eq_iff (s t : String) :
    s.toLower = t ↔ s.toList.map Char.toLower = t.toList := by
  rw [← String.toList_inj, String.toLower, String.toList_map]

private theorem all_plain_of_visible {chars : List Char} (h : chars.all visible) :
    chars.all plain :=
  List.all_eq_true.mpr fun c mem => plain_of_visible (List.all_eq_true.mp h c mem)

private theorem percentEncodeByte_visible : ∀ b : UInt8, (percentEncodeByte b).all visible := by
  decide

private theorem percentEncode_visible (s : String) : (percentEncode s).toList.all visible := by
  simp only [percentEncode, String.toList_ofList, List.all_flatMap]
  exact List.all_eq_true.mpr fun b _ => percentEncodeByte_visible b

private theorem all_intercalate {α : Type} (p : α → Bool) (sep : List α) (hsep : sep.all p) :
    ∀ parts : List (List α), (∀ part ∈ parts, part.all p) → (sep.intercalate parts).all p
  | [], _ => rfl
  | [part], h => by simpa using h part
  | part :: next :: parts, h => by
    rw [List.intercalate_cons_cons, List.all_append, List.all_append,
      h part (List.mem_cons_self ..), hsep, all_intercalate p sep hsep (next :: parts)
        fun part mem => h part (List.mem_cons_of_mem _ mem)]
    rfl

namespace Request

/-- Of the headers that frame the message, the writer's own are written and no other: one
`Host`, one `Connection`, one `Content-Length` and no `Transfer-Encoding`, whatever the
caller's headers are. -/
theorem fields_framing (r : Request) (host : String) :
    (r.fields host).filter (frames ·.1)
      = [("Host", host), ("Connection", "close"), ("Content-Length", toString r.body.size)] := by
  have dropped : (r.headers.filter kept).filter (frames ·.1) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro field mem
    have passed := (List.mem_filter.mp mem).2
    simp only [Request.kept, Bool.and_eq_true, Bool.not_eq_true'] at passed
    simp [passed.2]
  rw [fields, List.filter_append, dropped, List.append_nil]
  simp [frames, toLower_eq_iff]

theorem fields_contentLength (r : Request) (host : String) :
    ((r.fields host).filter (·.1.toLower == "content-length")).length = 1 := by
  have narrowed : (r.fields host).filter (·.1.toLower == "content-length")
      = ((r.fields host).filter (frames ·.1)).filter (·.1.toLower == "content-length") := by
    rw [List.filter_filter]
    apply List.filter_congr
    intro field _
    by_cases h : field.1.toLower = "content-length" <;> simp [h, frames]
  rw [narrowed, fields_framing]
  simp [toLower_eq_iff]

theorem fields_transferEncoding (r : Request) (host : String) :
    ∀ field ∈ r.fields host, field.1.toLower ≠ "transfer-encoding" := by
  intro field mem h
  have own : field ∈ (r.fields host).filter (frames ·.1) :=
    List.mem_filter.mpr ⟨mem, by simp [h, frames]⟩
  rw [fields_framing] at own
  simp at own
  rcases own with rfl | rfl | rfl <;> simp [toLower_eq_iff] at h

/-- Every name written is a token, so it has no colon and no blank: a line of the head is read
back with the name it was written with. -/
theorem fields_token (r : Request) (host : String) : ∀ field ∈ r.fields host, token field.1 := by
  intro field mem
  rcases List.mem_append.mp mem with own | caller
  · simp at own
    rcases own with rfl | rfl | rfl <;> simp [token, tokenChar]
  · have passed := (List.mem_filter.mp caller).2
    simp only [Request.kept, Bool.and_eq_true] at passed
    exact passed.1.1

/-- The target has no blank and no control character, whatever the path and the query. -/
theorem target_visible (r : Request) : r.target.toList.all visible := by
  have pair : ∀ part ∈ (r.query.map fun (k, v) => percentEncode k ++ "=" ++ percentEncode v).map
      String.toList, part.all visible := by
    intro part mem
    simp only [List.map_map, List.mem_map, Function.comp_apply] at mem
    obtain ⟨⟨k, v⟩, _, rfl⟩ := mem
    simp only [String.toList_append, List.all_append, percentEncode_visible, Bool.and_true,
      Bool.true_and]
    decide
  have segment : ∀ part ∈ (r.path.map percentEncode).map String.toList, part.all visible := by
    intro part mem
    simp only [List.map_map, List.mem_map, Function.comp_apply] at mem
    obtain ⟨s, _, rfl⟩ := mem
    exact percentEncode_visible s
  simp only [target, String.toList_append, List.all_append, String.toList_intercalate,
    Bool.and_eq_true]
  refine ⟨⟨by decide, all_intercalate _ _ (by decide) _ segment⟩, ?_⟩
  split
  · decide
  · simp only [String.toList_append, List.all_append, String.toList_intercalate, Bool.and_eq_true]
    exact ⟨by decide, all_intercalate _ _ (by decide) _ pair⟩

private theorem fields_plain (r : Request) (host : String) (h : host.toList.all visible) :
    ∀ field ∈ r.fields host, field.2.toList.all plain := by
  intro field mem
  rcases List.mem_append.mp mem with own | caller
  · simp at own
    rcases own with rfl | rfl | rfl
    · exact all_plain_of_visible h
    · decide
    · refine List.all_eq_true.mpr fun c mem => plain_of_visible (visible_of_tokenChar ?_)
      have digit : c ∈ Nat.toDigits 10 r.body.size := by
        simpa [Nat.toString_eq_repr, Nat.toList_repr] using mem
      simp [tokenChar, Char.isAlphanum, Nat.isDigit_of_mem_toDigits (by decide) (by decide) digit]
  · have passed := (List.mem_filter.mp caller).2
    simp only [Request.kept, Bool.and_eq_true] at passed
    exact passed.1.2

/-- No line of a head that is written has a control character other than tab. So none has a
CR or an LF, and the lines a server reads are the lines written. -/
theorem head_plain (r : Request) (host : String) (sent : (r.wire host).isSome) :
    ∀ line ∈ r.head host, line.toList.all plain := by
  have h : host.toList.all visible := by
    simp only [wire] at sent
    split at sent
    · simp_all
    · simp at sent
  intro line mem
  rcases List.mem_cons.mp mem with rfl | mem
  · simp only [String.toList_append, List.all_append, Bool.and_eq_true]
    refine ⟨⟨⟨?_, by decide⟩, all_plain_of_visible r.target_visible⟩, by decide⟩
    cases r.method <;> decide
  · obtain ⟨⟨name, value⟩, written, rfl⟩ := List.mem_map.mp mem
    have name_token := r.fields_token host _ written
    simp only [token, Bool.and_eq_true] at name_token
    simp only [String.toList_append, List.all_append, Bool.and_eq_true]
    refine ⟨⟨?_, by decide⟩, r.fields_plain host h _ written⟩
    exact List.all_eq_true.mpr fun c mem =>
      plain_of_visible (visible_of_tokenChar (List.all_eq_true.mp name_token.2 c mem))

/-- The head of `r` sent as `HEAD`: the request line names `HEAD`, the headers are `head`'s. -/
def headOnly (r : Request) (host : String) : List String :=
  ("HEAD " ++ r.target ++ " HTTP/1.1") :: (r.head host).tail

/-- The bytes of `r` sent as a `HEAD` request, whatever its method; `none` where `wire` gives
none. -/
def wireHead (r : Request) (host : String) : Option ByteArray :=
  if host != "" && host.toList.all visible then
    some (("\r\n".intercalate (r.headOnly host) ++ "\r\n\r\n").toUTF8 ++ r.body)
  else none

/-- As `head_plain`, for a request sent as `HEAD`. -/
theorem headOnly_plain (r : Request) (host : String) (sent : (r.wireHead host).isSome) :
    ∀ line ∈ r.headOnly host, line.toList.all plain := by
  have sent' : (r.wire host).isSome := by
    simp only [wireHead] at sent
    simp only [wire]
    split at sent <;> simp_all
  intro line mem
  rcases List.mem_cons.mp mem with rfl | mem
  · simp only [String.toList_append, List.all_append, Bool.and_eq_true]
    exact ⟨⟨by decide, all_plain_of_visible r.target_visible⟩, by decide⟩
  · exact r.head_plain host sent' line (List.mem_of_mem_tail mem)

/-- Headers as written for a pooled keep-alive connection (`Connection: keep-alive`). -/
def fieldsKeepAlive (r : Request) (host : String) : List (String × String) :=
  [("Host", host), ("Connection", "keep-alive"), ("Content-Length", toString r.body.size)]
    ++ r.headers.filter kept

theorem fieldsKeepAlive_framing (r : Request) (host : String) :
    (r.fieldsKeepAlive host).filter (frames ·.1)
      = [("Host", host), ("Connection", "keep-alive"), ("Content-Length", toString r.body.size)] := by
  have dropped : (r.headers.filter kept).filter (frames ·.1) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro field mem
    have passed := (List.mem_filter.mp mem).2
    simp only [Request.kept, Bool.and_eq_true, Bool.not_eq_true'] at passed
    simp [passed.2]
  rw [fieldsKeepAlive, List.filter_append, dropped, List.append_nil]
  simp [frames, toLower_eq_iff]

private def headKeepAlive (r : Request) (host : String) : List String :=
  let method := match r.method with
    | .get => "GET" | .head => "HEAD" | .post => "POST" | .put => "PUT" | .patch => "PATCH" | .delete => "DELETE" | .options => "OPTIONS"
  (method ++ " " ++ r.target ++ " HTTP/1.1")
    :: (r.fieldsKeepAlive host).map fun (name, value) => name ++ ": " ++ value

/-- The bytes of a request sent on a pooled HTTP/1.1 keep-alive connection. -/
@[no_expose] def wireKeepAlive (r : Request) (host : String) : Option ByteArray :=
  if host != "" && host.toList.all visible then
    some (("\r\n".intercalate (r.headKeepAlive host) ++ "\r\n\r\n").toUTF8 ++ r.body)
  else none

/-- Every line of a pooled keep-alive head has no control character other than tab. -/
private theorem headKeepAlive_plain (r : Request) (host : String) (sent : (r.wireKeepAlive host).isSome) :
    ∀ line ∈ r.headKeepAlive host, line.toList.all plain := by
  have h : host.toList.all visible := by
    simp only [wireKeepAlive] at sent
    split at sent
    · simp_all
    · simp at sent
  intro line mem
  rcases List.mem_cons.mp mem with rfl | mem
  · simp only [String.toList_append, List.all_append, Bool.and_eq_true]
    refine ⟨⟨⟨?_, by decide⟩, all_plain_of_visible r.target_visible⟩, by decide⟩
    cases r.method <;> decide
  · obtain ⟨⟨name, value⟩, written, rfl⟩ := List.mem_map.mp mem
    have htok : token name := by
      rcases List.mem_append.mp written with own | caller
      · simp at own
        rcases own with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [token, tokenChar]
      · have passed := (List.mem_filter.mp caller).2
        simp only [Request.kept, Bool.and_eq_true] at passed
        exact passed.1.1
    have hpl : value.toList.all plain := by
      rcases List.mem_append.mp written with own | caller
      · simp at own
        rcases own with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact all_plain_of_visible h
        · decide
        · refine List.all_eq_true.mpr fun c mem => plain_of_visible (visible_of_tokenChar ?_)
          have digit : c ∈ Nat.toDigits 10 r.body.size := by
            simpa [Nat.toString_eq_repr, Nat.toList_repr] using mem
          simp [tokenChar, Char.isAlphanum, Nat.isDigit_of_mem_toDigits (by decide) (by decide) digit]
      · have passed := (List.mem_filter.mp caller).2
        simp only [Request.kept, Bool.and_eq_true] at passed
        exact passed.1.2
    simp only [token, Bool.and_eq_true] at htok
    simp only [String.toList_append, List.all_append, Bool.and_eq_true]
    refine ⟨⟨?_, by decide⟩, hpl⟩
    exact List.all_eq_true.mpr fun c mem =>
      plain_of_visible (visible_of_tokenChar (List.all_eq_true.mp htok.2 c mem))

/-- The bytes of `r` sent as `HEAD` on a pooled HTTP/1.1 keep-alive connection. -/
@[no_expose] def wireHeadKeepAlive (r : Request) (host : String) : Option ByteArray :=
  if host != "" && host.toList.all visible then
    let lines := ("HEAD " ++ r.target ++ " HTTP/1.1") :: (r.headKeepAlive host).tail
    some (("\r\n".intercalate lines ++ "\r\n\r\n").toUTF8 ++ r.body)
  else none

end Request

/-- What a reader makes of the bytes it has so far: it needs more, or it is done, with a value
or with `none` for bytes that are no good. -/
inductive Reading (α : Type) where
  | more
  | done (answer : Option α)
  deriving DecidableEq, Repr

def Reading.map {α β : Type} (f : α → β) : Reading α → Reading β
  | .more => .more
  | .done answer => .done (answer.map f)

/-- The index just after the first blank line (`\r\n\r\n`) that starts at `pos` or later. -/
def headEnd (bytes : ByteArray) (pos : Nat := 0) : Option Nat :=
  if h : pos + 3 < bytes.size then
    if bytes[pos] == 13 && bytes[pos + 1] == 10 && bytes[pos + 2] == 13 && bytes[pos + 3] == 10
    then some (pos + 4)
    else headEnd bytes (pos + 1)
  else none
termination_by bytes.size - pos

/-- The index just after a CRLF at `pos`. -/
def crlf (bytes : ByteArray) (pos : Nat) : Reading Nat :=
  if h : pos + 1 < bytes.size then
    if bytes[pos] == 13 && bytes[pos + 1] == 10 then .done (some (pos + 2)) else .done none
  else if h : pos < bytes.size then
    if bytes[pos] == 13 then .more else .done none
  else .more

/-- The first index from `pos` on, and at most `fuel` further, whose byte fails `keep`. -/
def skip (bytes : ByteArray) (keep : UInt8 → Bool) : (fuel pos : Nat) → Nat
  | 0, pos => pos
  | fuel + 1, pos => if bytes[pos]?.any keep then skip bytes keep fuel (pos + 1) else pos

/-- The number written in hex digits from `pos` on, at most `fuel` of them, and the index after
those read. -/
def hex (bytes : ByteArray) : (fuel pos value : Nat) → Nat × Nat
  | 0, pos, value => (value, pos)
  | fuel + 1, pos, value =>
    match bytes[pos]?.bind fun b => hexValue? (Char.ofNat b.toNat) with
    | some digit => hex bytes fuel (pos + 1) (value * 16 + digit)
    | none => (value, pos)

/-- Every limit is explicit. A size of more digits, or a longer run of blanks or
extension after it, is refused. -/
def chunkSizeDigits_max : Nat := 16

def chunkExtensionBytes_max : Nat := 256

/-- Where the CRLF of a size line whose digits end at `pos` should be: after blanks, and after
the extension if a `;` starts one. -/
def sizeLineEnd (bytes : ByteArray) (pos : Nat) : Nat :=
  let blanksEnd := skip bytes (fun b => b == 32 || b == 9) chunkExtensionBytes_max pos
  if bytes[blanksEnd]? == some 59 then
    skip bytes (fun b => b == 9 || (32 ≤ b && b != 127)) chunkExtensionBytes_max blanksEnd
  else blanksEnd

/-- The size of the chunk whose size line starts at `pos`, and where its data starts. The
extension is skipped. -/
def chunkHead (bytes : ByteArray) (pos : Nat) : Reading (Nat × Nat) :=
  let (size, digitsEnd) := hex bytes chunkSizeDigits_max pos 0
  if digitsEnd == pos then
    if pos < bytes.size then .done none else .more
  else (crlf bytes (sizeLineEnd bytes digitsEnd)).map (size, ·)

/-- The chunked body from `pos` on, added to `body`, and the index after it. `fuel` bounds the
number of chunks. The trailer after the last chunk is skipped unread, up to its blank line. -/
def dechunk (bytes : ByteArray) : (fuel pos : Nat) → (body : ByteArray) → Reading (ByteArray × Nat)
  | 0, _, _ => .done none
  | fuel + 1, pos, body =>
    match chunkHead bytes pos with
    | .more => .more
    | .done none => .done none
    | .done (some (size, start)) =>
      if size = 0 then
        match crlf bytes start with
        | .done none =>
          match headEnd bytes start with
          | some stop => .done (some (body, stop))
          | none => .more
        | ending => ending.map (body, ·)
      else
        match crlf bytes (start + size) with
        | .done (some next) => dechunk bytes fuel next (body ++ bytes.extract start (start + size))
        | .done none => .done none
        | .more => .more

/-- The number that one to eighteen ASCII digits write. `String.toNat?` would also take `1_0`. -/
def decimal? (s : String) : Option Nat :=
  if s != "" && s.length ≤ 18 && s.toList.all Char.isDigit then
    some (Nat.ofDigitChars 10 s.toList 0)
  else none

/-- The lines of `text` split at each CRLF, after the `line` begun and the lines `done`, which
are reversed. -/
def splitLines : (text line : List Char) → (done : List (List Char)) → List (List Char)
  | [], line, done => (line.reverse :: done).reverse
  | '\r' :: '\n' :: rest, line, done => splitLines rest [] (line.reverse :: done)
  | c :: rest, line, done => splitLines rest (c :: line) done

/-- The status of a status line. A bare CR or another control character in the reason is
refused (RFC 9112, 2.2). -/
def statusLine? : List Char → Option Nat
  | 'H' :: 'T' :: 'T' :: 'P' :: '/' :: '1' :: '.' :: minor :: ' ' :: code =>
    let (digits, reason) := code.splitAt 3
    if (minor == '0' || minor == '1') && digits.length == 3 && reason.head?.all (· == ' ')
        && reason.all plain then
      (decimal? (String.ofList digits)).filter (100 ≤ ·)
    else none
  | _ => none

/-- A header, its name in lowercase and its value trimmed. The name is a token right up to the
colon, so a line that continues the one before it and a blank before the colon are refused. -/
def headerLine? (line : List Char) : Option (String × String) :=
  let name := String.ofList (line.takeWhile (· != ':'))
  match line.dropWhile (· != ':') with
  | _ :: value =>
    if token name && value.all plain then some (name.toLower, String.ofList (trimOws value))
    else none
  | [] => none

/-- The status and the headers of a head given without its blank line. -/
def head? (text : List Char) : Option (Nat × List (String × String)) :=
  match splitLines text [] [] with
  | statusLine :: headerLines => do
    let status ← statusLine? statusLine
    let headers ← headerLines.mapM headerLine?
    return (status, headers)
  | [] => none

inductive Framing where
  | length (bytes : Nat)
  | chunked
  | toEnd

/-- Where the body ends (RFC 9112, 6.3): `none` unless the headers say so in one way. -/
def framing? (status : Nat) (headers : List (String × String)) : Option Framing :=
  let codings := (headers.filter (·.1 == "transfer-encoding")).map (·.2.toLower)
  let lengths := (headers.filter (·.1 == "content-length")).map (decimal? ·.2)
  if status == 204 || status == 304 then some (.length 0)
  else
    match codings, lengths with
    | [], [] => some .toEnd
    | [], some length :: rest =>
      if rest.all (· == some length) then some (.length length) else none
    | ["chunked"], [] => some .chunked
    | _, _ => none

/-- The response whose head starts at `pos`, or the one after it when that one is interim
(`1xx`), and the index just after it. `fuel` bounds the number of interim responses. -/
def readFrom (bytes : ByteArray) (ended : Bool) : (fuel pos : Nat) → Reading (Response × Nat)
  | 0, _ => .done none
  | fuel + 1, pos =>
    match headEnd bytes pos with
    | none => .more
    | some bodyStart =>
      match (String.fromUTF8? (bytes.extract pos (bodyStart - 4))).bind (head? ·.toList) with
      | none => .done none
      | some (status, headers) =>
        if status < 200 then readFrom bytes ended fuel bodyStart
        else
          match framing? status headers with
          | none => .done none
          | some (.length length) =>
            if bodyStart + length ≤ bytes.size then
              let body := bytes.extract bodyStart (bodyStart + length)
              .done (some ({ status, headers, body }, bodyStart + length))
            else .more
          | some .chunked =>
            (dechunk bytes (bytes.size + 1) bodyStart .empty).map
              fun (body, stop) => ({ status, headers, body }, stop)
          | some .toEnd =>
            if ended then
              .done (some ({ status, headers, body := bytes.extract bodyStart bytes.size },
                bytes.size))
            else .more

/-- What the bytes received so far amount to, where `ended` says that no more will come: the
response, as soon as its last byte is there, if it ends within `limit` bytes; `none` for a
response that does not, for more than `limit` bytes without a response, for what cannot become
a response, and for a response cut short; or that more is needed. -/
def Response.read (limit : Nat) (bytes : ByteArray) (ended : Bool) : Reading Response :=
  match readFrom bytes ended (bytes.size + 1) 0 with
  | .done (some (response, stop)) => if stop ≤ limit then .done (some response) else .done none
  | .done none => .done none
  | .more => if ended || limit < bytes.size then .done none else .more

/-- A reader that asks again only on `more` stops when the connection ends. -/
theorem Response.read_ended (limit : Nat) (bytes : ByteArray) :
    Response.read limit bytes true ≠ .more := by
  unfold Response.read
  split
  · split <;> simp
  · simp
  · simp

/-- The response to a `HEAD` request whose head starts at `pos`, or the one after it when that
one is interim, and the index just after its head. It has no body, whatever its headers say
(RFC 9110, 9.3.2). -/
def readHeadFrom (bytes : ByteArray) : (fuel pos : Nat) → Reading (Response × Nat)
  | 0, _ => .done none
  | fuel + 1, pos =>
    match headEnd bytes pos with
    | none => .more
    | some bodyStart =>
      match (String.fromUTF8? (bytes.extract pos (bodyStart - 4))).bind (head? ·.toList) with
      | none => .done none
      | some (status, headers) =>
        if status < 200 then readHeadFrom bytes fuel bodyStart
        else .done (some ({ status, headers }, bodyStart))

/-- As `Response.read`, for the answer to a `HEAD` request: its head, as soon as it is whole
within `limit` bytes. -/
def Response.readHead (limit : Nat) (bytes : ByteArray) (ended : Bool) : Reading Response :=
  match readHeadFrom bytes (bytes.size + 1) 0 with
  | .done (some (response, stop)) => if stop ≤ limit then .done (some response) else .done none
  | .done none => .done none
  | .more => if ended || limit < bytes.size then .done none else .more

theorem Response.readHead_ended (limit : Nat) (bytes : ByteArray) :
    Response.readHead limit bytes true ≠ .more := by
  unfold Response.readHead
  split
  · split <;> simp
  · simp
  · simp

private theorem readHeadFrom_empty_body (bytes : ByteArray) (fuel pos : Nat)
    {response : Response} {stop : Nat}
    (h : readHeadFrom bytes fuel pos = .done (some (response, stop))) :
    response.body = ByteArray.empty := by
  induction fuel generalizing pos with
  | zero => simp [readHeadFrom] at h
  | succ fuel ih =>
    unfold readHeadFrom at h
    split at h
    · simp at h
    · split at h
      · simp at h
      · split at h
        · exact ih _ h
        · simp only [Reading.done.injEq, Option.some.injEq, Prod.mk.injEq] at h
          exact h.1 ▸ rfl

/-- `Response.readHead` never attaches a response body, whatever the headers say (RFC 9110 §9.3.2). -/
theorem Response.readHead_empty_body (limit : Nat) (bytes : ByteArray) (ended : Bool)
    {response : Response} (h : Response.readHead limit bytes ended = .done (some response)) :
    response.body = ByteArray.empty := by
  unfold Response.readHead at h
  split at h
  · next r stop hfrom =>
    split at h
    · simp only [Reading.done.injEq, Option.some.injEq] at h
      exact h ▸ readHeadFrom_empty_body bytes _ 0 hfrom
    · simp at h
  · simp at h
  · split at h <;> simp at h

namespace Response

inductive Seen where
  | head (pos scanned : Nat)
  | length (stop : Nat)
  | chunks (pos : Nat)
  | trailer (pos scanned : Nat)
  | toEnd
  deriving DecidableEq, Repr

def Seen.start : Seen := .head 0 0

def lookTrailer (bytes : ByteArray) (pos scanned : Nat) : Option Seen :=
  match headEnd bytes scanned with
  | none => some (.trailer pos (max scanned (bytes.size - 3)))
  | some _ => none

def lookChunks (bytes : ByteArray) : (fuel pos : Nat) → Option Seen
  | 0, _ => none
  | fuel + 1, pos =>
    match chunkHead bytes pos with
    | .more => some (.chunks pos)
    | .done none => none
    | .done (some (size, start)) =>
      if size = 0 then
        match crlf bytes start with
        | .more => some (.chunks pos)
        | .done (some _) => none
        | .done none => lookTrailer bytes start start
      else
        match crlf bytes (start + size) with
        | .more => some (.chunks pos)
        | .done none => none
        | .done (some next) => lookChunks bytes fuel next

def lookHead (body : Bool) (bytes : ByteArray) : (fuel pos scanned : Nat) → Option Seen
  | 0, _, _ => none
  | fuel + 1, pos, scanned =>
    match headEnd bytes scanned with
    | none => some (.head pos (max scanned (bytes.size - 3)))
    | some bodyStart =>
      match (String.fromUTF8? (bytes.extract pos (bodyStart - 4))).bind (head? ·.toList) with
      | none => none
      | some (status, headers) =>
        if status < 200 then lookHead body bytes fuel bodyStart bodyStart
        else if body then
          match framing? status headers with
          | none => none
          | some (.length length) =>
            if bytes.size < bodyStart + length then some (.length (bodyStart + length)) else none
          | some .chunked => lookChunks bytes fuel bodyStart
          | some .toEnd => some .toEnd
        else none

def look (body : Bool) (bytes : ByteArray) : Seen → Option Seen
  | .head pos scanned => lookHead body bytes (bytes.size + 1) pos scanned
  | .length stop => if bytes.size < stop then some (.length stop) else none
  | .chunks pos => lookChunks bytes (bytes.size + 1) pos
  | .trailer pos scanned => lookTrailer bytes pos scanned
  | .toEnd => some .toEnd

def resume (body : Bool) (limit : Nat) (bytes : ByteArray) (ended : Bool) (seen : Seen) :
    Reading Response × Seen :=
  match if ended || limit < bytes.size then none else look body bytes seen with
  | some seen => (.more, seen)
  | none => (if body then read limit bytes ended else readHead limit bytes ended, seen)

structure Reader where
  received : ByteArray := .empty
  seen : Seen := .start

def Reader.receive (body : Bool) (limit : Nat) :
    Reader → ByteArray → Bool → Reading Response × Reader
  | ⟨received, seen⟩, piece, ended =>
    let received := received ++ piece
    let (reading, seen) := resume body limit received ended seen
    (reading, ⟨received, seen⟩)

/-- Whether any `Connection` header carries the token `close`. -/
def connectionCloses (headers : List (String × String)) : Bool :=
  headers.any fun (k, v) =>
    k.toLower == "connection"
      && (v.splitOn ",").any fun tok => tok.trimAscii.toString.toLower == "close"

/-- Whether the final (non-1xx) response head in `bytes` begins with `HTTP/1.1 `. -/
private def finalHttp11 (bytes : ByteArray) : (fuel pos : Nat) → Bool
  | 0, _ => false
  | fuel + 1, pos =>
    match headEnd bytes pos with
    | none => false
    | some bodyStart =>
      match (String.fromUTF8? (bytes.extract pos (bodyStart - 4))).bind (head? ·.toList) with
      | none => false
      | some (status, _) =>
        if status < 200 then finalHttp11 bytes fuel bodyStart
        else bytes.extract pos (pos + 9) == "HTTP/1.1 ".toUTF8

/-- Whether a completed response leaves the connection clean for HTTP/1.1 keep-alive reuse:
the peer has not closed (`!ended`), the final response was `HTTP/1.1`, no unread trailing bytes
remain (`stop == receivedSize`), no `Connection: close` token was sent, and (when reading a body)
framing is explicit length or chunked rather than EOF-delimited. -/
def keepAlive (body ended http11 : Bool) (status : Nat) (headers : List (String × String))
    (stop receivedSize : Nat) : Bool :=
  let explicitFraming := match framing? status headers with
    | some (.length _) | some .chunked => true
    | some .toEnd | none => false
  !ended && http11 && stop == receivedSize && !connectionCloses headers
    && (!body || explicitFraming)

theorem keepAlive_not_ended {body ended http11 : Bool} {status : Nat}
    {headers : List (String × String)} {stop receivedSize : Nat}
    (h : keepAlive body ended http11 status headers stop receivedSize = true) :
    ended = false := by
  simp only [keepAlive, Bool.and_eq_true, Bool.not_eq_true'] at h
  exact h.1.1.1.1

theorem keepAlive_exact_end {body ended http11 : Bool} {status : Nat}
    {headers : List (String × String)} {stop receivedSize : Nat}
    (h : keepAlive body ended http11 status headers stop receivedSize = true) :
    stop = receivedSize := by
  simp only [keepAlive, Bool.and_eq_true, beq_iff_eq] at h
  exact h.1.1.2

theorem keepAlive_no_close {body ended http11 : Bool} {status : Nat}
    {headers : List (String × String)} {stop receivedSize : Nat}
    (h : keepAlive body ended http11 status headers stop receivedSize = true) :
    connectionCloses headers = false := by
  simp only [keepAlive, Bool.and_eq_true, Bool.not_eq_true'] at h
  exact h.1.2

theorem keepAlive_not_toEnd {ended http11 : Bool} {status : Nat}
    {headers : List (String × String)} {stop receivedSize : Nat}
    (h : keepAlive true ended http11 status headers stop receivedSize = true) :
    framing? status headers ≠ some .toEnd := by
  simp only [keepAlive, Bool.and_eq_true, Bool.not_true, Bool.false_or] at h
  intro hto
  have h2 := h.2
  rw [hto] at h2
  cases h2

/-- Incremental reader returning `(response, reusable)` once the response is complete. -/
@[no_expose] def Reader.receiveKeepAlive (body : Bool) (limit : Nat) (reader : Reader) (piece : ByteArray)
    (ended : Bool) : Reading (Response × Bool) × Reader :=
  let received := reader.received ++ piece
  match if ended || limit < received.size then none else look body received reader.seen with
  | some seen => (.more, ⟨received, seen⟩)
  | none =>
    let raw := if body then readFrom received ended (received.size + 1) 0
               else readHeadFrom received (received.size + 1) 0
    let reading := match raw with
      | .done (some (resp, stop)) =>
        if stop ≤ limit then
          let http11 := finalHttp11 received (received.size + 1) 0
          .done (some (resp, keepAlive body ended http11 resp.status resp.headers stop received.size))
        else .done none
      | .done none => .done none
      | .more => if ended || limit < received.size then .done none else .more
    (reading, ⟨received, reader.seen⟩)

end Response

/-- The one response in all the bytes of a connection. -/
def Response.parse (bytes : ByteArray) : Option Response :=
  match Response.read bytes.size bytes true with
  | .done answer => answer
  | .more => none

end Lanes.Http
