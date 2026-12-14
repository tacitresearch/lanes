/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Std
public import Lanes.Lib.Encoding.Json
public import Lanes.Lib.Net.Ip
public import Lanes.Lib.Net.Percent
public import Lanes.Web.Http.Multipart

/-!
# HTTP requests and responses as data

Plain data types for an HTTP exchange. Application logic, specs and tests use these and never
touch a socket: the server reads them from bytes and writes them as bytes at the edge
(`Lanes.Web.Http.Conn`, `Lanes.Web.IO.Cores`), which keeps handlers pure.
-/

@[expose] public section

namespace Lanes.Http

/-- The request methods an application sees. The server preserves `HEAD` (stripping the response
body on the wire) and refuses unknown methods with `501`. -/
inductive Method where
  | get | head | post | put | patch | delete | options
  deriving DecidableEq, Repr, Hashable

/-- Uppercase wire spelling of an HTTP method (`GET`, `POST`, ...). -/
def Method.wireName : Method → String
  | .get => "GET"
  | .head => "HEAD"
  | .post => "POST"
  | .put => "PUT"
  | .patch => "PATCH"
  | .delete => "DELETE"
  | .options => "OPTIONS"

/-- Bodies print as text when they are UTF-8 and as a byte count otherwise. Low priority, so a
`Repr ByteArray` instance from elsewhere wins. -/
instance (priority := low) reprBody : Repr ByteArray where
  reprPrec b _ :=
    match String.fromUTF8? b with
    | some s => repr s
    | none => s!"<{b.size} bytes>"

/-- A request as the server has read it, already parsed: a system sees this, never bytes. -/
structure Request where
  method : Method
  /-- The path as decoded segments: `/todos/42` is `["todos", "42"]`. -/
  path : List String
  /-- The query parameters, decoded, in order. A parameter without a value has value `""`. -/
  query : List (String × String) := []
  /-- The headers, with lowercase names, in order. -/
  headers : List (String × String) := []
  body : ByteArray := .empty
  /-- When the server read the request, on the wall clock. Each pull of a response that streams has
  its own time. `Http.RouterLoopback` gives its own time. -/
  arrived_ms : Nat := 0
  /-- Direct TCP peer address of the incoming connection, if known. Never populated from
  `X-Forwarded-For`; resolve client IPs through `TrustedProxyConfig.resolveClient`. -/
  peerAddr : Option Ip.Addr := none
  /-- Pre-parsed `multipart/form-data` parts, populated once by `Request.parseMultipart` so CSRF
  checks and repeated `field?`/`file?` lookups avoid re-parsing the body. -/
  parsedMultipart : Option (List Multipart.Part) := none
  deriving DecidableEq, Repr, Hashable

/-- A response as data, which the server writes. -/
structure Response where
  status : Nat := 200
  /-- `Content-Length` is added by the server, and `Connection: close` when it closes after. -/
  headers : List (String × String) := []
  body : ByteArray := .empty
  deriving DecidableEq, Repr, Hashable, Inhabited

/-- The fields of a form body: its pieces between `&`, each a key and a value split at the first
`=`, or a key alone, percent-decoded with `+` as a space. Pairs that do not decode are dropped. -/
def parseForm (s : String) : List (String × String) :=
  (s.toList.splitOn '&').filterMap fun pair =>
    if pair.isEmpty then none
    else
      match pair.splitOn '=' with
      | [key] => (percentDecode (String.ofList key) true).map (·, "")
      | key :: value => do
        let key ← percentDecode (String.ofList key) true
        let value ← percentDecode (String.ofList (['='].intercalate value)) true
        return (key, value)
      | [] => none

/-- A form as a body: each key and value percent-encoded, joined by `=`, and the fields by `&`. -/
def encodeForm (fields : List (String × String)) : String :=
  "&".intercalate (fields.map fun (key, value) => percentEncode key ++ "=" ++ percentEncode value)

private theorem splitOn_field (key value : String) :
    ((percentEncode key).toList ++ '=' :: (percentEncode value).toList).splitOn '='
      = [(percentEncode key).toList, (percentEncode value).toList] := by
  have := List.splitOn_intercalate (ls := [(percentEncode key).toList, (percentEncode value).toList])
    '=' (by
      intro l hl hmem
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl
      · exact (percentEncode_plain key '=' hmem).2.1 rfl
      · exact (percentEncode_plain value '=' hmem).2.1 rfl) (by simp)
  simpa [List.intercalate] using this

/-- `parseForm` reads back every form `encodeForm` writes, whatever its keys and values hold. -/
theorem parseForm_encodeForm (fields : List (String × String)) :
    parseForm (encodeForm fields) = fields := by
  cases fields with
  | nil => simp [parseForm, encodeForm]
  | cons field more =>
    have hparts : ∀ l ∈ (field :: more).map (fun (kv : String × String) =>
        (percentEncode kv.1 ++ "=" ++ percentEncode kv.2).toList), '&' ∉ l := by
      intro l hl hmem
      obtain ⟨⟨k, v⟩, -, rfl⟩ := List.mem_map.mp hl
      simp only [String.toList_append, List.mem_append] at hmem
      rcases hmem with (h | h) | h
      · exact (percentEncode_plain k '&' h).1 rfl
      · simp at h
      · exact (percentEncode_plain v '&' h).1 rfl
    have hsplit := List.splitOn_intercalate '&' hparts (by simp)
    simp only [parseForm, encodeForm, String.toList_intercalate, List.map_map]
    rw [show ("&".toList) = ['&'] from rfl]
    simp only [Function.comp_def] at hsplit ⊢
    rw [hsplit, List.filterMap_map]
    generalize field :: more = fields
    induction fields with
    | nil => rfl
    | cons kv fields ih =>
      simp only [List.filterMap_cons] at ih ⊢
      simp only [Function.comp_apply] at ih ⊢
      simp [splitOn_field, String.ofList_toList, percentDecode_percentEncode] at ih ⊢
      exact ih

/-- The values of the headers named `name`, in order, compared in any case: header names are
case-insensitive (RFC 9110 §5.1). A request's are lowercase already, so `Request.header?`
compares them as they are. -/
def headerValues (headers : List (String × String)) (name : String) : List String :=
  let name := name.toLower
  (headers.filter (·.1.toLower == name)).map (·.2)

/-- The value of the first header named `name`, in any case. -/
def headerValue? (headers : List (String × String)) (name : String) : Option String :=
  let name := name.toLower
  (headers.find? (·.1.toLower == name)).map (·.2)

namespace Request

def param? (r : Request) (key : String) : Option String :=
  (r.query.find? (·.1 == key)).map (·.2)

/-- The value of the first header named `name`, compared case-insensitively (RFC 9110 §5.1). -/
def header? (r : Request) (name : String) : Option String :=
  headerValue? r.headers name

/-- All values of headers named `name`, compared case-insensitively, in order. -/
def headerValues (r : Request) (name : String) : List String :=
  let low := name.toLower
  r.headers.filterMap fun (k, v) => if k.toLower == low then some v else none

/-- The value of header `name` iff it appears exactly once; `none` when absent or duplicated. -/
def singleHeader? (r : Request) (name : String) : Option String :=
  match r.headerValues name with
  | [v] => some v
  | _ => none

/-- The token of an `Authorization: Bearer <token>` header (RFC 6750 §2.1): the scheme in any
case, one space, and a token with no space in it. A request with two `Authorization` headers has
none: which one a proxy or the application reads is not agreed. -/
def bearer? (r : Request) : Option String :=
  (r.singleHeader? "authorization").bind fun v =>
    match v.splitOn " " with
    | [scheme, token] => if scheme.toLower == "bearer" && !token.isEmpty then some token else none
    | _ => none

def text? (r : Request) : Option String :=
  String.fromUTF8? r.body

/-- The boundary of a `multipart/form-data` body. -/
def boundary? (r : Request) : Option String := do
  let m ← (r.header? "content-type").bind MediaType.parse
  if m.type == "multipart" && m.subtype == "form-data" then m.params.lookup "boundary" else none

def isUrlEncodedForm (r : Request) : Bool :=
  (r.header? "content-type").any fun ct =>
    ct.trimAscii.toString.toLower.startsWith "application/x-www-form-urlencoded"

def isFormBody (r : Request) : Bool :=
  r.boundary?.isSome || r.isUrlEncodedForm

/-- The parts of a `multipart/form-data` body, within `limits`. -/
def parts (r : Request) (limits : Multipart.Limits := {}) :
    Except Multipart.Error (List Multipart.Part) :=
  match r.boundary? with
  | some b => Multipart.parse limits b r.body
  | none => .error .malformed

/-- Parse a `multipart/form-data` request body once into `r.parsedMultipart`. Non-multipart
requests and requests already parsed are returned unchanged. -/
def parseMultipart (r : Request) (limits : Multipart.Limits := {}) : Request :=
  match r.parsedMultipart with
  | some _ => r
  | none =>
    match r.boundary? with
    | none => r
    | some b =>
      match Multipart.parse limits b r.body with
      | .ok ps => { r with parsedMultipart := some ps }
      | .error _ => r

/-- The text fields of a form: of a `multipart/form-data` body, its parts that are no file
(`Multipart.fields`); when `Content-Type` is absent or `application/x-www-form-urlencoded`,
`parseForm`; for any other explicit `Content-Type`, `[]`.
Uses `r.parsedMultipart` when already populated by `parseMultipart`. -/
def form (r : Request) : List (String × String) :=
  match r.boundary? with
  | some _ =>
    match r.parsedMultipart with
    | some ps => Multipart.fields ps
    | none =>
      match r.parts with
      | .ok ps => Multipart.fields ps
      | .error _ => []
  | none =>
    if (r.header? "content-type").isSome && !r.isUrlEncodedForm then []
    else
      match r.text? with
      | some s => parseForm s
      | none => []

/-- The file a `multipart/form-data` form sent under `name`. Uses `r.parsedMultipart` when
already populated by `parseMultipart`. -/
def file? (r : Request) (name : String) : Option Multipart.Part :=
  match r.parsedMultipart with
  | some ps => Multipart.file? ps name
  | none =>
    match r.parts with
    | .ok ps => Multipart.file? ps name
    | .error _ => none

def field? (r : Request) (key : String) : Option String :=
  (r.form.find? (·.1 == key)).map (·.2)

theorem form_parseMultipart {r : Request} {limits : Multipart.Limits} {ps : List Multipart.Part}
    (hnone : r.parsedMultipart = none) (hparts : r.parts limits = .ok ps) :
    (r.parseMultipart limits).form = Multipart.fields ps := by
  unfold parts at hparts
  cases hb : r.boundary? with
  | none => simp [hb] at hparts
  | some b =>
    simp only [hb] at hparts
    have hpm : r.parseMultipart limits = { r with parsedMultipart := some ps } := by
      simp [parseMultipart, hnone, hb, hparts]
    have hb' : ({ r with parsedMultipart := some ps } : Request).boundary? = some b := hb
    rw [hpm]
    simp [form, hb']

theorem file?_parseMultipart {r : Request} {limits : Multipart.Limits} {ps : List Multipart.Part}
    (hnone : r.parsedMultipart = none) (hparts : r.parts limits = .ok ps) (name : String) :
    (r.parseMultipart limits).file? name = Multipart.file? ps name := by
  unfold parts at hparts
  cases hb : r.boundary? with
  | none => simp [hb] at hparts
  | some b =>
    simp only [hb] at hparts
    have hpm : r.parseMultipart limits = { r with parsedMultipart := some ps } := by
      simp [parseMultipart, hnone, hb, hparts]
    rw [hpm]
    simp [file?]

private theorem find?_lookup (pairs : List (String × String)) (key : String) :
    (pairs.find? (·.1 == key)).map (·.2) = pairs.lookup key := by
  induction pairs with
  | nil => rfl
  | cons pair pairs ih =>
    by_cases h : pair.1 = key
    · simp [List.lookup, h]
    · have : (key == pair.1) = false := by simp [Ne.symm h]
      simp [List.lookup, h, this, ih]

private theorem find?_lower_lookup (pairs : List (String × String)) (key : String) :
    (pairs.find? (·.1.toLower == key)).map (·.2)
      = (pairs.map fun (k, v) => (k.toLower, v)).lookup key := by
  induction pairs with
  | nil => rfl
  | cons pair pairs ih =>
    by_cases h : pair.1.toLower = key
    · simp [h]
    · have : (key == pair.1.toLower) = false := by simp [Ne.symm h]
      simp [List.lookup, h, this, ih]

/-- The value of the first parameter named `key`. -/
theorem param?_eq_lookup (r : Request) (key : String) : r.param? key = r.query.lookup key :=
  find?_lookup ..

/-- The value of the first header named `name`, compared case-insensitively. -/
theorem header?_eq_lookup (r : Request) (name : String) :
    r.header? name = (r.headers.map fun (k, v) => (k.toLower, v)).lookup name.toLower :=
  find?_lower_lookup ..

/-- The value of the first field of the form named `key`. -/
theorem field?_eq_lookup (r : Request) (key : String) : r.field? key = r.form.lookup key :=
  find?_lookup ..

/-- A request whose body is a form `encodeForm` wrote, which is not multipart, and whose
`Content-Type` is absent or `application/x-www-form-urlencoded`, carries its fields. -/
theorem form_encodeForm {r : Request} {fields : List (String × String)}
    (h : r.body = (encodeForm fields).toUTF8) (hb : r.boundary? = none)
    (hct : r.header? "content-type" = none ∨ r.isUrlEncodedForm = true) : r.form = fields := by
  have hnot : ((r.header? "content-type").isSome && !r.isUrlEncodedForm) = false := by
    rcases hct with hnone | hurl
    · simp [hnone]
    · simp [hurl]
  simp only [form, hb, hnot, Bool.false_eq_true, ↓reduceIte, text?, h,
    String.toUTF8_eq_toByteArray, String.fromUTF8?, (encodeForm fields).isValidUTF8,
    String.fromUTF8, dite_true]
  exact parseForm_encodeForm fields

/-- True when the request has one `Content-Type`, and it parses as `application/json` or an
`application/*+json` media type, with any parameters. -/
def isJsonContentType (r : Request) : Bool :=
  match (r.singleHeader? "content-type").bind MediaType.parse with
  | some m => m.type == "application" && (m.subtype == "json" || m.subtype.endsWith "+json")
  | none => false

end Request

/-- Why a request's body was not decoded as JSON: it is not declared JSON (`415`), or it is not
the JSON the call takes (`400`). A body with no `Content-Type` is of the first kind: a cross-site
`fetch` with no preflight can send a body of no type or of `text/plain`, never of a JSON type. -/
inductive JsonRefusal where
  /-- The request has no `Content-Type`, more than one, or one that is not JSON. -/
  | unsupportedMediaType
  /-- The body is not UTF-8, not JSON within the bounds, or not a value of the type. -/
  | malformed
  deriving DecidableEq, Repr

namespace JsonRefusal

def status : JsonRefusal → Nat
  | .unsupportedMediaType => 415
  | .malformed => 400

def message : JsonRefusal → String
  | .unsupportedMediaType => "the body is not declared application/json"
  | .malformed => "the body is not JSON of what this call takes"

end JsonRefusal

namespace Request

/-- The request's body decoded as JSON via `FromJson`, within explicit depth and digit bounds:
`unsupportedMediaType` unless it has one `Content-Type` of a JSON type (`isJsonContentType`),
`malformed` on invalid UTF-8, malformed or oversized JSON, or a schema mismatch. -/
def decodeJson {α : Type} [FromJson α] (r : Request)
    (maxDepth : Nat := 128) (maxDigits : Nat := 1000) : Except JsonRefusal α :=
  if !r.isJsonContentType then .error .unsupportedMediaType
  else
    match r.text? with
    | none => .error .malformed
    | some s =>
      match Json.parse s maxDepth maxDigits with
      | .ok j => (fromJson? j).mapError fun _ => .malformed
      | .error _ => .error .malformed

theorem decodeJson_of_nonJson {α : Type} [FromJson α] {r : Request} {maxDepth maxDigits : Nat}
    (hnot : r.isJsonContentType = false) :
    r.decodeJson (α := α) maxDepth maxDigits = .error .unsupportedMediaType := by
  simp [decodeJson, hnot]

theorem decodeJson_of_text {α : Type} [FromJson α] {r : Request} {s : String} {j : Json} {a : α}
    {maxDepth maxDigits : Nat}
    (hct : r.isJsonContentType = true)
    (hb : r.body = s.toUTF8)
    (hp : Json.parse s maxDepth maxDigits = .ok j)
    (hf : fromJson? j = .ok a) :
    r.decodeJson maxDepth maxDigits = .ok a := by
  simp [decodeJson, hct, text?, hb, String.toUTF8_eq_toByteArray, String.fromUTF8?, s.isValidUTF8,
    String.fromUTF8, hp, hf, Except.mapError]

end Request

namespace Response

def ofText (contentType : String) (body : String) (status : Nat := 200) : Response where
  status
  headers := [("content-type", contentType)]
  body := body.toUTF8

def text (body : String) (status : Nat := 200) : Response :=
  ofText "text/plain; charset=utf-8" body status

/-- The body must already be escaped HTML; build it with `Lanes.Html`. -/
def html (body : String) (status : Nat := 200) : Response :=
  ofText "text/html; charset=utf-8" body status

/-- The body must already be serialized JSON. -/
def json (body : String) (status : Nat := 200) : Response :=
  ofText "application/json" body status

@[simp] theorem ofText_status (contentType body : String) (status : Nat) :
    (ofText contentType body status).status = status := rfl
@[simp] theorem ofText_body (contentType body : String) (status : Nat) :
    (ofText contentType body status).body = body.toUTF8 := rfl
@[simp] theorem ofText_headers (contentType body : String) (status : Nat) :
    (ofText contentType body status).headers = [("content-type", contentType)] := rfl
@[simp] theorem text_status (body : String) (status : Nat) : (text body status).status = status := rfl
@[simp] theorem text_body (body : String) (status : Nat) : (text body status).body = body.toUTF8 := rfl
@[simp] theorem html_status (body : String) (status : Nat) : (html body status).status = status := rfl
@[simp] theorem html_body (body : String) (status : Nat) : (html body status).body = body.toUTF8 := rfl
@[simp] theorem json_status (body : String) (status : Nat) : (json body status).status = status := rfl
@[simp] theorem json_body (body : String) (status : Nat) : (json body status).body = body.toUTF8 := rfl
@[simp] theorem text_headers (body : String) (status : Nat) :
    (text body status).headers = [("content-type", "text/plain; charset=utf-8")] := rfl
@[simp] theorem html_headers (body : String) (status : Nat) :
    (html body status).headers = [("content-type", "text/html; charset=utf-8")] := rfl
@[simp] theorem json_headers (body : String) (status : Nat) :
    (json body status).headers = [("content-type", "application/json")] := rfl

/-- Serialize any `ToJson` value into a compact `application/json` response. -/
def ofJson {α : Type} [ToJson α] (v : α) (status : Nat := 200) : Response :=
  json (toJson v).compress status

@[simp] theorem ofJson_status {α : Type} [ToJson α] (v : α) (status : Nat := 200) :
    (ofJson v status).status = status := rfl

@[simp] theorem ofJson_body {α : Type} [ToJson α] (v : α) (status : Nat := 200) :
    (ofJson v status).body = (toJson v).compress.toUTF8 := rfl

def empty (status : Nat := 204) : Response where
  status

def redirect (location : String) (status : Nat := 303) : Response where
  status
  headers := [("location", location)]

def withHeader (r : Response) (name value : String) : Response :=
  { r with headers := r.headers ++ [(name, value)] }

/-- The value of the first header named `name`, in any case: a response keeps the case its
headers were written in. -/
def header? (r : Response) (name : String) : Option String := headerValue? r.headers name

@[simp] theorem ofJson_contentType {α : Type} [ToJson α] (v : α) (status : Nat := 200) :
    (ofJson v status).header? "content-type" = some "application/json" := by
  simp [ofJson, json, ofText, header?, headerValue?]

/-- The response body, an outside service's answer, as UTF-8 JSON within the depth and digit
bounds `Request.decodeJson` reads a request by, decoded by `FromJson` (`α := Json` keeps the tree).
`none` on invalid UTF-8, malformed or oversized JSON, or a value of another shape. Whatever the
`Content-Type`: a service's error answers are JSON under several. -/
def json? {α : Type} [FromJson α] (r : Response) (maxDepth : Nat := 128) (maxDigits : Nat := 1000) :
    Option α :=
  (String.fromUTF8? r.body).bind fun s =>
    match Json.parse s maxDepth maxDigits with
    | .ok j => (fromJson? j).toOption
    | .error _ => none

end Response

end Lanes.Http
