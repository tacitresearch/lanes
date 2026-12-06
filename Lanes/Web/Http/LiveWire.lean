/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Db.Version
public import Lanes.Lib.Encoding.Base64
public import Lanes.Lib.Encoding.Json
public import Lanes.Web.Auth.Token
public import Lanes.Web.Http.Cookie
public import Lanes.Web.Http.Sse
public import Lanes.Db.Live

/-! # Live routes' text: values, changes, spans and versions as text with no `|`, `;` or `~` in them, a watch under the server's key, and the POST subscription handle wire format -/

@[expose] public section

namespace Lanes.Http.Live

open Lanes.Db

def b64 (b : ByteArray) : String := Base64.encode .rawUrl b

def cell : Option Value → String
  | none => "-"
  | some .null => "n"
  | some (.int i) => s!"i{i.toInt}"
  | some (.bytes b) => "b" ++ b64 b
  | some (.text t) => "t" ++ b64 t.toUTF8
  | some (.bool true) => "T"
  | some (.bool false) => "F"

def cell? (s : String) : Option (Option Value) :=
  match s.toList with
  | ['-'] => some none
  | ['n'] => some (some .null)
  | ['T'] => some (some (.bool true))
  | ['F'] => some (some (.bool false))
  | 'i' :: rest => (String.ofList rest).toInt?.map fun i => some (.int (Int64.ofInt i))
  | 'b' :: rest => (Base64.decode .rawUrl (String.ofList rest)).map fun b => some (.bytes b)
  | 't' :: rest => do some (some (.text (← String.fromUTF8? (← Base64.decode .rawUrl (String.ofList rest)))))
  | _ => none

def value (v : Value) : String := cell (some v)

def value? (s : String) : Option Value := do (← cell? s)

def splitChar (s : String) (c : Char) : List String :=
  (s.toList.splitOn c).map String.ofList

def change (c : Change) : String := "|".intercalate (c.table :: c.cells.map cell)

def change? (s : String) : Option Change :=
  match splitChar s '|' with
  | table :: cells => do some { table, cells := ← cells.mapM cell? }
  | [] => none

def cond : Cond → String
  | .eq v => "e" ++ value v
  | .gt v => "g" ++ value v
  | .ge v => "G" ++ value v
  | .lt v => "l" ++ value v
  | .le v => "L" ++ value v
  | .mem vs => "m" ++ ",".intercalate (vs.map value)

def cond? (s : String) : Option Cond :=
  match s.toList with
  | 'e' :: v => .eq <$> value? (String.ofList v)
  | 'g' :: v => .gt <$> value? (String.ofList v)
  | 'G' :: v => .ge <$> value? (String.ofList v)
  | 'l' :: v => .lt <$> value? (String.ofList v)
  | 'L' :: v => .le <$> value? (String.ofList v)
  | 'm' :: rest =>
    if rest.isEmpty then some (.mem [])
    else .mem <$> (splitChar (String.ofList rest) ',').mapM value?
  | _ => none

def span : Span → String
  | .key t k => "|".intercalate ("k" :: t :: k.map value)
  | .range t conds => "|".intercalate ("r" :: t :: conds.map fun (n, c) => s!"{n}:{cond c}")
  | .wholeTable t => "t|" ++ t

def span? (s : String) : Option Span :=
  match splitChar s '|' with
  | "k" :: t :: k => do some (.key t (← k.mapM value?))
  | "r" :: t :: conds => do
    some (.range t (← conds.mapM fun c => match splitChar c ':' with
      | [n, c] => do some (← n.toNat?, ← cond? c)
      | _ => none))
  | ["t", t] => some (.wholeTable t)
  | _ => none

/-- A version as PostgreSQL writes a snapshot, `xmin:xmax:xip,…`. -/
def version (v : Version) : String := s!"{v.xmin}:{v.xmax}:" ++ ",".intercalate (v.xip.map toString)

def version? (s : String) : Option Version :=
  match splitChar s ':' with
  | [lo, hi, ip] => do
    let xmin ← lo.toNat?
    let xmax ← hi.toNat?
    let xip ← if ip.isEmpty then some [] else (splitChar ip ',').mapM String.toNat?
    if xmin ≤ xmax && xip.all fun k => xmin ≤ k && k < xmax then some { xmin, xmax, xip } else none
  | _ => none

/-- What a live route's response gives its client to watch it by: the route, as the client
fetches it again, the version it read at and the spans it read. -/
structure Watch where
  route : String
  version : Version
  spans : List Span
  deriving DecidableEq, Repr

/-- Version tag of `Watch.encodeText`, so future wire formats fail closed instead of misparsing. -/
def watchVersion : String := "v1"

/-- The raw text encoding of `w` before encryption. -/
def Watch.encodeText (w : Watch) : String :=
  "~".intercalate ([watchVersion, b64 w.route.toUTF8, Live.version w.version] ++ w.spans.map span)

def Watch.decodeText? (text : String) : Option Watch := do
  match splitChar text '~' with
  | ver :: route :: v :: spans =>
    if ver == watchVersion then
      some { route := ← String.fromUTF8? (← Base64.decode .rawUrl route), version := ← version? v
             spans := ← spans.mapM span? }
    else none
  | _ => none

/-- The route goes in base64 too, since a route may hold `~`. -/
def Watch.payload (w : Watch) : String :=
  b64 w.encodeText.toUTF8

def Watch.ofPayload? (p : String) : Option Watch := do
  let text ← String.fromUTF8? (← Base64.decode .rawUrl p)
  Watch.decodeText? text

def purpose : Auth.Purpose := { name := "lanes-live" }

/-- The most bytes of a URL-carried watch token (`GET /_lanes/live?w=…`): one whose spans pass it
is coarsened or omitted. -/
def token_max : Nat := 480

/-- The most bytes of a watch token carried in a POST subscription body (`POST /_lanes/live`),
avoiding aggressive URL coarsening while staying bounded. -/
def subToken_max : Nat := 16384

/-- Maximum watches held by a single POST-negotiated subscription handle. -/
def subWatches_max : Nat := 64

/-- Maximum JSON request body size for `POST /_lanes/live`. -/
def subBody_max : Nat := 262144

/-- Maximum byte length of an opaque subscription handle carried in `?sub=<handle>`. -/
def subHandle_max : Nat := 128

/-- Coarsen spans to one whole-table range per distinct table, preserving coverage. -/
def coarsen (spans : List Span) : List Span :=
  (spans.map Span.table).eraseDups.map fun t => .range t []

/-- The encrypted, session-bound token of a watch under an explicit byte budget `maxBytes`, valid
until `expires_s`. Coarsens to table-level ranges if fine-grained spans exceed `maxBytes`. -/
def Watch.tokenWithMax (w : Watch) (keys : Auth.Keys) (expires_s : Nat) (session : String := "")
    (maxBytes : Nat := token_max) : Option String :=
  let t := Auth.box keys purpose expires_s w.encodeText.toUTF8 session
  if t.utf8ByteSize ≤ maxBytes then some t
  else
    let coarse := Auth.box keys purpose expires_s
      { w with spans := coarsen w.spans }.encodeText.toUTF8 session
    if coarse.utf8ByteSize ≤ maxBytes then some coarse else none

/-- The encrypted, session-bound token of a watch, valid until `expires_s`. If fine-grained spans
pass `token_max`, coarsens them to table-level ranges so wide queries stay live; `none` if even
that passes `token_max`. -/
def Watch.token (w : Watch) (keys : Auth.Keys) (expires_s : Nat) (session : String := "") :
    Option String :=
  w.tokenWithMax keys expires_s session token_max

/-- The watch a token names under an explicit byte budget `maxBytes`, if it decrypts and verifies
under `keys` for `session` and has not expired at `now_s`. -/
def Watch.ofTokenWithMax? (keys : Auth.Keys) (now_s : Nat) (token : String)
    (session : String := "") (maxBytes : Nat := token_max) : Option Watch :=
  if token.utf8ByteSize ≤ maxBytes then
    (Auth.unbox? keys purpose now_s token session).bind fun bs =>
      (String.fromUTF8? bs).bind Watch.decodeText?
  else none

/-- The watch a token names, if it decrypts and verifies under `keys` for `session` and has not
expired at `now_s`. -/
def Watch.ofToken? (keys : Auth.Keys) (now_s : Nat) (token : String) (session : String := "") :
    Option Watch :=
  Watch.ofTokenWithMax? keys now_s token session token_max

/-- The watch and expiry second a token names under an explicit byte budget `maxBytes`. -/
def Watch.ofTokenWithExpiryMax? (keys : Auth.Keys) (now_s : Nat) (token : String)
    (session : String := "") (maxBytes : Nat := token_max) : Option (Watch × Nat) :=
  if token.utf8ByteSize ≤ maxBytes then
    match Auth.boxedFields token with
    | some (_, expires_s, _) =>
      (Watch.ofTokenWithMax? keys now_s token session maxBytes).map (·, expires_s)
    | none => none
  else none

/-- The watch and expiry second a token names, if it decrypts and verifies under `keys` for
`session` and has not expired at `now_s`. -/
def Watch.ofTokenWithExpiry? (keys : Auth.Keys) (now_s : Nat) (token : String)
    (session : String := "") : Option (Watch × Nat) :=
  Watch.ofTokenWithExpiryMax? keys now_s token session token_max

/-- Every row `new` covers, `old` covers: a key `old` holds, a range whose every condition is one
of `old`'s, or a whole-table fallback on the same table. -/
def Span.within : Span → Span → Bool
  | .key t k, .key t' k' => t == t' && k == k'
  | .key t k, .range t' conds => t == t' && conds.all fun (n, c) => (k[n]?).any c.holds
  | .range t cs, .range t' ds => t == t' && ds.all (cs.contains ·)
  | .wholeTable t, .range t' ds => t == t' && ds.isEmpty
  | s, .wholeTable t' => s.table == t'
  | .range _ _, .key _ _ => false
  | .wholeTable _, .key _ _ => false

/-- Whether spans watched cover new ones: if so, the watch need not be made again. -/
def covered (old new : List Span) : Bool := new.all fun n => old.any (Span.within n)

theorem Span.within_table (s : Span) : Span.within s (.range s.table []) = true := by
  cases s <;> simp [Span.within, Span.table]

theorem Span.within_wholeTable (s : Span) : Span.within s (.wholeTable s.table) = true := by
  cases s <;> simp [Span.within, Span.table]

theorem covered_coarsen (spans : List Span) : covered (coarsen spans) spans = true := by
  simp only [covered, List.all_eq_true, List.any_eq_true, coarsen, List.mem_map]
  intro s hs
  refine ⟨.range s.table [], ⟨s.table, ?_, rfl⟩, Span.within_table s⟩
  exact List.mem_eraseDups.mpr (List.mem_map.mpr ⟨s, hs, rfl⟩)

/-! ## The stream and POST subscription handle protocol -/

/-- `GET /_lanes/live?sub=<handle>` (preferred) or legacy `GET /_lanes/live?w=…`, and
`POST /_lanes/live` to create/update/remove/close server-side subscriptions off the URL. -/
def streamPath : List String := ["_lanes", "live"]

def scriptPath : List String := ["_lanes", "live.js"]

/-- The response header of a live route's token. -/
def tokenHeader : String := "lanes-live"

/-- The request header of the token a client watches a route under when it fetches it again. -/
def watchingHeader : String := "lanes-watching"

/-- The response header that says whether the client must watch the route again: `1` when what
it read is not covered by the token it sent, else `0`. -/
def rewatchHeader : String := "lanes-rewatch"

/-- The most tokens of one legacy `GET /_lanes/live?w=…` stream. -/
def tokens_max : Nat := 16

/-- A legacy stream's request line, its tokens at their longest, fits in the 8,192 bytes of
`Request.Limits.line_max` by default, which is nginx's default too. -/
theorem stream_fits : streamPath.length + tokens_max * (token_max + 3) + 64 ≤ 8192 := by
  decide

/-- Whether a character is valid in an opaque subscription handle (URL-safe base64 / hex). -/
def isHandleChar (c : Char) : Bool :=
  c.isAlphanum || c == '-' || c == '_'

/-- Whether `h` is a syntactically valid opaque subscription handle. -/
def validHandle (h : String) : Bool :=
  0 < h.utf8ByteSize && h.utf8ByteSize ≤ subHandle_max && h.toList.all isHandleChar

/-- Extract the opaque subscription handle from `GET /_lanes/live?sub=<handle>`, if present and valid. -/
def subHandle? (r : Request) : Option String :=
  match (r.query.filter (·.1 == "sub")).map (·.2) with
  | [h] => if validHandle h then some h else none
  | _ => none

/-- Whether `r` targets the POST subscription control endpoint (`POST /_lanes/live`). -/
def isSubRequest (r : Request) : Bool :=
  r.method == .post && r.path == streamPath

/-- One watched query slot inside a POST-negotiated subscription: client-assigned numeric `id`
(echoed in SSE `changed`/`refused` events) and its encrypted watch `token`. -/
structure SubWatch where
  id : Nat
  token : String
  deriving DecidableEq, Repr

/-- JSON request body sent to `POST /_lanes/live` to manage a subscription off the URL. -/
inductive SubRequest where
  /-- Allocate a new server-side subscription handle and register its initial watches. -/
  | create (watches : List SubWatch)
  /-- Add or replace watches on an existing live subscription without tearing down SSE. -/
  | upsert (handle : String) (watches : List SubWatch)
  /-- Remove watches by client-assigned numeric id without tearing down SSE. -/
  | remove (handle : String) (ids : List Nat)
  /-- Close and release a subscription handle and its watches immediately. -/
  | close (handle : String)
  deriving DecidableEq, Repr

/-- JSON response returned by `POST /_lanes/live`. -/
inductive SubResponse where
  | subscribed (handle : String) (count : Nat) (refused : List Nat := []) (token : Option String := none)
  | removed (handle : String) (count : Nat) (token : Option String := none)
  | closed (handle : String)
  | err (code : String) (message : String)
  deriving DecidableEq, Repr

/-- Validated `(id, watch, expires_s)` entry carried inside a stateless subscription token. -/
structure StatelessWatch where
  id : Nat
  watch : Watch
  expires_s : Nat
  deriving DecidableEq, Repr

/-- Stateless multi-instance live subscription payload: encodes the handle and full validated watch
set under `Auth.box` so any instance sharing `Auth.Keys` can open `GET /_lanes/live` with zero
shared RAM and zero sticky sessions. -/
structure StatelessSub where
  handle : String
  watches : List StatelessWatch
  deriving DecidableEq, Repr

/-- Cookie name carrying the stateless subscription token, strictly scoped to `Path=/_lanes/live`. -/
def subCookieName : String := "__lanes_live"

/-- Dedicated cryptographic purpose separating stateless subscription cookies from single-watch tokens. -/
def subCookiePurpose : Auth.Purpose := { name := "lanes-live-sub" }

/-- Maximum byte length of a stateless subscription cookie value (fits comfortably inside 4 KiB). -/
def subCookie_max : Nat := 3800

/-- Wire version tag of `StatelessSub.encodeText`. -/
def statelessSubVersion : String := "s1"

def StatelessWatch.encodeText (w : StatelessWatch) : String :=
  s!"{w.id}:{w.expires_s}:{b64 w.watch.encodeText.toUTF8}"

def StatelessWatch.decodeText? (s : String) : Option StatelessWatch := do
  match splitChar s ':' with
  | [idStr, expStr, watchB64] =>
    let id ← idStr.toNat?
    let expires_s ← expStr.toNat?
    let raw ← Base64.decode .rawUrl watchB64
    let text ← String.fromUTF8? raw
    let watch ← Watch.decodeText? text
    some { id, watch, expires_s }
  | _ => none

def StatelessSub.encodeText (sub : StatelessSub) : String :=
  statelessSubVersion ++ ";" ++ sub.handle ++ ";"
    ++ ",".intercalate (sub.watches.map StatelessWatch.encodeText)

def StatelessSub.decodeText? (text : String) : Option StatelessSub := do
  match splitChar text ';' with
  | [ver, handle, wsStr] =>
    if ver != statelessSubVersion || !validHandle handle then none
    else if wsStr.isEmpty then some { handle, watches := [] }
    else
      let watches ← (splitChar wsStr ',').mapM StatelessWatch.decodeText?
      if watches.length ≤ subWatches_max then some { handle, watches } else none
  | _ => none

/-- Coarsen every watch's spans in `sub` to table-level ranges, preserving full coverage. -/
def StatelessSub.coarsen (sub : StatelessSub) : StatelessSub :=
  { sub with watches := sub.watches.map fun w =>
      { w with watch := { w.watch with spans := Live.coarsen w.watch.spans } } }

/-- Encrypt and authenticate `sub` under `keys` bound to `session`, valid until `expires_s`.
Coarsens spans if the fine-grained encoding exceeds `maxBytes`; returns `none` if even that does. -/
def StatelessSub.token (sub : StatelessSub) (keys : Auth.Keys) (expires_s : Nat)
    (session : String := "") (maxBytes : Nat := subCookie_max) : Option String :=
  let t := Auth.box keys subCookiePurpose expires_s sub.encodeText.toUTF8 session
  if t.utf8ByteSize ≤ maxBytes then some t
  else
    let coarse := Auth.box keys subCookiePurpose expires_s sub.coarsen.encodeText.toUTF8 session
    if coarse.utf8ByteSize ≤ maxBytes then some coarse else none

/-- Decrypt, authenticate, and validate a stateless subscription token under `keys` for `session`
at `now_s`. Fails closed if tampered, wrong session, expired, or any individual watch expired. -/
def StatelessSub.ofToken? (keys : Auth.Keys) (now_s : Nat) (token : String)
    (session : String := "") (maxBytes : Nat := subCookie_max) : Option StatelessSub := do
  if token.utf8ByteSize > maxBytes then none
  let bs ← Auth.unbox? keys subCookiePurpose now_s token session
  let text ← String.fromUTF8? bs
  let sub ← StatelessSub.decodeText? text
  if sub.watches.all (fun w => now_s < w.expires_s) then some sub else none

/-- Build the `Set-Cookie` for a stateless live subscription, strictly scoped to `Path=/_lanes/live`
so watch state is NEVER sent on normal application requests. -/
def subCookie (token : String) (maxAge_s : Option Nat := none) (secure : Bool := false) : Cookie :=
  { name := subCookieName
    value := token
    path := "/_lanes/live"
    maxAge_s := maxAge_s
    httpOnly := true
    secure := secure
    sameSite := .lax }

/-- Build an expired `Set-Cookie` clearing `subCookieName` on `Path=/_lanes/live`. -/
def clearSubCookie (secure : Bool := false) : Cookie :=
  (subCookie "" (some 0) secure).expired

/-- Extract the stateless subscription cookie from `GET /_lanes/live` or `POST /_lanes/live`. -/
def subCookie? (r : Request) : Option String :=
  r.cookie? subCookieName

def SubWatch.toJson (w : SubWatch) : Json :=
  .obj #[("id", .num w.id), ("token", .str w.token)]

def SubWatch.ofJson? (j : Json) : Except String SubWatch := do
  let id ← j.getObjValAs? Nat "id"
  let token ← j.getObjValAs? String "token"
  return { id, token }

def SubRequest.toJson : SubRequest → Json
  | .create ws =>
    .obj #[("op", .str "create"), ("watches", .arr (ws.map SubWatch.toJson).toArray)]
  | .upsert h ws =>
    .obj #[("handle", .str h), ("op", .str "upsert"), ("watches", .arr (ws.map SubWatch.toJson).toArray)]
  | .remove h ids =>
    .obj #[("handle", .str h), ("ids", .arr (ids.map fun n => .num n).toArray), ("op", .str "remove")]
  | .close h =>
    .obj #[("handle", .str h), ("op", .str "close")]

def SubRequest.ofJson? (j : Json) : Except String SubRequest := do
  let op ← j.getObjValAs? String "op"
  match op with
  | "create" =>
    let arr ← (← j.getObjVal? "watches").getArr?
    let ws ← arr.toList.mapM SubWatch.ofJson?
    return .create ws
  | "upsert" =>
    let h ← j.getObjValAs? String "handle"
    let arr ← (← j.getObjVal? "watches").getArr?
    let ws ← arr.toList.mapM SubWatch.ofJson?
    return .upsert h ws
  | "remove" =>
    let h ← j.getObjValAs? String "handle"
    let arr ← (← j.getObjVal? "ids").getArr?
    let ids ← arr.toList.mapM Json.getNat?
    return .remove h ids
  | "close" =>
    let h ← j.getObjValAs? String "handle"
    return .close h
  | other => .error s!"unknown live subscription op: {other}"

/-- Parse and bound-check a `POST /_lanes/live` JSON body. -/
def SubRequest.parseBody (body : ByteArray) : Except String SubRequest := do
  if body.size > subBody_max then
    .error s!"subscription body exceeds {subBody_max} bytes"
  else
    let text ← match String.fromUTF8? body with
      | some s => .ok s
      | none => .error "invalid UTF-8 in subscription body"
    let j ← Json.parse text
    let req ← SubRequest.ofJson? j
    match req with
    | .create ws =>
      if ws.length > subWatches_max then
        .error s!"a subscription watches at most {subWatches_max} routes"
      else .ok (.create ws)
    | .upsert h ws =>
      if !validHandle h then .error "invalid subscription handle"
      else if ws.length > subWatches_max then
        .error s!"a subscription watches at most {subWatches_max} routes"
      else .ok (.upsert h ws)
    | .remove h ids =>
      if !validHandle h then .error "invalid subscription handle"
      else if ids.length > subWatches_max then
        .error s!"too many watch ids to remove"
      else .ok (.remove h ids)
    | .close h =>
      if !validHandle h then .error "invalid subscription handle"
      else .ok (.close h)

def SubResponse.toJson : SubResponse → Json
  | .subscribed h count refused none =>
    .obj #[("count", .num count), ("handle", .str h), ("ok", .bool true), ("op", .str "subscribed"),
           ("refused", .arr (refused.map fun n => .num n).toArray)]
  | .subscribed h count refused (some tok) =>
    .obj #[("count", .num count), ("handle", .str h), ("ok", .bool true), ("op", .str "subscribed"),
           ("refused", .arr (refused.map fun n => .num n).toArray), ("token", .str tok)]
  | .removed h count none =>
    .obj #[("count", .num count), ("handle", .str h), ("ok", .bool true), ("op", .str "removed")]
  | .removed h count (some tok) =>
    .obj #[("count", .num count), ("handle", .str h), ("ok", .bool true), ("op", .str "removed"),
           ("token", .str tok)]
  | .closed h =>
    .obj #[("handle", .str h), ("ok", .bool true), ("op", .str "closed")]
  | .err code message =>
    .obj #[("code", .str code), ("error", .str message), ("ok", .bool false)]

def SubResponse.ofJson? (j : Json) : Except String SubResponse := do
  let ok ← j.getObjValAs? Bool "ok"
  if ok then
    let op ← j.getObjValAs? String "op"
    let h ← j.getObjValAs? String "handle"
    let tok := match j.getObjValAs? String "token" with
      | .ok s => some s
      | .error _ => none
    match op with
    | "subscribed" =>
      let count ← j.getObjValAs? Nat "count"
      let refused ← match j.getObjVal? "refused" with
        | .ok rj => do
          let arr ← rj.getArr?
          arr.toList.mapM Json.getNat?
        | .error _ => .ok []
      return .subscribed h count refused tok
    | "removed" =>
      let count ← j.getObjValAs? Nat "count"
      return .removed h count tok
    | "closed" => return .closed h
    | other => .error s!"unknown live subscription response op: {other}"
  else
    let code ← j.getObjValAs? String "code"
    let msg ← j.getObjValAs? String "error"
    return .err code msg

def SubResponse.toHttpResponse (status : Nat) (resp : SubResponse) (cookie : Option Cookie := none) :
    Response :=
  let base : Response := {
    status
    headers := [("content-type", "application/json; charset=utf-8"), ("cache-control", "no-store")]
    body := (Json.compress resp.toJson).toUTF8 }
  match cookie with
  | some c => base.setCookie c
  | none => base

/-- The tokens a legacy stream's request names, or why it is refused: none, or more than `tokens_max`. -/
def tokens (r : Request) : Except String (List String) :=
  let ts := (r.query.filter (·.1 == "w")).map (·.2)
  if ts.isEmpty then .error "a stream watches at least one route"
  else if ts.length ≤ tokens_max then .ok ts
  else .error s!"a stream watches at most {tokens_max} routes, and this one names {ts.length}"

/-- An event's id: the connection, and the number of the event on it. -/
def eventId (conn n : Nat) : String := s!"{conn}:{n}"

/-- The connection and the number of the last event a pull's `after` names. -/
def eventId? (s : String) : Option (Nat × Nat) :=
  match s.splitOn ":" with
  | [c, n] => do some (← c.toNat?, ← n.toNat?)
  | _ => none

/-- An event; its `data` is not empty, since a part with no bytes is no part (`Stream.part`). -/
def event (conn n : Nat) (name data : String) : Response :=
  Sse.Event.response { data, event := some name, id := some (eventId conn n) }

/-! ## Decisions -/

/-- Whether a client must watch a route again: unless the token it fetched under, if it verifies,
names the same route and covers what the response read. -/
def rewatch (old : Option Watch) (w : Watch) : Bool :=
  match old with
  | some o => !(o.route == w.route && covered o.spans w.spans)
  | none => true

/-- A live route's headers: its version, and with a token, the token and whether to watch again;
with none, no token, which tells the client to stop watching the route. -/
def headers (v : Version) (token : Option String) (again : Bool) : List (String × String) :=
  ("lanes-version", version v) ::
    match token with
    | some t => [(tokenHeader, t), (rewatchHeader, if again then "1" else "0")]
    | none => []

/-- What waits for a stream's next pull: every kind of output once, each query once, so at most
the stream's watches. -/
structure Pending where
  full : Bool := false
  resync : Bool := false
  refused : List Nat := []
  changed : List Nat := []
  deriving DecidableEq, Repr

def addNew (l : List Nat) (q : Nat) : List Nat := if l.contains q then l else l ++ [q]

def Pending.add (p : Pending) : Db.Live.Out Nat Nat → Pending
  | .full _ => { p with full := true }
  | .resync _ => { p with resync := true }
  | .refused _ q => { p with refused := addNew p.refused q }
  | .changed _ qs => { p with changed := qs.foldl addNew p.changed }

def indexes (qs : List Nat) : String := " ".intercalate (qs.map toString)

/-- The event a pull is answered with, and what waits for the next: a connection refused ends the
rest; a resync covers what changed; a refusal, the changes of the queries it names. -/
def Pending.next (p : Pending) : Option ((String × String) × Pending) :=
  if p.full then some (("full", "conns_max"), {})
  else if p.resync then some (("resync", "all"), { p with resync := false, changed := [] })
  else if !p.refused.isEmpty then
    some (("refused", indexes p.refused), { p with refused := [], changed := p.changed.filter (!p.refused.contains ·) })
  else if !p.changed.isEmpty then some (("changed", indexes p.changed), {})
  else none

end Lanes.Http.Live
