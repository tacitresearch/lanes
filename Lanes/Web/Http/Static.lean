/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Web.Http.Cookie
public import Lanes.Web.Http.Negotiate
public import Lanes.Lib.Crypto.Native
public import Lanes.Lib.Encoding.Digits
public import Lanes.Lib.Time.Format

/-!
Static asset serving as pure data: content-hashed strong ETags, `If-None-Match` (`304`),
`Last-Modified` / `If-Modified-Since` (`304`), single byte-`Range` (`206` / `416`),
`Accept-Encoding` negotiation over precompressed representations, MIME type lookup by extension
(including `.wasm`, `.pdf`, `.mp4`, `.avif`, `.webp`, `.woff2`, `.mjs`), `Cache-Control`, and
`X-Content-Type-Options: nosniff`.
-/

@[expose] public section

namespace Lanes.Http.Cache

/-- The `If-None-Match` of `req`, its lines joined into one list (RFC 9110 §5.3), if it has one. -/
def ifNoneMatch? (req : Request) : Option String :=
  match req.headerValues "if-none-match" with
  | [] => none
  | values => some (", ".intercalate values)

end Lanes.Http.Cache

namespace Lanes.Http.Static

/-- A static file served at `path` (decoded segments, e.g. `["static", "app.css"]`). -/
structure Asset where
  path : List String
  contentType : String
  body : ByteArray
  etag : String
  cacheControl : String := "no-cache"
  /-- Optional last-modification timestamp in Unix seconds (emits `Last-Modified` and honors
  `If-Modified-Since` when `If-None-Match` is absent). -/
  lastModified_s : Option Int := none
  /-- Optional precompressed representations (e.g. `[("br", brBytes), ("gzip", gzBytes)]`) in
  server preference order, negotiated against `Accept-Encoding`. -/
  encodings : List (String × ByteArray) := []
  deriving DecidableEq, Repr

/-- Compute a strong quoted ETag from the first 16 bytes (32 hex chars) of the SHA-256 digest. -/
def etagOf (body : ByteArray) : String :=
  "\"" ++ (Bytes.hex (Sha256.hash body)).take 32 ++ "\""

/-- Compute a 16-hex-character (64-bit) content fingerprint from the SHA-256 digest of `body`. -/
def fingerprintOf (body : ByteArray) : String :=
  ((Bytes.hex (Sha256.hash body)).take 16).copy

/-- Insert `hash` before the last dot-separated extension of a filename segment
(`"style.css"` → `"style.<hash>.css"`, `"app.min.js"` → `"app.min.<hash>.js"`,
`"foo"` → `"foo.<hash>"`). Empty segments yield `hash`; dotfiles with no stem or trailing-dot
names append `.<hash>`. -/
def fingerprintSegment (seg hash : String) : String :=
  if seg.isEmpty then hash
  else
    match (seg.splitOn ".").reverse with
    | [] => hash
    | [_] => seg ++ "." ++ hash
    | ext :: revStem =>
      let stem := ".".intercalate revStem.reverse
      if stem.isEmpty || ext.isEmpty then seg ++ "." ++ hash
      else stem ++ "." ++ hash ++ "." ++ ext

/-- Fingerprint the final path segment of `path`, or return `[hash]` when `path` is empty. -/
def fingerprintPath (path : List String) (hash : String) : List String :=
  match path with
  | [] => [hash]
  | [last] => [fingerprintSegment last hash]
  | seg :: rest => seg :: fingerprintPath rest hash

/-- `Cache-Control` header value for content-hashed immutable assets (1 year). -/
def immutableCacheControl : String :=
  "public, max-age=31536000, immutable"

/-- Infer a standard `Content-Type` from a filename extension. -/
def contentTypeOf (name : String) : String :=
  let lower := name.toLower
  if lower.endsWith ".css" then "text/css; charset=utf-8"
  else if lower.endsWith ".js" || lower.endsWith ".mjs" then "text/javascript; charset=utf-8"
  else if lower.endsWith ".wasm" then "application/wasm"
  else if lower.endsWith ".html" || lower.endsWith ".htm" then "text/html; charset=utf-8"
  else if lower.endsWith ".svg" then "image/svg+xml"
  else if lower.endsWith ".png" then "image/png"
  else if lower.endsWith ".jpg" || lower.endsWith ".jpeg" then "image/jpeg"
  else if lower.endsWith ".gif" then "image/gif"
  else if lower.endsWith ".webp" then "image/webp"
  else if lower.endsWith ".avif" then "image/avif"
  else if lower.endsWith ".ico" then "image/x-icon"
  else if lower.endsWith ".woff2" then "font/woff2"
  else if lower.endsWith ".woff" then "font/woff"
  else if lower.endsWith ".pdf" then "application/pdf"
  else if lower.endsWith ".mp4" then "video/mp4"
  else if lower.endsWith ".webm" then "video/webm"
  else if lower.endsWith ".mp3" then "audio/mpeg"
  else if lower.endsWith ".xml" then "application/xml; charset=utf-8"
  else if lower.endsWith ".json" || lower.endsWith ".map" then "application/json; charset=utf-8"
  else if lower.endsWith ".txt" then "text/plain; charset=utf-8"
  else "application/octet-stream"

namespace Asset

/-- Build a static asset with an automatically computed SHA-256 ETag. -/
def ofBytes (path : List String) (body : ByteArray)
    (contentType : String := contentTypeOf (path.getLastD ""))
    (cacheControl : String := "no-cache") : Asset :=
  { path, contentType, body, etag := etagOf body, cacheControl }

/-- Build a UTF-8 text asset (CSS, JS, SVG) with an automatically computed SHA-256 ETag. -/
def ofText (path : List String) (text : String)
    (contentType : String := contentTypeOf (path.getLastD ""))
    (cacheControl : String := "no-cache") : Asset :=
  ofBytes path text.toUTF8 contentType cacheControl

/-- Mark an asset as immutable (`public, max-age=31536000, immutable`). Use directly only when
the path is already externally versioned or fingerprinted; otherwise prefer `Asset.fingerprinted`. -/
def immutable (a : Asset) : Asset :=
  { a with cacheControl := immutableCacheControl }

/-- Rewrite the asset's last path segment to include a 16-hex-char (64-bit) truncated SHA-256
prefix of `body` before its extension (`style.css` → `style.<hash>.css`, `foo` → `foo.<hash>`)
and mark it immutable via `Asset.immutable`. Distinct bodies produce distinct URLs modulo 64-bit
SHA-256 prefix collision, so browsers and CDNs can cache the response indefinitely. -/
def fingerprinted (a : Asset) : Asset :=
  { a.immutable with path := fingerprintPath a.path (fingerprintOf a.body) }

/-- Set `Last-Modified` from a `Civil.DateTime`. -/
def withLastModified (a : Asset) (dt : Civil.DateTime) : Asset :=
  { a with lastModified_s := some dt.toUnix }

/-- Set `Last-Modified` from Unix epoch seconds. -/
def withLastModifiedUnix (a : Asset) (unix_s : Int) : Asset :=
  { a with lastModified_s := some unix_s }

/-- Attach a precompressed representation (e.g. `"gzip"`, `"br"`) for `Accept-Encoding` negotiation. -/
def withEncoding (a : Asset) (encoding : String) (bytes : ByteArray) : Asset :=
  { a with encodings := a.encodings ++ [(encoding.toLower, bytes)] }

/-- The URL path for linking to this asset from HTML views. -/
def url (a : Asset) : String :=
  "/" ++ "/".intercalate (a.path.map percentEncode)

end Asset

/-- Whether an `If-None-Match` header value matches `etag` (exact, weak `W/` prefix, in a list of
quoted entity tags, or the whole value `*`): the
weak comparison RFC 9110 §13.1.2 asks of `If-None-Match`, for static assets and for the routes that
declare a `Freshness` (`Cache.revalidate`) alike. -/
def matchesEtag (header etag : String) : Bool :=
  header == etag || header.trimAscii.toString == "*" || (etagList header.toList).contains etag
where
  /-- The rest of a quoted entity tag after its opening quote: its opaque characters, commas
  included, and what follows its closing quote; `none` when it is not closed. -/
  quoted : List Char → Option (List Char × List Char)
    | [] => none
    | '"' :: rest => some ([], rest)
    | c :: rest => (quoted rest).map fun (q, r) => (c :: q, r)
  /-- The entity tags of an `If-None-Match` list (RFC 9110 §8.8.3: `[W/]"opaque"`, separated by
  commas and blanks, a comma inside the quotes being part of the tag), each with its `W/` dropped
  and its quotes kept, up to the first item that is not one. -/
  etagList (cs : List Char) : List String := go cs.length cs
  go : Nat → List Char → List String
    | 0, _ | _, [] => []
    | n + 1, c :: rest =>
      if c == ' ' || c == '\t' || c == ',' then go n rest
      else
        let opened := match c :: rest with
          | 'W' :: '/' :: '"' :: r => some r
          | '"' :: r => some r
          | _ => none
        match opened.bind quoted with
        | some (q, r) => ("\"" ++ String.ofList q ++ "\"") :: go n r
        | none => []

/-- Whether `If-Modified-Since` shows the asset (`lmUnix_s`) has not been modified since the
client's cached copy. -/
def notModifiedSince (lmUnix_s : Int) (header : String) : Bool :=
  let lmDate := Civil.DateTime.ofUnix lmUnix_s
  match TimeFormat.parseHttpDate lmDate.date.year header.trimAscii.toString with
  | some ims => lmUnix_s ≤ ims.toUnix
  | none => false

/-- Outcome of evaluating a single RFC 9110 §14.1.2 `Range: bytes=...` header against `total`
bytes. `ignore` means no applicable single byte-range header was present (serve `200`). -/
inductive RangeEval where
  | ignore
  | slice (start stop : Nat)
  | unsatisfiable
  deriving DecidableEq, Repr

/-- Parse and resolve a single RFC 9110 §14.1.2 byte-range (`bytes=start-end`, `bytes=start-`,
or `bytes=-suffix`) against a representation of `total` bytes. Multi-range specs or unknown units
yield `.ignore` (serving the full `200` representation). -/
def evalRange (header : String) (total : Nat) : RangeEval :=
  let trimmed := header.trimAscii.toString
  if !trimmed.toLower.startsWith "bytes=" then .ignore
  else
    let spec := (trimmed.drop 6).trimAscii.toString
    if spec.contains ',' then .ignore
    else
      match spec.splitOn "-" with
      | ["", suffixStr] =>
        match suffixStr.toNat? with
        | none => .ignore
        | some suffix =>
          if total == 0 || suffix == 0 then .unsatisfiable
          else
            let take := min suffix total
            .slice (total - take) (total - 1)
      | [startStr, ""] =>
        match startStr.toNat? with
        | none => .ignore
        | some start =>
          if start < total then .slice start (total - 1) else .unsatisfiable
      | [startStr, endStr] =>
        match startStr.toNat?, endStr.toNat? with
        | some start, some stop =>
          if start ≤ stop then
            if start < total then .slice start (min stop (total - 1)) else .unsatisfiable
          else .ignore
        | _, _ => .ignore
      | _ => .ignore

/-- Select the encoded body `(some encoding, bytes)` via `Accept-Encoding`, or `(none, asset.body)`
when no precompressed representation applies. -/
private def selectRepresentation (asset : Asset) (request : Request) : Option String × ByteArray :=
  if asset.encodings.isEmpty then (none, asset.body)
  else
    match negotiateEncoding request (asset.encodings.map Prod.fst) with
    | none => (none, asset.body)
    | some enc =>
      match asset.encodings.find? (·.1 == enc) with
      | some (_, bytes) => (some enc, bytes)
      | none => (none, asset.body)

/-- Answer a matched `GET` request for `asset` with `304` (`If-None-Match` or `If-Modified-Since`),
`206`/`416` (`Range`, unless an `If-Range` names another version), optional `Content-Encoding` negotiation, or `200` with headers. -/
@[no_expose] def respond (asset : Asset) (request : Request) : Response :=
  let lmHeader : List (String × String) :=
    match asset.lastModified_s with
    | none => []
    | some s =>
      match TimeFormat.printHttpDate? (Civil.DateTime.ofUnix s) with
      | some formatted => [("last-modified", formatted)]
      | none => []
  let varyHeader : List (String × String) :=
    if asset.encodings.isEmpty then [] else [("vary", "Accept-Encoding")]
  let base : List (String × String) := [
    ("etag", asset.etag),
    ("cache-control", asset.cacheControl),
    ("x-content-type-options", "nosniff")
  ] ++ lmHeader ++ varyHeader
  match Cache.ifNoneMatch? request with
  | some inm =>
    if matchesEtag inm asset.etag then { status := 304, headers := base }
    else fullOrRange base
  | none =>
    let imsNotMod := match asset.lastModified_s, request.header? "if-modified-since" with
      | some lm, some ims => notModifiedSince lm ims
      | _, _ => false
    if imsNotMod then { status := 304, headers := base }
    else fullOrRange base
where
  fullOrRange (base : List (String × String)) : Response :=
    let (enc?, repBody) := selectRepresentation asset request
    let encHeader : List (String × String) :=
      match enc? with
      | some enc => [("content-encoding", enc)]
      | none => []
    let common := ("content-type", asset.contentType) :: ("accept-ranges", "bytes") :: encHeader ++ base
    -- RFC 9110 §13.1.5: a `Range` under an `If-Range` that is not this asset's validator is
    -- ignored, so a client never joins bytes of two versions.
    let current := (request.header? "if-range").all fun given =>
      given == asset.etag || base.lookup "last-modified" == some given
    match if current then request.header? "range" else none with
    | none =>
      { status := 200, headers := common, body := repBody }
    | some rangeHdr =>
      match evalRange rangeHdr repBody.size with
      | .ignore =>
        { status := 200, headers := common, body := repBody }
      | .unsatisfiable =>
        { status := 416
          headers := ("content-range", s!"bytes */{repBody.size}") :: base
          body := .empty }
      | .slice start stop =>
        { status := 206
          headers := ("content-range", s!"bytes {start}-{stop}/{repBody.size}") :: common
          body := repBody.extract start (stop + 1) }

/-- Serve the first asset in `assets` matching a `GET` request's path, or `none`. -/
def serve (assets : List Asset) (request : Request) : Option Response :=
  if request.method != .get then none
  else (assets.find? (·.path == request.path)).map (respond · request)

/-- Non-`GET` requests are never answered by static asset serving. -/
theorem serve_non_get (assets : List Asset) (request : Request) (h : request.method ≠ .get) :
    serve assets request = none := by
  simp [serve, h]

/-- A request with a matching `If-None-Match` ETag receives `304` with an empty body. -/
theorem respond_not_modified (asset : Asset) (request : Request)
    (h : Cache.ifNoneMatch? request = some asset.etag) :
    (respond asset request).status = 304 ∧ (respond asset request).body = .empty := by
  simp [respond, h, matchesEtag]

/-- A request with `If-Modified-Since` at or after `lastModified_s` (and no `If-None-Match`)
receives `304` with an empty body. -/
theorem respond_not_modified_since (asset : Asset) (request : Request) {lm : Int} {ims : String}
    (hinm : Cache.ifNoneMatch? request = none)
    (hlm : asset.lastModified_s = some lm)
    (hims : request.header? "if-modified-since" = some ims)
    (hnotMod : notModifiedSince lm ims = true) :
    (respond asset request).status = 304 ∧ (respond asset request).body = .empty := by
  simp [respond, hinm, hlm, hims, hnotMod]

/-- A request without conditional headers or `Range` on an asset without precompressed encodings
receives `200` with the asset's body. -/
theorem respond_ok (asset : Asset) (request : Request)
    (h : Cache.ifNoneMatch? request = none)
    (hims : request.header? "if-modified-since" = none)
    (hrange : request.header? "range" = none)
    (henc : asset.encodings = []) :
    (respond asset request).status = 200 ∧ (respond asset request).body = asset.body := by
  cases hlm : asset.lastModified_s <;>
    simp [respond, respond.fullOrRange, selectRepresentation, h, hims, hrange, henc, hlm]

/-- A valid single byte `Range` request receives `206 Partial Content` with the exact byte slice
and matching `Content-Range` header. -/
theorem respond_partial_content (asset : Asset) (request : Request) {rangeHdr : String}
    {start stop : Nat}
    (hinm : Cache.ifNoneMatch? request = none)
    (hims : request.header? "if-modified-since" = none)
    (henc : asset.encodings = [])
    (hif : request.header? "if-range" = none)
    (hrange : request.header? "range" = some rangeHdr)
    (heval : evalRange rangeHdr asset.body.size = .slice start stop) :
    (respond asset request).status = 206 ∧
      (respond asset request).body = asset.body.extract start (stop + 1) ∧
      (respond asset request).header? "content-range" =
        some s!"bytes {start}-{stop}/{asset.body.size}" := by
  cases hlm : asset.lastModified_s <;>
    simp [respond, respond.fullOrRange, selectRepresentation, hinm, hims, henc, hif, hrange, heval, hlm,
      Response.header?, headerValue?]

/-- A `Range` under an `If-Range` that names another version than the asset's is ignored: the
whole body is answered, `200`, so a client never joins bytes of two versions. -/
theorem respond_stale_range (asset : Asset) (request : Request) {given : String}
    (hinm : Cache.ifNoneMatch? request = none)
    (hims : request.header? "if-modified-since" = none)
    (henc : asset.encodings = [])
    (hlm : asset.lastModified_s = none)
    (hif : request.header? "if-range" = some given) (hne : given ≠ asset.etag) :
    (respond asset request).status = 200 ∧ (respond asset request).body = asset.body := by
  simp [respond, respond.fullOrRange, selectRepresentation, hinm, hims, henc, hif, hlm, hne,
    List.lookup]

/-- An unsatisfiable `Range` request receives `416 Range Not Satisfiable` with an empty body and
`Content-Range: bytes */<size>`. -/
theorem respond_range_not_satisfiable (asset : Asset) (request : Request) {rangeHdr : String}
    (hinm : Cache.ifNoneMatch? request = none)
    (hims : request.header? "if-modified-since" = none)
    (henc : asset.encodings = [])
    (hif : request.header? "if-range" = none)
    (hrange : request.header? "range" = some rangeHdr)
    (heval : evalRange rangeHdr asset.body.size = .unsatisfiable) :
    (respond asset request).status = 416 ∧
      (respond asset request).body = .empty ∧
      (respond asset request).header? "content-range" = some s!"bytes */{asset.body.size}" := by
  cases hlm : asset.lastModified_s <;>
    simp [respond, respond.fullOrRange, selectRepresentation, hinm, hims, henc, hif, hrange, heval, hlm,
      Response.header?, headerValue?]

/-- Fingerprinting preserves the asset's body. -/
@[simp] theorem Asset.fingerprinted_body (a : Asset) : a.fingerprinted.body = a.body := rfl

/-- Fingerprinting preserves the asset's ETag. -/
@[simp] theorem Asset.fingerprinted_etag (a : Asset) : a.fingerprinted.etag = a.etag := rfl

/-- Fingerprinting preserves the asset's `Content-Type`. -/
@[simp] theorem Asset.fingerprinted_contentType (a : Asset) :
    a.fingerprinted.contentType = a.contentType := rfl

/-- Fingerprinting sets `Cache-Control` to `immutableCacheControl`. -/
@[simp] theorem Asset.fingerprinted_cacheControl (a : Asset) :
    a.fingerprinted.cacheControl = immutableCacheControl := rfl

/-- Fingerprinting preserves `lastModified_s`. -/
@[simp] theorem Asset.fingerprinted_lastModified_s (a : Asset) :
    a.fingerprinted.lastModified_s = a.lastModified_s := rfl

/-- Fingerprinting preserves precompressed `encodings`. -/
@[simp] theorem Asset.fingerprinted_encodings (a : Asset) :
    a.fingerprinted.encodings = a.encodings := rfl

/-- Fingerprinting a path always produces a non-empty path (even if the input path is empty). -/
theorem fingerprintPath_ne_nil (path : List String) (hash : String) :
    fingerprintPath path hash ≠ [] := by
  cases path with
  | nil => simp [fingerprintPath]
  | cons seg rest =>
    cases rest <;> simp [fingerprintPath]

/-- A fingerprinted asset always has a non-empty path. -/
theorem Asset.fingerprinted_path_nonempty (a : Asset) : a.fingerprinted.path ≠ [] :=
  fingerprintPath_ne_nil a.path (fingerprintOf a.body)

private theorem toLower_eq_toLower_iff (s t : String) :
    s.toLower = t.toLower ↔ s.toList.map Char.toLower = t.toList.map Char.toLower := by
  rw [← String.toList_inj, String.toLower, String.toLower, String.toList_map, String.toList_map]

/-- Serving a fingerprinted asset at its own `path` to an unconditional `GET` request (without
precompressed encodings) returns `200`, the original body, the asset's ETag, and immutable
`Cache-Control`. -/
theorem Asset.fingerprinted_serves_url (a : Asset) (request : Request)
    (hget : request.method = .get)
    (hpath : request.path = a.fingerprinted.path)
    (hinm : Cache.ifNoneMatch? request = none)
    (hims : request.header? "if-modified-since" = none)
    (hrange : request.header? "range" = none)
    (henc : a.encodings = []) :
    ∃ resp, serve [a.fingerprinted] request = some resp ∧
      resp.status = 200 ∧
      resp.body = a.body ∧
      resp.header? "etag" = some a.etag ∧
      resp.header? "cache-control" = some immutableCacheControl := by
  refine ⟨respond a.fingerprinted request, ?_, ?_⟩
  · simp [serve, hget, hpath]
  · cases hlm : a.lastModified_s <;>
      simp [respond, respond.fullOrRange, selectRepresentation, hinm, hims, hrange, henc, hlm,
        Response.header?, headerValue?, Asset.fingerprinted, Asset.immutable,
        toLower_eq_toLower_iff]

/-- Serving a fingerprinted asset at its own `path` with a matching `If-None-Match` ETag returns
`304` with an empty body and immutable `Cache-Control`. -/
theorem Asset.fingerprinted_not_modified (a : Asset) (request : Request)
    (hget : request.method = .get)
    (hpath : request.path = a.fingerprinted.path)
    (hinm : Cache.ifNoneMatch? request = some a.etag) :
    ∃ resp, serve [a.fingerprinted] request = some resp ∧
      resp.status = 304 ∧
      resp.body = .empty ∧
      resp.header? "cache-control" = some immutableCacheControl := by
  refine ⟨respond a.fingerprinted request, ?_, ?_⟩
  · simp [serve, hget, hpath]
  · simp [respond, hinm, matchesEtag, Response.header?, headerValue?, Asset.fingerprinted,
      Asset.immutable, toLower_eq_toLower_iff]

end Lanes.Http.Static
