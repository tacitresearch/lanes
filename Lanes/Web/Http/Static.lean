/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Web.Http.Cookie
public import Lanes.Lib.Crypto.Native
public import Lanes.Lib.Encoding.Digits

/-!
Static asset serving as pure data: content-hashed strong ETags, `If-None-Match` (`304`), MIME type
lookup by extension, `Cache-Control`, and `X-Content-Type-Options: nosniff`.
-/

@[expose] public section

namespace Lanes.Http.Static

/-- A static file served at `path` (decoded segments, e.g. `["static", "app.css"]`). -/
structure Asset where
  path : List String
  contentType : String
  body : ByteArray
  etag : String
  cacheControl : String := "public, max-age=3600"
  deriving DecidableEq, Repr

/-- Compute a strong quoted ETag from the first 16 bytes (32 hex chars) of the SHA-256 digest. -/
def etagOf (body : ByteArray) : String :=
  "\"" ++ (Bytes.hex (Sha256.hash body)).take 32 ++ "\""

/-- Infer a standard `Content-Type` from a filename extension. -/
def contentTypeOf (name : String) : String :=
  let lower := name.toLower
  if lower.endsWith ".css" then "text/css; charset=utf-8"
  else if lower.endsWith ".js" || lower.endsWith ".mjs" then "text/javascript; charset=utf-8"
  else if lower.endsWith ".html" || lower.endsWith ".htm" then "text/html; charset=utf-8"
  else if lower.endsWith ".svg" then "image/svg+xml"
  else if lower.endsWith ".png" then "image/png"
  else if lower.endsWith ".jpg" || lower.endsWith ".jpeg" then "image/jpeg"
  else if lower.endsWith ".webp" then "image/webp"
  else if lower.endsWith ".ico" then "image/x-icon"
  else if lower.endsWith ".woff2" then "font/woff2"
  else if lower.endsWith ".json" then "application/json; charset=utf-8"
  else if lower.endsWith ".txt" then "text/plain; charset=utf-8"
  else "application/octet-stream"

namespace Asset

/-- Build a static asset with an automatically computed SHA-256 ETag. -/
def ofBytes (path : List String) (body : ByteArray)
    (contentType : String := contentTypeOf (path.getLastD ""))
    (cacheControl : String := "public, max-age=3600") : Asset :=
  { path, contentType, body, etag := etagOf body, cacheControl }

/-- Build a UTF-8 text asset (CSS, JS, SVG) with an automatically computed SHA-256 ETag. -/
def ofText (path : List String) (text : String)
    (contentType : String := contentTypeOf (path.getLastD ""))
    (cacheControl : String := "public, max-age=3600") : Asset :=
  ofBytes path text.toUTF8 contentType cacheControl

/-- Mark an asset immutable (for fingerprinted or versioned paths). -/
def immutable (a : Asset) : Asset :=
  { a with cacheControl := "public, max-age=31536000, immutable" }

/-- The URL path for linking to this asset from HTML views. -/
def url (a : Asset) : String :=
  "/" ++ "/".intercalate (a.path.map percentEncode)

end Asset

/-- Whether an `If-None-Match` header value matches `etag` (exact, weak `W/` prefix, or `*`). -/
def matchesEtag (header etag : String) : Bool :=
  header == etag || (header.splitOn ",").any fun part =>
    let item := part.trimAscii.toString
    item == "*" || item == etag || item == "W/" ++ etag

/-- Answer a matched `GET` request for `asset` with `304` on ETag match or `200` with headers. -/
def respond (asset : Asset) (request : Request) : Response :=
  let base : List (String × String) := [
    ("etag", asset.etag),
    ("cache-control", asset.cacheControl),
    ("x-content-type-options", "nosniff")
  ]
  if (request.header? "if-none-match").any (matchesEtag · asset.etag) then
    { status := 304, headers := base }
  else
    { status := 200, headers := ("content-type", asset.contentType) :: base, body := asset.body }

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
    (h : request.header? "if-none-match" = some asset.etag) :
    (respond asset request).status = 304 ∧ (respond asset request).body = .empty := by
  simp [respond, h, matchesEtag]

/-- A request without `If-None-Match` receives `200` with the asset's body. -/
theorem respond_ok (asset : Asset) (request : Request)
    (h : request.header? "if-none-match" = none) :
    (respond asset request).status = 200 ∧ (respond asset request).body = asset.body := by
  simp [respond, h]

end Lanes.Http.Static
