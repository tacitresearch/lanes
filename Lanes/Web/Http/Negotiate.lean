/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Web.Http.Basic
public import Lanes.Lib.Encoding.Json

/-!
Pure HTTP content negotiation (`Accept` for JSON vs HTML/text error responses and `Accept-Encoding`
for precompressed representations) following RFC 9110 §12.4.2 and §12.5.
-/

@[expose] public section

namespace Lanes.Http

/-- Parse an RFC 9110 qvalue (`0`, `1`, `0.5`, `0.75`, `1.000`, up to 3 fractional digits) into an
integer in `0..1000`. Returns `none` for malformed qvalues. -/
private def parseQValue? (raw : String) : Option Nat :=
  let s := raw.trimAscii.toString
  match s.splitOn "." with
  | ["0"] => some 0
  | ["1"] => some 1000
  | ["1", frac] =>
    if frac.length ≤ 3 && frac.toList.all (· == '0') then some 1000 else none
  | ["0", frac] =>
    if frac.length ≤ 3 && frac.toList.all Char.isDigit then
      let padded := frac ++ String.ofList (List.replicate (3 - frac.length) '0')
      padded.toNat?
    else none
  | _ => none

/-- Extract the quality value (`0..1000`, default `1000`) from the `;`-separated parameters of an
`Accept` or `Accept-Encoding` entry. -/
private def entryQuality (params : List String) : Option Nat :=
  match params.findSome? fun p =>
    match p.splitOn "=" with
    | [k, v] => if k.trimAscii.toString.toLower == "q" then some v else none
    | _ => none with
  | none => some 1000
  | some qRaw => parseQValue? qRaw

/-- Parse an `Accept` or `Accept-Encoding` header list into `(token, q)` pairs (lowercased,
`q ∈ 0..1000`). Malformed entries are skipped. -/
private def parseAcceptEntries (values : List String) : List (String × Nat) :=
  values.flatMap fun hdr =>
    (hdr.splitOn ",").filterMap fun item =>
      match item.splitOn ";" with
      | [] => none
      | head :: params =>
        let tok := head.trimAscii.toString.toLower
        if tok.isEmpty then none
        else (entryQuality params).map (tok, ·)

/-- Highest explicit quality value for `application/json` (or `application/*+json`) in `Accept`. -/
private def acceptJsonQuality (req : Request) : Nat :=
  let entries := parseAcceptEntries (req.headerValues "accept")
  entries.foldl (init := 0) fun best (mt, q) =>
    if mt == "application/json" || (mt.startsWith "application/" && mt.endsWith "+json") then
      max best q
    else best

/-- Highest explicit quality value for `text/html` or `application/xhtml+xml` in `Accept`. -/
private def acceptHtmlQuality (req : Request) : Nat :=
  let entries := parseAcceptEntries (req.headerValues "accept")
  entries.foldl (init := 0) fun best (mt, q) =>
    if mt == "text/html" || mt == "application/xhtml+xml" then
      max best q
    else best

/-- Whether `request`'s `Accept` header explicitly prefers `application/json` over HTML.
Returns `false` when no `Accept` header is sent (preserving plain-text/HTML defaults). -/
@[no_expose] def prefersJson (req : Request) : Bool :=
  let jq := acceptJsonQuality req
  let hq := acceptHtmlQuality req
  jq > 0 && (hq == 0 || jq > hq)

/-- The body of an error answered as JSON: `{"error":…,"status":…}`. A JSON API answers its own
refusals with it (`Response.jsonError`), and `formatError` the framework's. -/
structure ErrorBody where
  error : String
  status : Nat
  deriving DecidableEq, Repr

instance : ToJson ErrorBody where
  toJson b := .obj #[("error", .str b.error), ("status", .num b.status)]

instance : FromJson ErrorBody where
  fromJson? j := return { error := ← j.getObjValAs? String "error", status := ← j.getObjValAs? Nat "status" }

/-- `message` as an `ErrorBody` answered with `status`. -/
def Response.jsonError (message : String) (status : Nat) : Response :=
  Response.ofJson { error := message, status : ErrorBody } status

@[simp] theorem Response.jsonError_status (message : String) (status : Nat) :
    (Response.jsonError message status).status = status := rfl

/-- Format a framework error response (`400`, `401`, `403`, `404`, `405`, `413`, `429`), returning
an `ErrorBody` when the client negotiates `Accept: application/json` and plain UTF-8 text
otherwise. -/
def formatError (req : Request) (status : Nat) (message : String)
    (extraHeaders : List (String × String) := []) : Response :=
  if prefersJson req then
    let r := Response.jsonError message status
    { r with headers := r.headers ++ extraHeaders }
  else
    { status
      headers := ("content-type", "text/plain; charset=utf-8") :: extraHeaders
      body := (message ++ "\n").toUTF8 }

/-- Select the highest-quality encoding from `available` (preserving server preference order on
ties) accepted by `req`'s `Accept-Encoding` header with `q > 0`. Wildcard `*` matches any encoding
not explicitly excluded with `q=0`. -/
@[no_expose] def negotiateEncoding (req : Request) (available : List String) : Option String :=
  if available.isEmpty then none
  else
    let entries := parseAcceptEntries (req.headerValues "accept-encoding")
    if entries.isEmpty then none
    else
      let starQ := (entries.find? (·.1 == "*")).map (·.2)
      let qualityFor (enc : String) : Nat :=
        let low := enc.toLower
        match entries.find? (·.1 == low) with
        | some (_, q) => q
        | none => starQ.getD 0
      let best := available.foldl (init := (none : Option (String × Nat))) fun acc enc =>
        let q := qualityFor enc
        if q == 0 then acc
        else match acc with
          | none => some (enc, q)
          | some (_, bq) => if q > bq then some (enc, q) else acc
      best.map (·.1)

/-- When a request carries no `Accept` header, `prefersJson` is `false`. -/
theorem prefersJson_no_accept (req : Request) (h : req.headerValues "accept" = []) :
    prefersJson req = false := by
  simp [prefersJson, acceptJsonQuality, acceptHtmlQuality, parseAcceptEntries, h]

/-- When a request explicitly sends `Accept: application/json`, `formatError` returns
`application/json`. -/
theorem formatError_json_accept (req : Request) (status : Nat) (message : String)
    (extra : List (String × String))
    (h : prefersJson req = true) :
    (formatError req status message extra).status = status ∧
      (formatError req status message extra).header? "content-type" = some "application/json" := by
  simp [formatError, h, Response.header?, headerValue?, Response.jsonError, Response.ofJson,
    Response.json, Response.ofText]

/-- When `Accept` does not prefer JSON, `formatError` returns plain UTF-8 text. -/
theorem formatError_text_default (req : Request) (status : Nat) (message : String)
    (extra : List (String × String))
    (h : prefersJson req = false) :
    (formatError req status message extra).status = status ∧
      (formatError req status message extra).header? "content-type" = some "text/plain; charset=utf-8" := by
  simp [formatError, h, Response.header?, headerValue?]

end Lanes.Http
