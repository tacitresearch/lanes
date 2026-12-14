/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Web.Http.Basic

/-! # Pure CORS policy, preflight handling, and response headers (wildcard + credentials unrepresentable) -/

@[expose] public section

namespace Lanes.Http.Cors

/-- Which origins CORS allows. Wildcard (`*`) and `Access-Control-Allow-Credentials: true` are
mutually exclusive by construction. -/
inductive Origins where
  /-- `Access-Control-Allow-Origin: *`, never sending `Access-Control-Allow-Credentials`. -/
  | any
  /-- Exact origin allow-list; reflects the matched `Origin` with `Vary: Origin`, and optionally
  sends `Access-Control-Allow-Credentials: true`. -/
  | allowList (origins : List String) (credentials : Bool := false)
  deriving DecidableEq, Repr

/-- Cross-Origin Resource Sharing configuration for `Router` and its sub-routers. -/
structure Config where
  origins : Origins
  allowMethods : List Method := [.get, .head, .post, .put, .patch, .delete, .options]
  allowHeaders : List String := ["content-type", "authorization"]
  exposeHeaders : List String := []
  /-- Preflight cache lifetime (`Access-Control-Max-Age`), in seconds. -/
  maxAge_s : Option Nat := some 600
  deriving DecidableEq, Repr

def methodText : Method → String
  | .get => "GET"
  | .head => "HEAD"
  | .post => "POST"
  | .put => "PUT"
  | .patch => "PATCH"
  | .delete => "DELETE"
  | .options => "OPTIONS"

def parseMethod? (s : String) : Option Method :=
  match s.trimAscii.toString.toUpper with
  | "GET" => some .get
  | "HEAD" => some .head
  | "POST" => some .post
  | "PUT" => some .put
  | "PATCH" => some .patch
  | "DELETE" => some .delete
  | "OPTIONS" => some .options
  | _ => none

/-- Header value holds no CR or LF characters. -/
def safeHeaderValue (s : String) : Bool :=
  !s.isEmpty && s.toList.all fun c => c != '\r' && c != '\n'

/-- Evaluated CORS grant for `request`: `(allowOriginValue, allowCredentials, varyOrigin)`.
Rejects duplicate `Origin` headers. -/
def Config.allowOrigin? (cfg : Config) (request : Request) : Option (String × Bool × Bool) :=
  match request.singleHeader? "origin" with
  | none => none
  | some orig =>
    if !safeHeaderValue orig then none
    else match cfg.origins with
      | .any => some ("*", false, false)
      | .allowList allowed creds =>
        if orig != "*" && allowed.contains orig then some (orig, creds, true)
        else none

/-- Whether `request` is a browser CORS preflight (`OPTIONS` with `Origin` and
`Access-Control-Request-Method`). -/
def isPreflight (request : Request) : Bool :=
  request.method == .options
    && !(request.headerValues "origin").isEmpty
    && !(request.headerValues "access-control-request-method").isEmpty

/-- Whether every header listed across all `Access-Control-Request-Headers` headers (if present)
is allowed by `cfg.allowHeaders`. -/
def Config.requestedHeadersOk (cfg : Config) (request : Request) : Bool :=
  let allowed := cfg.allowHeaders.map (·.trimAscii.toString.toLower)
  (request.headerValues "access-control-request-headers").all fun raw =>
    let reqs := (raw.splitOn ",").map (·.trimAscii.toString.toLower) |>.filter (!·.isEmpty)
    reqs.all fun h => safeHeaderValue h && allowed.contains h

/-- Ensure `Vary` includes `Origin` without duplicating it. -/
def addVaryOrigin (headers : List (String × String)) : List (String × String) :=
  let hasOrigin := headers.any fun (k, v) =>
    k.toLower == "vary"
      && (v.splitOn ",").any fun item => item.trimAscii.toString.toLower == "origin"
  if hasOrigin then headers else headers ++ [("vary", "Origin")]

/-- Handle a CORS preflight request. Returns `none` for non-preflight requests, `some 204` with
CORS headers when allowed, and `some 403` without `Access-Control-Allow-Origin` when disallowed. -/
def Config.preflight? (cfg : Config) (request : Request) : Option Response :=
  if !isPreflight request then none
  else
    let methodOk := (request.singleHeader? "access-control-request-method").bind parseMethod?
      |>.any fun m => cfg.allowMethods.contains m
    let vary := match cfg.origins with | .any => false | .allowList _ _ => true
    let forbidden : Response :=
      let r := Response.text "cors forbidden\n" 403
      if vary then { r with headers := addVaryOrigin r.headers } else r
    match cfg.allowOrigin? request with
    | some (acao, creds, _) =>
      if methodOk && cfg.requestedHeadersOk request then
        let methods := ", ".intercalate (cfg.allowMethods.map methodText)
        let allowHdrs := cfg.allowHeaders.filter safeHeaderValue
        let hs : List (String × String) :=
          [("access-control-allow-origin", acao)]
          ++ (if creds then [("access-control-allow-credentials", "true")] else [])
          ++ (if methods.isEmpty then [] else [("access-control-allow-methods", methods)])
          ++ (if allowHdrs.isEmpty then [] else [("access-control-allow-headers", ", ".intercalate allowHdrs)])
          ++ (match cfg.maxAge_s with | some s => [("access-control-max-age", toString s)] | none => [])
          ++ (if vary then [("vary", "Origin")] else [])
        some { status := 204, headers := hs, body := ByteArray.empty }
      else
        some forbidden
    | none =>
      some forbidden

/-- Attach CORS headers to `response` when `request`'s origin is allowed. Under `.allowList`,
always emits `Vary: Origin` even when no origin is granted so shared caches never mix responses. -/
def Config.apply (cfg : Config) (request : Request) (response : Response) : Response :=
  match cfg.allowOrigin? request with
  | none =>
    match cfg.origins with
    | .any => response
    | .allowList _ _ => { response with headers := addVaryOrigin response.headers }
  | some (acao, creds, vary) =>
    let strip := ["access-control-allow-origin", "access-control-allow-credentials",
      "access-control-expose-headers"]
    let base := response.headers.filter fun (k, _) => !strip.contains k.toLower
    let expose := cfg.exposeHeaders.filter safeHeaderValue
    let added : List (String × String) :=
      [("access-control-allow-origin", acao)]
      ++ (if creds then [("access-control-allow-credentials", "true")] else [])
      ++ (if expose.isEmpty then [] else [("access-control-expose-headers", ", ".intercalate expose)])
    let hs := base ++ added
    { response with headers := if vary then addVaryOrigin hs else hs }

/-- Optional CORS application; definitionally the identity when `cors = none`. -/
def applyOpt (cors : Option Config) (request : Request) (response : Response) : Response :=
  match cors with
  | none => response
  | some cfg => cfg.apply request response

@[simp] theorem applyOpt_none (request : Request) (response : Response) :
    applyOpt none request response = response := rfl
@[simp] theorem applyOpt_some (cfg : Config) (request : Request) (response : Response) :
    applyOpt (some cfg) request response = cfg.apply request response := rfl

end Lanes.Http.Cors
