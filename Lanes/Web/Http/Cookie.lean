/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Web.Http.Wire

/-!
# Cookies

Use it for a cookie a response sets and a request carries: a `Cookie` record, whose every
attribute is named (`Response.setCookie`, `Response.clearCookie`), named with `Http.hostCookie`
(`__Host-` over HTTPS, decided by `Origin.isSecure` of the public origin), and read with
`Request.cookie?`. A cookie whose value must not be read or forged is an `Http.SealedCookie`
(`SealedCookie.make`, `SealedCookie.read`, `SealedCookie.clear`), sealed with an `Auth.Box`. Instead of: a `Set-Cookie` header written as text, a `Cookie` header
split by hand, or `startsWith "https:"`.

Cookies (RFC 6265) as data: reading the `Cookie` header of a request, and a `Set-Cookie` header
built from a `Cookie` whose every attribute is named. A cookie whose name or value the header
cannot carry is not set, so a value made from user data cannot add an attribute.

Also the check of where a request comes from that a form takes besides its token: a browser
names the origin of a cross-site `POST`.
-/

@[expose] public section

namespace Lanes.Http

inductive SameSite where
  | strict | lax | none
  deriving DecidableEq, Repr

def SameSite.name : SameSite → String
  | .strict => "Strict"
  | .lax => "Lax"
  | .none => "None"

/-- The defaults are the safe ones: not readable by scripts, sent only over HTTPS, not sent with
a request another site starts, except a top-level `GET`, and sent only to the host that set it. -/
structure Cookie where
  name : String
  value : String
  path : String := "/"
  /-- `Domain`: the cookie is also sent to every host under this one, such as a CDN on
  `cdn.example.com` for a site on `www.example.com` that sets it for `example.com`. -/
  domain : Option String := none
  maxAge_s : Option Nat := none
  httpOnly : Bool := true
  secure : Bool := true
  sameSite : SameSite := .lax
  deriving DecidableEq, Repr

/-- The characters RFC 6265 lets a cookie's value hold: visible ASCII but `"`, `,`, `;` and `\`. -/
def cookieOctet (c : Char) : Bool :=
  visible c && c != '"' && c != ',' && c != ';' && c != '\\'

namespace Cookie

/-- A browser enforces RFC 6265bis prefix and attribute rules: `__Host-` requires `Secure`,
`Path=/`, and no `Domain`; `__Secure-` and `SameSite=None` require `Secure`. -/
def valid (c : Cookie) : Bool :=
  token c.name && c.value.toList.all cookieOctet && c.path.toList.all cookieOctet
    && c.domain.all (·.toList.all cookieOctet)
    && (!c.name.startsWith "__Host-" || (c.domain.isNone && c.secure && c.path == "/"))
    && (!c.name.startsWith "__Secure-" || c.secure)
    && (c.sameSite != .none || c.secure)

/-- What `header` gives after the name and value, in order. -/
def attributes (c : Cookie) : List String :=
  ["Path=" ++ c.path] ++ (c.domain.map ("Domain=" ++ ·)).toList
    ++ (c.maxAge_s.map fun s => "Max-Age=" ++ toString s).toList
    ++ (if c.httpOnly then ["HttpOnly"] else []) ++ (if c.secure then ["Secure"] else [])
    ++ ["SameSite=" ++ c.sameSite.name]

def header (c : Cookie) : String :=
  "; ".intercalate ((c.name ++ "=" ++ c.value) :: c.attributes)

/-- The same cookie, expired: a browser that has it drops it. -/
def expired (c : Cookie) : Cookie :=
  { c with value := "", maxAge_s := some 0 }

end Cookie

/-- `chars` without the whitespace around them. -/
def trimBlank (chars : List Char) : List Char :=
  ((chars.dropWhile Char.isWhitespace).reverse.dropWhile Char.isWhitespace).reverse

/-- A piece of a `Cookie` header, trimmed and split at its first `=`; `none` without `=` or with
an empty name. -/
def parseCookie (part : List Char) : Option (String × String) :=
  match (trimBlank part).splitOn '=' with
  | name :: value :: rest =>
    if name.isEmpty then none
    else some (String.ofList name, String.ofList (['='].intercalate (value :: rest)))
  | _ => none

/-- The pairs of one `Cookie` header, `a=1; b=2`. -/
def parseCookies (header : String) : List (String × String) :=
  (header.toList.splitOn ';').filterMap parseCookie

/-- What a browser stores from a `Set-Cookie` header: the name and value, split at the first `=`
of the text before the first `;`, and the attributes, the pieces between the later `;`, each
trimmed. `none` if the text has no `=` or the name is empty. -/
def readSetCookie (header : String) : Option (String × String × List String) :=
  match header.toList.splitOn ';' with
  | pair :: attrs =>
    match pair.dropWhile (· != '=') with
    | '=' :: value =>
      let name := trimBlank (pair.takeWhile (· != '='))
      if name.isEmpty then none
      else some (String.ofList name, String.ofList (trimBlank value),
        attrs.map fun attr => String.ofList (trimBlank attr))
    | _ => none
  | [] => none

/-- The `Cookie` header a browser sends for the cookies it holds. -/
def cookieHeader (pairs : List (String × String)) : String :=
  "; ".intercalate (pairs.map fun pair => pair.1 ++ "=" ++ pair.2)

namespace Request

def cookies (r : Request) : List (String × String) :=
  (r.headerValues "cookie").flatMap parseCookies

def cookie? (r : Request) (name : String) : Option String :=
  (r.cookies.find? (·.1 == name)).map (·.2)

/-- Whether a request may change something on behalf of whoever the cookies name: at least one of
`Origin` or `Sec-Fetch-Site` must be present; `Origin`, when present, appears once and equals
`origin`; `Sec-Fetch-Site`, when present, appears once and is `same-origin` or `none`. Missing
both headers or duplicate headers fail closed. -/
def sameOrigin (r : Request) (origin : String) : Bool :=
  let origins := r.headerValues "origin"
  let sites := r.headerValues "sec-fetch-site"
  (!origins.isEmpty || !sites.isEmpty)
    && (match origins with
        | [] => true
        | [o] => o == origin
        | _ => false)
    && (match sites with
        | [] => true
        | [site] => site == "same-origin" || site == "none"
        | _ => false)

/-- Whether the body is within `limit` bytes. The server has already refused a body over its
own limit; a route that takes less says so here. -/
def bodyWithin (r : Request) (limit : Nat) : Bool :=
  r.body.size ≤ limit

end Request

/-- Whether the public origin `origin` (`scheme://host[:port]`, as `LANES_ORIGIN` sets it and
`App.publicOrigin` gives it) is served over HTTPS: the one test of it, for a cookie's `Secure` and
its name (`hostCookie`). A scheme is read in any case (RFC 3986, 3.1), so `HTTPS://` is secure. Use
it instead of `origin.startsWith "https:"`, which misses `HTTPS://`. -/
def Origin.isSecure (origin : String) : Bool :=
  (origin.take 8).toString.toLower == "https://"

/-- A cookie's name, with the `__Host-` prefix when the cookie is `Secure`: a browser then keeps
it only if it was set over HTTPS with `Path=/` and no `Domain`, so no subdomain and no page over
plain HTTP can set it in its place. Over plain HTTP, for a test, a browser would drop a cookie of
that name, so the prefix is left off. Use it instead of adding `__Host-` by hand; `secure` is
`Origin.isSecure` of the public origin. -/
def hostCookie (name : String) (secure : Bool) : String :=
  if secure then "__Host-" ++ name else name

namespace Response

/-- Adds the cookie if `Cookie.valid` holds of it, and leaves the response as it was if not. -/
def setCookie (r : Response) (c : Cookie) : Response :=
  if c.valid then r.withHeader "set-cookie" c.header else r

def clearCookie (r : Response) (c : Cookie) : Response :=
  r.setCookie c.expired

/-- For pages that show one user's records: no cache keeps them. -/
def noStore (r : Response) : Response :=
  r.withHeader "cache-control" "no-store"

/-- For pages with forms: no other site shows them in a frame, where a click on them could be
taken for one on its own page. -/
def noFraming (r : Response) : Response :=
  r.withHeader "content-security-policy" "frame-ancestors 'none'"

/-- Tell browsers not to MIME-sniff the body past its `Content-Type`. -/
def noSniff (r : Response) : Response :=
  r.withHeader "x-content-type-options" "nosniff"

/-- Keep cross-origin navigations from seeing full page URLs in `Referer`. -/
def sameOriginReferrer (r : Response) : Response :=
  r.withHeader "referrer-policy" "same-origin"

/-- Default browser security headers for HTML pages and fragments. -/
def secureHtml (r : Response) : Response :=
  r.noSniff.sameOriginReferrer.noFraming

end Response

end Lanes.Http
