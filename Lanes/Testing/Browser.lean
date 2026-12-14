/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Testing.Html
public import Lanes.Web.Http.Route
public import Lanes.Lib.Time.Format

/-!
A browser a test scripts. It keeps the cookies a site sets as RFC 6265 says, by name, domain and
path, until they expire or the site clears them, a `Secure` one only over a secure channel, and
sends back those whose domain, path and channel fit the request. A cookie without `Path` is kept
for `/`, where a browser keeps it for the request's directory, and no `Domain` is refused for
being a public suffix. A form is sent encoded, with the `Origin` of the browser's site, as a
browser sends it. It runs no script, and follows up to `redirects` redirects within its site,
none by default: a test that reads the `Location` and decides leaves it at `0`.

The browser connects to `host` and `port` and is on the site of `origin`, whose host is the one
cookies are matched against. Its channel is secure when the origin is HTTPS or on a loopback host,
as browsers take them; a test of a site behind TLS says `secure := true`. A browser for the same
site after a restart is `b.at port`, which shares the cookies.
-/

@[expose] public section

namespace Lanes.Testing

open Lanes.Http Std Std.Async

/-- A cookie the browser keeps. -/
structure Browser.Cookie where
  name : String
  value : String
  path : String := "/"
  /-- The host that set it, or, when not `hostOnly`, the `Domain` it names. Empty is the
  browser's own site, as `Browser.keep` reads it. -/
  domain : String := ""
  hostOnly : Bool := true
  /-- Milliseconds since the epoch; `none` lasts as long as the browser. -/
  expires_ms : Option Nat := none
  secure : Bool := false
  deriving DecidableEq, Repr

def lowerAscii (s : String) : String := s.map fun c => if c.isUpper then c.toLower else c

/-- The host of an origin `scheme://host[:port]`, in lower case. -/
def siteOf (origin : String) : String :=
  let rest := match origin.splitOn "://" with
    | [_, rest] => rest.toList
    | _ => origin.toList
  let authority := rest.takeWhile (· != '/')
  lowerAscii (String.ofList (if authority.head? == some '[' then
    authority.takeWhile (· != ']') ++ [']'] else authority.takeWhile (· != ':')))

def isIpHost (host : String) : Bool :=
  host.startsWith "[" || host.all fun c => c.isDigit || c == '.'

/-- RFC 6265 §5.1.3: `host` is `domain` or a name under it, and not an IP address. -/
def domainMatch (host domain : String) : Bool :=
  host == domain || (host.endsWith ("." ++ domain) && !isIpHost host)

/-- Browsers take a loopback host as a secure channel (a potentially trustworthy origin). -/
def isLoopback (host : String) : Bool :=
  host == "localhost" || host.endsWith ".localhost" || host.startsWith "127." || host == "[::1]"

def secureOrigin (origin : String) : Bool :=
  Http.Origin.isSecure origin || isLoopback (siteOf origin)

structure Browser where
  host : String := "127.0.0.1"
  port : UInt16
  /-- The origin of the site, sent with a form. -/
  origin : String
  /-- Whether the site is reached over a secure channel, where `Secure` cookies are kept and
  sent. -/
  secure : Bool
  cookies : IO.Ref (List Browser.Cookie)
  timeout_ms : Nat := 15000
  /-- How many redirects within the site a request follows. -/
  redirects : Nat := 0
  /-- Milliseconds since the epoch, by which cookies expire. -/
  clock : IO Nat := Clock.wallMs

def Browser.new (port : UInt16) (origin : String := s!"http://127.0.0.1:{port}")
    (secure : Bool := secureOrigin origin) (redirects : Nat := 0) : IO Browser :=
  return { port, origin, secure, redirects, cookies := ← IO.mkRef [] }

/-- The same browser, for the site on another port: a server started again. -/
def Browser.at (b : Browser) (port : UInt16) : Browser := { b with port }

/-- The same browser, its cookies shared, on another site. -/
def Browser.on (b : Browser) (port : UInt16) (origin : String)
    (secure : Bool := secureOrigin origin) : Browser :=
  { b with port, origin, secure }

def Browser.site (b : Browser) : String := siteOf b.origin

/-- The value of attribute `key` among a `Set-Cookie` header's attributes, its name in any case. -/
def cookieAttr (attrs : List String) (key : String) : Option String :=
  attrs.findSome? fun p =>
    if (lowerAscii p).startsWith (lowerAscii key ++ "=") then some (p.drop (key.length + 1)).toString
    else none

/-- When a cookie with these attributes, set at `now_ms`, expires: `Max-Age` wins over `Expires`. -/
def expiry (attrs : List String) (now_ms : Nat) : Option Int :=
  let year := (Civil.DateTime.ofUnix (now_ms / 1000 : Nat)).date.year
  match (cookieAttr attrs "Max-Age").bind (·.toInt?) with
  | some s => some (now_ms + s * 1000)
  | none => ((cookieAttr attrs "Expires").bind (TimeFormat.parseHttpDate year)).map (·.toUnix * 1000)

/-- The cookie a `Set-Cookie` header from `host` sets at `now_ms`, over a channel `secure` or not,
and whether it expires at once, so that one the browser has is dropped. `none` when a browser
ignores it: no name, a `Domain` `host` is not under, `Secure` over a channel that is not, or a
`__Secure-` or `__Host-` name without what its prefix requires. -/
def Browser.Cookie.parse (host : String) (secure : Bool) (now_ms : Nat) (header : String) :
    Option (Browser.Cookie × Bool) := do
  let parts := (header.splitOn ";").map (·.trimAscii.toString)
  let first ← parts.head?
  let name := (first.takeWhile (· != '=')).toString
  if name.isEmpty || name.length == first.length then none
  let value := (first.drop (name.length + 1)).toString
  let attrs := parts.drop 1
  let isSecure := attrs.any (lowerAscii · == "secure")
  if isSecure && !secure then none
  let path := ((cookieAttr attrs "Path").filter (·.startsWith "/")).getD "/"
  let (domain, hostOnly) ← match (cookieAttr attrs "Domain").map
      fun d => lowerAscii (d.dropWhile (· == '.')).toString with
    | none | some "" => some (host, true)
    | some d => if domainMatch host d then some (d, false) else none
  if (name.startsWith "__Secure-" || name.startsWith "__Host-") && !isSecure then none
  if name.startsWith "__Host-" && (!hostOnly || path != "/") then none
  let expires := expiry attrs now_ms
  let cookie : Browser.Cookie :=
    { name, value, path, domain, hostOnly, expires_ms := expires.map Int.toNat, secure := isSecure }
  return (cookie, expires.any (· ≤ (now_ms : Int)))

/-- Whether a cookie of `path` goes with a request for `segments`. -/
def Browser.Cookie.covers (c : Browser.Cookie) (segments : List String) : Bool :=
  let target := "/" ++ "/".intercalate segments
  c.path == "/" || target == c.path || target.startsWith (c.path ++ "/")

def Browser.Cookie.live (c : Browser.Cookie) (now_ms : Nat) : Bool := c.expires_ms.all (now_ms < ·)

/-- Whether the cookie goes with a request for `segments` to `host` at `now_ms`, over a channel
`secure` or not. -/
def Browser.Cookie.goesTo (c : Browser.Cookie) (host : String) (secure : Bool) (now_ms : Nat)
    (segments : List String) : Bool :=
  (if c.hostOnly then c.domain == host else domainMatch host c.domain)
    && (secure || !c.secure) && c.live now_ms && c.covers segments

/-- The same cookie: one of that name, domain and path replaces it. -/
def Browser.Cookie.same (c d : Browser.Cookie) : Bool :=
  c.name == d.name && c.domain == d.domain && c.path == d.path

/-- The value of a cookie of that name the browser holds and that has not expired. -/
def Browser.cookie (b : Browser) (name : String) : IO (Option String) := do
  let now ← b.clock
  return ((← b.cookies.get).find? fun c => c.name == name && c.live now).map (·.value)

/-- Keeps a cookie as if the site had set it, replacing the same one; an empty `domain` is the
browser's site. -/
def Browser.keep (b : Browser) (c : Browser.Cookie) : IO Unit := do
  let c := if c.domain.isEmpty then { c with domain := b.site } else c
  b.cookies.modify fun cs => cs.filter (!·.same c) ++ [c]

def Browser.forget (b : Browser) (name : String) : IO Unit :=
  b.cookies.modify (·.filter (·.name != name))

def Browser.record (b : Browser) (r : Response) : IO Unit := do
  let now ← b.clock
  for (n, v) in r.headers do
    if n == "set-cookie" then
      if let some (c, cleared) := Browser.Cookie.parse b.site b.secure now v then
        if cleared then b.cookies.modify (·.filter (!·.same c))
        else b.keep c

/-- The method a redirect of `status` asks for after `method`, as browsers follow one: `303`
fetches, and `301` and `302` turn a `POST` into a `GET`; `none` when it is not a redirect. -/
def redirectMethod (status : Nat) (method : Method) : Option Method :=
  match status with
  | 303 => some .get
  | 301 | 302 => some (if method == .post then .get else method)
  | 307 | 308 => some method
  | _ => none

/-- Where `location`, the answer to a request for `target`, leads on the browser's site; `none`
when it leads elsewhere. -/
def Browser.next? (b : Browser) (target location : String) :
    Option (List String × List (String × String)) := do
  let url ← Url.resolveText (b.origin ++ target) location
  let url := String.ofList (url.toList.takeWhile (· != '#'))
  guard (url.startsWith (b.origin ++ "/"))
  match Request.target? (url.drop b.origin.length).toString.toList with
  | .ok next => some next
  | .error _ => none

def Browser.once (b : Browser) (method : Method) (path : List String)
    (form query headers : List (String × String)) : Async (Option Response) := do
  let now ← b.clock
  let sent := (← b.cookies.get).filter (·.goesTo b.site b.secure now path)
  let cookie := "; ".intercalate (sent.map fun c => s!"{c.name}={c.value}")
  let headers := headers ++ (if sent.isEmpty then [] else [("cookie", cookie)])
    ++ (if method == .get then []
        else [("content-type", "application/x-www-form-urlencoded"), ("origin", b.origin)])
  let body := if method == .get then .empty else (encodeForm form).toUTF8
  let r ← try
      (·.toOption) <$> Client.exchange
        { host := b.host, port := b.port, request := { method, path, query, headers, body } }
        { timeout_ms := b.timeout_ms }
    catch _ => pure none
  if let some r := r then b.record r
  return r

/-- `once`, then up to `hops` redirects within the site; a redirect to a `GET` drops the form. -/
def Browser.follow (b : Browser) (headers : List (String × String)) :
    Nat → Method → List String → List (String × String) → List (String × String) →
      Async (Option Response)
  | hops, method, path, form, query => do
    let r ← b.once method path form query headers
    match hops, r with
    | hops + 1, some resp =>
      match redirectMethod resp.status method, resp.headers.lookup "location" with
      | some next, some location =>
        match b.next? (Request.target { method, path, query }) location with
        | some (path, query) =>
          b.follow headers hops next path (if next == method then form else []) query
        | none => return r
      | _, _ => return r
    | _, _ => return r

/-- A request to the site, with the cookies that go with it, and the cookies its answer sets
kept; up to `redirects` redirects within the site followed. A form is sent encoded, from the
browser's origin, with any method but `GET`. -/
def Browser.call (b : Browser) (method : Method) (path : List String)
    (form : List (String × String) := []) (query : List (String × String) := [])
    (headers : List (String × String) := []) : Async (Option Response) :=
  b.follow headers b.redirects method path form query

def Browser.get (b : Browser) (path : List String) (query : List (String × String) := [])
    (headers : List (String × String) := []) : Async (Option Response) :=
  b.call .get path (query := query) (headers := headers)

def Browser.post (b : Browser) (path : List String) (form : List (String × String) := [])
    (headers : List (String × String) := []) : Async (Option Response) :=
  b.call .post path form (headers := headers)

/-- `call` of the route with path values `a` and query values `b`, with `form` unless its method is
`GET`: the request a link or a `<Form>` of the route makes. Use it instead of `Browser.call`,
`Browser.get` or `Browser.post` with a path written as strings. -/
def Browser.send {α β : Type} (b : Browser) (r : Route α β) (a : α) (q : β)
    (form : List (String × String) := []) (headers : List (String × String) := []) :
    Async (Option Response) :=
  b.call r.method (r.path.print a) form (r.query.print q) headers

/-- Submits the form of `page` that sends to `route` at `a` (`Html.Page.formFor?`), as a browser
does: with what the form holds (`Html.Element.formData`: its CSRF token and its method override
among it), each field of `fields` filled in over the form's fields of its name, so a test can
type a field in or forge the token. A `GET` form sends them as the query, in place of the
action's own, and the query `q` with it is not sent; any other form posts them to the route's
path and query `q`. `none` when the page has no such form, so a test of a form the page lost
fails. Use it instead of finding a form's path and its CSRF token in the page's text, or posting to
a path written as strings. -/
def Browser.submit {α β : Type} (b : Browser) (page : Option Response) (route : Route α β) (a : α)
    (q : β) (fields : List (String × String) := []) (headers : List (String × String) := []) :
    Async (Option Response) := do
  let some form := (Html.parse (text page)).bind (·.formFor? route a) | return none
  let sent := form.formData.filter (fun (name, _) => !fields.any (·.1 == name)) ++ fields
  if route.method == .get then
    b.call .get (route.path.print a) (query := sent) (headers := headers)
  else b.call .post (route.path.print a) sent (route.query.print q) headers

end Lanes.Testing
