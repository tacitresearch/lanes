# Routes

A `Http.Route α β` is one value that both matches requests and prints links: its method, a
path whose captures are an `α`, and query parameters read as a `β`. A link printed from a route
is matched by that route with the value it was printed from (`Http.Route.match?_link`), and two
different values print two different links (`Http.Route.link_injective`).

The API: [`Lanes.Web.Http.Route`](https://tacitresearch.github.io/lanes/Lanes/Web/Http/Route.html), and the requests a test makes
from routes, [`Lanes.Testing.Route`](https://tacitresearch.github.io/lanes/Lanes/Testing/Route.html).

## Paths

A path is written as its URL reads. `"posts" /> p` puts a fixed segment before `p`, `p </ "edit"`
puts one after it, and a fixed segment adds nothing to the captures:

```lean
def home : Route Unit := .get .root
def about : Route Unit := .get (.seg "about")
def post : Route Slug := .get ("posts" /> .slug)
def uploaded : Route Int64 := .post ("files" /> .int64 </ "uploaded")
```

A capture is `.slug` (a clean segment), `.nat`, or `.int64`, each in its one canonical spelling
(`7`, not `007`), so one resource has one URL.

## Several captures

`p </> q` is one path after another, its captures paired. `Path.map` names them, as `Query.map`
names query parameters: a structure built from its own fields, and the projections back. The
handler reads `r.captures.post`, a link takes `{ user := 7, post := 42 }`, and a link given the
pair `(7, 42)` does not compile:

```lean
structure PostAt where
  user : Int64
  post : Int64

def userPost : Route PostAt :=
  .get <| ("users" /> .int64 </> "posts" /> .int64).map
    (fun (user, post) => { user, post }) (fun r => (r.user, r.post))

#eval userPost.link { user := 7, post := 42 }  -- "/users/7/posts/42"
```

`Path.map` asks that `toB` and `fromB` be inverse, both ways. Reading back what a link printed gives
its value, and no capture is dropped, so a value has one URL
(`Http.Path.map_parse_eq_some`). For a structure built from its own fields both hold by `rfl`
and are discharged for you; a map that drops a capture does not compile.

What is not checked is which capture is which field. The binder `fun (user, post)` names the
captures in the order the URL has them, and the projections `(r.user, r.post)` must follow the
same order. Written `fun (post, user)` with `(r.post, r.user)`, both laws still hold by `rfl` and
the route reads the user's id as the post's. Two captures of different types cannot be swapped
there, since the structure would not build, but two captures of one type, such as two `Int64`
ids, are not protected. Once the route is right, a caller cannot swap them: a link and a handler
use the field names.

## A capture that refines

A capture of a refined type, such as an id that is never negative, is the capture narrowed by
its parse: `Path.refine of? val` reads a `β` where `of?` accepts the capture. A capture it refuses
matches no route, so the request is answered `404` as an unknown path is, and the handler takes
the refined value with no `none` arm (`examples/payments`):

```lean
abbrev OrderId := { i : Int64 // 0 ≤ i }

def orderStatus : Route OrderId Unit :=
  .get ("orders" /> Path.int64.refine OrderId.of? (·.val) OrderId.of?_val
    fun _ _ => OrderId.val_of?)
```

`of?` and `val` must agree both ways: `of? (val b) = some b`, so a link reads back as its value,
and `of? a = some b → val b = a`, so a value has one URL (`Http.Path.refine_parse_eq_some`).
`Path.map` is the case where every capture is a `β`; `Path.refine` is for a capture that may not
be one.

## Query parameters and mounting

`Route.get p q` (and the other method constructors, including `Route.catchAllGet p q`) takes an
optional `Query` argument for typed query parameters (`Query.optInt64 "after"`, `Query.both`,
`Query.map`). `Route.under segs r` moves a route under a sub-router's prefix and keeps its links
(`Http.Route.under_link`). `Route.catchAllGet p` captures every remaining segment.

A mounted CORS preflight needs `OPTIONS`, `Origin` and `Access-Control-Request-Method`.
Other requests skip the preflight path scan. The compiled shortcut gives the same answer as
checking the mounted endpoints in order (`Http.Router.subPreflight?_eq_fast`).

## Caching a response

A route says what a cache may keep of its answers with `RoutePolicy.cache`, a `Freshness`:
`.noStore`, `.privateFor maxAge_s` (the browser's cache only), or `.publicFor maxAge_s shared_s?`
(any cache, a CDN's too, for `shared_s` when given). Declare it on the endpoint's policy, or on a
sub-router's `defaultPolicy` for its routes that give no policy of their own: an endpoint's
`policy` replaces the default whole, and `Endpoint.static` gives its own, so static assets keep
their `Cache-Control` and ETag (`Static.Asset`):

```lean
def subRouter : Http.SubRouter Unit Empty Db.NoCmd where
  name := "site"
  defaultPolicy := some { cache := some (.publicFor 60 (some 600)) }
  endpoints := [.read "home" Routes.home .anon fun _ => return .html page]
```

The router writes `Cache-Control` from it (`Freshness.render`, in place of any the handler wrote),
in pure code that `Http.Loopback` and the server both run, after the sub-router's middleware:

- A `200` that a cache keeps gets the strong ETag of its body, on `GET` and `HEAD`; a request whose
  `If-None-Match` names it (as `W/` or not, in a list of quoted tags across one or more lines, or the whole value `*`) is answered `304` with the same
  headers and no body. A complete empty `200` gets the ETag of the empty body. A stream's head gets `Cache-Control`
  and no ETag, whatever body middleware gives it.
- A public answer is sent as private (`private, max-age` of the same age) from an endpoint that is
  not `.anon`, or to a request with a `Cookie` or `Authorization` header. An answer a cache keeps carries `Vary: Cookie, Authorization`, so a shared cache gives a public
  one only to a request with neither, and a browser does not reuse a private one after a log-out.
- An answer that sets a cookie, or is not a `200`, is sent `no-store`.

An endpoint policy replaces the group policy as a whole. To override freshness alone, name the
base policy, use `defaultPolicy := some base` on the group and
`(policy := some { base with cache := some .noStore })` on the endpoint. This retains the
body limit, CSRF check, flash settings and security headers. The route listing and receipt show
the mounted declaration. A value depending on runtime input can appear as “cache policy not read”.

A route that declares nothing (`cache := none`, the default) keeps the handler's own headers.
Shelf uses this distinction on its optional-auth home page. Only a signed-in page
includes personalized links and sets `no-store`. Its upload endpoint always declares
`no-store`, including missing and expired forms. Rookery declares `no-store` on
the browser group so that redirects, flash responses and errors inherit it. Static
assets retain their own policy and ETag.

Payments applies `RoutePolicy.api` to its anonymous JSON group. Its proof checks
that the group extracts no credentials and every mounted endpoint is anonymous
with that policy. Keep cookie-authenticated routes in a separate group with CSRF
checks enabled.
`Cache.mapResponse_safe` and `SubRouter.mountEndpoint_cacheSafe` prove the safety rules,
`Cache.answer_notModified` and `Cache.answer_full` the `304` and the full answer.

## Sharing a public read

For a fixed anonymous GET whose entire handler is one query and a request-independent
response, list its endpoint name in `Http.RouterOptions.publicSnapshots`, for example
`[{ endpoint := "sample", windowMs := 500 }]`. The mounted route supplies its literal path,
including the prefix. Worker-only replicas ignore these settings because they serve no application routes.
Web server startup rejects unknown or repeated names, captures, wildcard paths,
non-public policies, login-aware routes and CORS. A rename requires updating the opt-in.
Each site shares a successful response for one second from query start by default.
Set `Http.PublicSnapshot.windowMs` per endpoint to change this server reuse window.
Values are clamped to 1–5000 ms. Opt into longer windows only if the endpoint can
tolerate that delay. The same window applies to abandoned refreshes and waiters.
An overlapping request waits on its own core with its original gate deadline.
A failed or expired refresh can refuse waiters.
Expiry prevents reuse. Each site retains at most one entry per configured endpoint
and literal path, including expired entries until replacement or site shutdown.
Each cached response includes its headers and up to 1 MiB of body data.
The body limit excludes headers and references held by in-flight requests.

Use only for data that every caller can read. The endpoint declares a public freshness
(`cache := some (.publicFor 1)`, see above), and a 200 response of at most 1 MiB is shared
when its headers are only content-type and those the cache writes (cache-control, etag, vary)
and explicitly listed lowercase x- metadata headers. Never opt in if a handler, middleware or response
depends on the caller, headers, origin, tenant, or credentials. Cookies, authorization,
cache-control and if-none-match requests, bodies and query parameters bypass sharing.
The server window does not change client caching. The original response retains its
HTTP directive and all shared responses carry no-store: the one exception to the
`Cache-Control` a route declares, since a shared response is up to a window old.
The server still runs route and rate checks. The loopback model executes the original
query each time, so test freshness and coalescing on a live server.
