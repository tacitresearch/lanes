/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lanes
import Lanes.Testing

/-! What a route declaring a `Freshness` (`RoutePolicy.cache`) answers, in `Http.Loopback` and on a
live server through the typed HTTP client: `Cache-Control` rendered from it, the ETag of a `200`
and the `304` a matching `If-None-Match` gets, the downgrade of a public answer to private, and
`no-store` on an answer that sets a cookie or is not a `200`, each at and one past its rule. -/

namespace LanesTests.Caching

open Lanes Lanes.Http

/-- Declared public: a browser for a minute, a CDN for ten. -/
def publicly : Freshness := .publicFor 60 (some 600)

/-- The policy of a route declaring `f`, with no browser headers, so its answers are its own. -/
def cached (f : Freshness) : Option RoutePolicy :=
  some { RoutePolicy.api with cache := some f }

/-- The routes: one for each rule. -/
def sub : SubRouter Unit Empty Db.NoCmd where
  name := "cache"
  endpoints := [
    -- Public, from an anonymous endpoint.
    .read "page" (.get (.seg "page")) .anon (fun _ => return Response.text "a page\n") (cached publicly),
    -- Public, from an endpoint that reads a credential when there is one.
    .read "mine" (.get (.seg "mine")) .optional (fun _ => return Response.text "mine\n") (cached publicly),
    -- Public, but the answer sets a cookie.
    .read "cookie" (.get (.seg "cookie")) .anon
      (fun _ => return (Response.text "a cookie\n").withHeader "set-cookie" "seen=1; Path=/")
      (cached publicly),
    -- Public, but the answer is a `404`.
    .read "gone" (.get (.seg "gone")) .anon (fun _ => return Response.text "gone\n" 404) (cached publicly),
    -- Public, with no body.
    .read "empty" (.get (.seg "empty")) .anon (fun _ => return Response.empty 200) (cached publicly),
    -- Private, over the handler's own `Cache-Control` and `ETag`.
    .read "private" (.get (.seg "private")) .anon
      (fun _ => return ((Response.text "private\n").withHeader "cache-control" "public, max-age=999")
        |>.withHeader "ETag" "\"handler\"")
      (cached (.privateFor 30)),
    -- Never stored.
    .read "never" (.get (.seg "never")) .anon (fun _ => return Response.text "never\n") (cached .noStore),
    -- Nothing declared: the handler's headers as they are.
    .read "plain" (.get (.seg "plain")) .anon
      (fun _ => return (Response.text "plain\n").withHeader "cache-control" "public, max-age=5")
      RoutePolicy.api,
    -- Declared on a write: `Cache-Control` and no ETag.
    .write "post" (.post (.seg "post")) .anon (fun _ => return Response.text "posted\n") (cached publicly) ]

/-- Streams declared public, under middleware that gives every answer a body: a stream's head is
still not validated, so it has no ETag and is never answered `304`. -/
def streams : SubRouter Unit Empty Db.NoCmd where
  name := "streams"
  prefixSegs := ["s"]
  middleware := fun _ r => { r with body := "middleware".toUTF8 }
  endpoints := [
    .read "chunks" (.get (.seg "chunks")) .anon
      (fun _ => return (RouteResult.stream 200 [] ["a".toUTF8, "b".toUTF8] :
        RouteResult Unit Empty Db.NoCmd))
      (cached publicly),
    .read "pulled" (.get (.seg "pulled")) .anon
      (fun _ => return (RouteResult.streamPull 200 [] (.ofList ["c".toUTF8]) :
        RouteResult Unit Empty Db.NoCmd))
      (cached publicly) ]

def router : Router Unit Empty Db.NoCmd := Router.of [sub.mount, streams.mount]

def get (path : String) (headers : List (String × String) := []) : Request :=
  { method := .get, path := [path], headers }

/-- `(status, Cache-Control, ETag, Vary, body)` of an answer, for the checks to compare. -/
def said (r : Response) : Nat × Option String × Option String × Option String × ByteArray :=
  (r.status, r.header? "cache-control", r.header? "etag", r.header? "vary", r.body)

/-- What the tests check of `send`, which answers a request the way the loopback or a live server
does. -/
def checks (label : String) (send : Request → IO Response) : IO (List (String × Bool)) := do
  let page ← send (get "page")
  let tag := Static.etagOf "a page\n".toUTF8
  let page304 ← send (get "page" [("if-none-match", tag)])
  let pageWeak ← send (get "page" [("if-none-match", "W/" ++ tag)])
  let pageAny ← send (get "page" [("if-none-match", "*")])
  let pageList ← send (get "page" [("if-none-match", "\"other\", " ++ tag)])
  let pageOther ← send (get "page" [("if-none-match", "\"other\"")])
  let pageQuotedComma ← send (get "page" [("if-none-match", "\"abc,*,def\"")])
  let pageQuotedTag ← send (get "page" [("if-none-match", "\"a,b\", " ++ tag)])
  let pageTwoLines ← send (get "page" [("if-none-match", "\"other\""), ("if-none-match", tag)])
  let pageStarInList ← send (get "page" [("if-none-match", "\"other\", *")])
  let pageHead ← send { get "page" [("if-none-match", tag)] with method := .head }
  let withCookie ← send (get "page" [("cookie", "theme=dark")])
  let withAuth ← send (get "page" [("authorization", "Bearer x")])
  let mine ← send (get "mine")
  let cookie ← send (get "cookie")
  let cookieTag ← send (get "cookie" [("if-none-match", Static.etagOf "a cookie\n".toUTF8)])
  let gone ← send (get "gone")
  let empty ← send (get "empty")
  let priv ← send (get "private")
  let priv304 ← send (get "private" [("if-none-match", Static.etagOf "private\n".toUTF8)])
  let never ← send (get "never")
  let never304 ← send (get "never" [("if-none-match", "*")])
  let plain ← send (get "plain")
  let post ← send { method := .post, path := ["post"], headers := [("if-none-match", "*")] }
  let middlewareTag := Static.etagOf "middleware".toUTF8
  let chunks ← send { method := .get, path := ["s", "chunks"], headers := [("if-none-match", middlewareTag)] }
  let pulled ← send { method := .get, path := ["s", "pulled"], headers := [("if-none-match", middlewareTag)] }
  let publicCC := some "public, max-age=60, s-maxage=600"
  let vary := some "Cookie, Authorization"
  return [
    (s!"{label}: a public 200 has its Cache-Control, Vary: Cookie, Authorization, and the ETag of its body",
      said page == (200, publicCC, some tag, vary, "a page\n".toUTF8)),
    (s!"{label}: its ETag in If-None-Match is answered 304 with no body and the same headers",
      said page304 == (304, publicCC, some tag, vary, .empty)),
    (s!"{label}: If-None-Match matches its ETag weakly (W/), by *, and in a list",
      pageWeak.status == 304 && pageAny.status == 304 && pageList.status == 304),
    (s!"{label}: another ETag in If-None-Match is answered the full page, with its ETag",
      said pageOther == said page),
    (s!"{label}: a comma or * inside a quoted entity tag is part of that tag, not a match",
      said pageQuotedComma == said page && said pageStarInList == said page),
    (s!"{label}: the ETag after a quoted tag with a comma in it is answered 304",
      pageQuotedTag.status == 304),
    (s!"{label}: the ETag on a second If-None-Match line is answered 304", pageTwoLines.status == 304),
    (s!"{label}: a HEAD with the ETag is answered 304",
      pageHead.status == 304 && pageHead.header? "etag" == some tag),
    (s!"{label}: a public answer to a request with a cookie is private, keeping max-age, varying by credential",
      said withCookie == (200, some "private, max-age=60", some tag, vary, "a page\n".toUTF8)),
    (s!"{label}: a public answer to a request with authorization is private",
      withAuth.header? "cache-control" == some "private, max-age=60"),
    (s!"{label}: a public answer of an endpoint that is not anonymous is private",
      mine.header? "cache-control" == some "private, max-age=60" && mine.header? "vary" == vary),
    (s!"{label}: an answer that sets a cookie is no-store, with no ETag, and its ETag is not answered 304",
      said cookie == (200, some "no-store", none, none, "a cookie\n".toUTF8)
        && cookie.header? "set-cookie" == some "seen=1; Path=/" && said cookieTag == said cookie),
    (s!"{label}: a 404 of a route declared public is no-store",
      said gone == (404, some "no-store", none, none, "gone\n".toUTF8)),
    (s!"{label}: a 200 with no body is public, with no ETag",
      empty.status == 200 && empty.header? "cache-control" == publicCC && (empty.header? "etag").isNone),
    (s!"{label}: a private freshness replaces the handler's Cache-Control and ETag",
      said priv == (200, some "private, max-age=30", some (Static.etagOf "private\n".toUTF8), vary,
        "private\n".toUTF8)
        && headerValues priv.headers "cache-control" == ["private, max-age=30"]
        && headerValues priv.headers "etag" == [Static.etagOf "private\n".toUTF8]
        && priv304.status == 304 && priv304.body.isEmpty),
    (s!"{label}: no-store has no ETag, and If-None-Match: * is answered in full",
      said never == (200, some "no-store", none, none, "never\n".toUTF8) && said never304 == said never),
    (s!"{label}: a route that declares nothing keeps the handler's Cache-Control and gets no ETag",
      said plain == (200, some "public, max-age=5", none, none, "plain\n".toUTF8)),
    (s!"{label}: a stream's head (.stream) is public, with no ETag and no 304, whatever body middleware gives it",
      chunks.status == 200 && chunks.header? "cache-control" == publicCC && (chunks.header? "etag").isNone
        && chunks.body == "ab".toUTF8),
    (s!"{label}: a pulled stream's head (.streamPull) is public, with no ETag and no 304",
      pulled.status == 200 && pulled.header? "cache-control" == publicCC && (pulled.header? "etag").isNone
        && pulled.body == "c".toUTF8),
    (s!"{label}: a POST declared public gets its Cache-Control and no ETag, and no 304",
      post.status == 200 && post.header? "cache-control" == publicCC && (post.header? "etag").isNone) ]

/-- The checks in `Http.Loopback`. -/
def tests : IO (List (String × Bool)) :=
  checks "cache loopback" fun req => return ((Loopback.ofUnit router).send req).2

/-- The checks on a live server, through the typed HTTP client. -/
def live : IO (List (String × Bool)) :=
  Db.Store.withUnit fun store => do
    let server ← Http.serve (Site.serve router store (fun c => nomatch c)) { port := 0, cores := 1 }
    try checks "cache live" (Client.fetch server.port ·)
    finally Lanes.block server.stop

end LanesTests.Caching
