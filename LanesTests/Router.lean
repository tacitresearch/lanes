/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lanes
import Lanes.Testing

/-!
Tests of the route-centric typed web layer (`Lanes/Web/Http/Router.lean`, `Lanes/Web/IO/Router.lean`),
flash cookies (`Flash.lean`), static assets (`Static.lean`), typed forms (`Form.lean`),
`Dispatch.prepare` single-execution (`#698`), and live SSR hydration (`live.js`).
-/

namespace LanesTests.Router

open Lanes Lanes.Db Lanes.Http Std.Async
open scoped Lanes.Html

lanes_data structure Note where
  id : Int64
  author : String
  body : String
  deriving DecidableEq, Repr, Hashable
  table notes key id

def schema : Schema := [notes.table]

inductive Req where
  | list
  | add (author body : String)
  deriving DecidableEq, Repr

inductive Ans where
  | listed (items : List Note)
  | added (note : Note)
  deriving DecidableEq, Repr

def listQuery : Query Ans := do
  return .listed (← notes.query.scan { table := notes.table, limit := 50 })

def handler : Handler Req Ans where
  ids := 1
  txnAt ctx
    | .list => listQuery.txn
    | .add author body => do
      let id := ctx.id 0
      let note : Note := { id, author, body }
      let _ ← notes.upsert note
      return .added note

def queries : Queries handler
  | .list => some ⟨listQuery, fun _ => rfl⟩
  | .add .. => none

def live : Req → Bool
  | .list => true
  | .add .. => false

def program : Program Req Ans :=
  { schema, handler, queries, live, liveTables := [notes.table.name] }

def testKeys : Auth.Keys := .of (.of "router-test-secret-key-0123456789".toUTF8)
def testOrigin : String := "http://router.test"
def flashCfg : Flash.Config := { secure := false }
def cssAsset : Static.Asset := Static.Asset.ofText ["static", "app.css"] "body{color:#111}"

namespace Routes
def home : Route Unit := .get .root
def itemsLive : Route Unit := .get ("items" /> .seg "live")
def create : Route Unit := .post (.seg "items")
def apiCreate : Route Unit := .post ("api" /> .seg "items")
def userPosts : Route Slug := .get ("u" /> .slug </ "posts")
def edgeAdd : Route Unit := .post (.seg "edge-add")
def flashGo : Route Unit := .post (.seg "flash-go")
end Routes

def sessionCookie (user : String) (at_s : Nat := 100) : String :=
  Auth.sign testKeys { name := "session" } (at_s + 3600) user

def authScheme : AuthScheme String where
  verify now_s req :=
    if let some tok := req.cookie? "sid" then
      (Auth.verify testKeys { name := "session" } now_s tok).map fun u => (u, u, true)
    else if let some auth := req.header? "authorization" then
      if auth == "Bearer bot-secret" then some ("bot", "bot", false) else none
    else none
  keys := some testKeys
  origin := some testOrigin
  flash := some flashCfg
  onUnauthenticated req := Response.redirectFor req Routes.home ()

def Page (title : String) (body : Html) : Html :=
  <html lang="en"><head><title>{title}</title></head><body>{body}</body></html>

def appRouter : Router String Req Ans where
  auth := authScheme
  endpoints := [
    .static [cssAsset],
    .liveQuery Routes.home (watchRoute := some Routes.itemsLive.link) fun () ctx =>
      .ok (.list, fun ans live =>
        match ans with
        | .listed ns =>
          let (tok, ver) := match live with
            | some (t, v) => (some t, some v)
            | none => (none, none)
          let content : Html :=
            <div>
              {match ctx.flash with | some f => <p class="flash">{f}</p> | none => Html.empty}
              <ul {Hx.liveRegion Routes.itemsLive () tok ver}>
                {ns.map fun n => <li id={s!"n-{n.id.toInt}"}>{n.author}": "{n.body}</li>}
              </ul>
            </div>
          Response.view ctx.request (Page "Home") content
        | .added _ => Response.text "unexpected" 500),
    .liveQuery Routes.itemsLive fun () _ =>
      .ok (.list, fun ans _ =>
        match ans with
        | .listed ns =>
          Response.html (Html.fragment (ns.map fun n => <li>{n.author}": "{n.body}</li>)).render
        | .added _ => Response.text "unexpected" 500),
    .liveQuery (.get (.seg "nonlive-fallback")) fun () _ =>
      .ok (.add "fb" "ok", fun ans live =>
        match ans with
        | .added n => Response.text s!"fb:{n.author}:{live.isSome}"
        | .listed _ => Response.text "unexpected" 500),
    .txnAuth Routes.create (policy := { maxBodyBytes := some 256 }) fun () ctx me =>
      let parse : Form.Parser String := do
        let body ← Form.required "body" "body is required"
        let _ ← Form.check "body" (body.length ≤ 40) "too long"
        return body
      match Form.run parse ctx.request with
      | .error data =>
        .error (Response.html (<p>{Form.fieldError data "body"}"|"{data.value "body"}</p>).render 422)
      | .ok body =>
        .ok (.add me.user body, fun
          | .added n =>
            let resp := Response.redirectFor ctx.request Routes.home ()
            Flash.set testKeys flashCfg ctx.arrived_s s!"Added #{n.id.toInt}" resp
          | .listed _ => Response.text "unexpected" 500),
    .txnAuth Routes.apiCreate (policy := RoutePolicy.api .required) fun () ctx me =>
      match ctx.request.text? with
      | some body =>
        .ok (.add me.user body, fun
          | .added n => Response.json s!"\{\"id\":{n.id.toInt},\"author\":\"{n.author}\"}" 201
          | .listed _ => Response.text "unexpected" 500)
      | none => .error (Response.text "bad utf8" 400),
    .pure Routes.userPosts fun slug _ => Response.text s!"posts:{slug.text}",
    .pure Routes.flashGo (policy := { csrf := false }) fun () ctx =>
      Flash.set testKeys flashCfg ctx.arrived_s "Saved!" (Response.redirectFor ctx.request Routes.home ())
  ]

def bodyText (r : Response) : String := (String.fromUTF8? r.body).getD ""

def tests : List (String × Bool) :=
  let lb0 := RouterLoopback.start appRouter handler (Db.empty schema) (now_ms := 200_000)
  let cookieHdr := [("cookie", s!"sid={sessionCookie "ada" 100}"), ("origin", testOrigin)]
  let csrf := Auth.formToken testKeys "ada"
  let (lb1, homeRes) := lb0.get Routes.home ()
  let (_, unauthRes) := lb1.postForm Routes.create () [("body", "hi")]
  let (_, unauthHtmx) := lb1.postForm Routes.create () [("body", "hi")] [("hx-request", "true")]
  let (_, noCsrfRes) := lb1.postForm Routes.create () [("body", "hi")] cookieHdr
  let (_, badOriginRes) := lb1.postForm Routes.create () [("body", "hi"), ("csrf", csrf)]
    [("cookie", s!"sid={sessionCookie "ada" 100}"), ("origin", "http://evil.test")]
  let (_, tooBigRes) := lb1.postForm Routes.create () [("body", String.ofList (List.replicate 300 'a')), ("csrf", csrf)] cookieHdr
  let (_, badFormRes) := lb1.postForm Routes.create () [("body", "   "), ("csrf", csrf)] cookieHdr
  let (lb2, okCreate) := lb1.postForm Routes.create () [("body", "hello"), ("csrf", csrf)] cookieHdr
  let (_, homeAfter) := lb2.get Routes.home ()
  let (_, fragAfter) := lb2.get Routes.home () [("hx-request", "true")]
  let (lb3, apiRes) := lb2.send {
    method := .post, path := ["api", "items"]
    headers := [("authorization", "Bearer bot-secret")], body := "from-bot".toUTF8 }
  let (_, css1) := lb3.send { method := .get, path := ["static", "app.css"] }
  let (_, css304) := lb3.send {
    method := .get, path := ["static", "app.css"]
    headers := [("if-none-match", cssAsset.etag)] }
  let (_, cssPost) := lb3.send { method := .post, path := ["static", "app.css"] }
  let slug : Slug := ⟨"ada", by decide⟩
  let (_, suffixRes) := lb3.get Routes.userPosts slug
  let (_, flashSet) := lb3.send { method := .post, path := ["flash-go"] }
  let flashCookieVal :=
    match flashSet.header? "set-cookie" with
    | some hdr => (((hdr.splitOn ";").headD "").drop ((Flash.cookieName flashCfg).length + 1)).toString
    | none => ""
  let (_, withFlash) := lb3.get Routes.home () [("cookie", s!"{Flash.cookieName flashCfg}={flashCookieVal}")]
  let (_, expiredFlash) := (lb3.atTime 900_000).get Routes.home ()
    [("cookie", s!"{Flash.cookieName flashCfg}={flashCookieVal}")]
  let (_, cssWithFlash) := lb3.send {
    method := .get, path := ["static", "app.css"]
    headers := [("cookie", s!"{Flash.cookieName flashCfg}={flashCookieVal}")] }
  let (_, resetFlash) := lb3.send {
    method := .post, path := ["flash-go"]
    headers := [("cookie", s!"{Flash.cookieName flashCfg}={flashCookieVal}")] }
  let (_, apiWithFlash) := lb3.send {
    method := .post, path := ["api", "items"]
    headers := [("authorization", "Bearer bot-secret"),
      ("cookie", s!"{Flash.cookieName flashCfg}={flashCookieVal}")]
    body := "keep-flash".toUTF8 }
  let (_, upperCsrfRes) := lb1.postForm Routes.create () [("body", "via-hdr")]
    [("cookie", s!"sid={sessionCookie "ada" 100}"), ("origin", testOrigin), ("X-Csrf-Token", csrf)]
  let noOriginRouter : Router String Req Ans := { appRouter with auth := { authScheme with origin := none } }
  let (_, noOriginRes) := (RouterLoopback.start noOriginRouter handler (Db.empty schema) (now_ms := 200_000)).postForm
    Routes.create () [("body", "hi"), ("csrf", csrf)] cookieHdr
  let noKeysRouter : Router String Req Ans := { appRouter with auth := { authScheme with keys := none } }
  let (_, noKeysRes) := (RouterLoopback.start noKeysRouter handler (Db.empty schema) (now_ms := 200_000)).postForm
    Routes.create () [("body", "hi"), ("csrf", csrf)] cookieHdr
  let formHtml := Form.form Routes.create () (csrf := some "tok123") (htmx := true)
    (children := [<button>"Go"</button>])
  let corsAllowCfg : Cors.Config := {
    origins := .allowList ["https://app.example"] (credentials := true)
    allowMethods := [.get, .post]
    allowHeaders := ["content-type", "authorization"]
    exposeHeaders := ["x-request-id"]
    maxAge_s := some 600 }
  let corsRouter : Router String Req Ans := { appRouter with cors := some corsAllowCfg }
  let lbCors := RouterLoopback.start corsRouter handler (Db.empty schema) (now_ms := 200_000)
  let (_, preOk) := lbCors.send {
    method := .options, path := ["api", "items"]
    headers := [("origin", "https://app.example"), ("access-control-request-method", "POST"),
      ("access-control-request-headers", "Authorization, Content-Type")] }
  let (_, preBadOrigin) := lbCors.send {
    method := .options, path := ["api", "items"]
    headers := [("origin", "https://evil.example"), ("access-control-request-method", "POST")] }
  let (_, preBadMethod) := lbCors.send {
    method := .options, path := ["api", "items"]
    headers := [("origin", "https://app.example"), ("access-control-request-method", "DELETE")] }
  let (_, preBadHdr) := lbCors.send {
    method := .options, path := ["api", "items"]
    headers := [("origin", "https://app.example"), ("access-control-request-method", "POST"),
      ("access-control-request-headers", "X-Evil")] }
  let (_, corsApiOk) := lbCors.send {
    method := .post, path := ["api", "items"]
    headers := [("origin", "https://app.example"), ("authorization", "Bearer bot-secret")]
    body := "cors-ok".toUTF8 }
  let (_, corsApiDisallowed) := lbCors.send {
    method := .post, path := ["api", "items"]
    headers := [("origin", "https://evil.example"), ("authorization", "Bearer bot-secret")]
    body := "cors-no".toUTF8 }
  let corsAnyRouter : Router String Req Ans := { appRouter with cors := some { origins := .any } }
  let (_, corsAnyRes) := (RouterLoopback.start corsAnyRouter handler (Db.empty schema) (now_ms := 200_000)).send {
    method := .get, path := [], headers := [("origin", "https://any.example")] }
  let (_, corsDupOrigin) := lbCors.send {
    method := .post, path := ["api", "items"]
    headers := [("origin", "https://app.example"), ("origin", "https://evil.example"),
      ("authorization", "Bearer bot-secret")]
    body := "dup-origin".toUTF8 }
  let (_, preDupOrigin) := lbCors.send {
    method := .options, path := ["api", "items"]
    headers := [("origin", "https://app.example"), ("origin", "https://evil.example"),
      ("access-control-request-method", "POST")] }
  let (_, noOriginHdrRes) := lb1.postForm Routes.create () [("body", "hi"), ("csrf", csrf)]
    [("cookie", s!"sid={sessionCookie "ada" 100}")]
  let anonCfg : AnonCsrf.Config := { cookie := "csrf", ttl_s := 600, secure := false }
  let loginRoute : Route Unit := .post (.seg "login")
  let anonRouter : Router String Req Ans := {
    auth := { authScheme with anonCsrf := some anonCfg }
    endpoints := [.pure loginRoute (fun () _ => Response.text "logged in" 200)] }
  let lbAnon := RouterLoopback.start anonRouter handler (Db.empty schema) (now_ms := 200_000)
  let (anonTok, anonSetResp) := AnonCsrf.issue testKeys anonCfg 200 "nonce-xyz" (Response.text "form" 200)
  let anonCookieVal := match anonSetResp.header? "set-cookie" with
    | some hdr => (((hdr.splitOn ";").headD "").drop ((AnonCsrf.cookieName anonCfg).length + 1)).toString
    | none => ""
  let (_, anonNoOrigin) := lbAnon.postForm loginRoute () [("csrf", anonTok)]
    [("cookie", s!"{AnonCsrf.cookieName anonCfg}={anonCookieVal}")]
  let (_, anonNoCookie) := lbAnon.postForm loginRoute () [("csrf", anonTok)] [("origin", testOrigin)]
  let (_, anonBadTok) := lbAnon.postForm loginRoute () [("csrf", "wrong")]
    [("origin", testOrigin), ("cookie", s!"{AnonCsrf.cookieName anonCfg}={anonCookieVal}")]
  let (_, anonOk) := lbAnon.postForm loginRoute () [("csrf", anonTok)]
    [("origin", testOrigin), ("cookie", s!"{AnonCsrf.cookieName anonCfg}={anonCookieVal}")]
  let (_, anonExpired) := (lbAnon.atTime 900_000).postForm loginRoute () [("csrf", anonTok)]
    [("origin", testOrigin), ("cookie", s!"{AnonCsrf.cookieName anonCfg}={anonCookieVal}")]
  let (_, bearerMixedCsrf) := lb1.postForm Routes.create () [("body", "via-bearer")]
    [("authorization", "Bearer bot-secret"), ("origin", "https://other.example")]
  let goodTp := "00-4bf92f3577b34da6a3ce929d0e0e4736-00f067aa0ba902b7-01"
  let ctxWithTrace : Http.Ctx String := {
    request := { method := .get, path := []
                 headers := [("x-request-id", "req-42"), ("traceparent", goodTp)] }
    arrived_ms := 0, auth := none }
  let ctxBadTrace : Http.Ctx String := {
    request := { method := .get, path := []
                 headers := [("x-request-id", "bad space"), ("traceparent", "ff-4bf92f3577b34da6a3ce929d0e0e4736-00f067aa0ba902b7-01")] }
    arrived_ms := 0, auth := none }
  [ ("router: full-SSR home page has doctype, Vary: HX-Request, and default security headers",
      homeRes.status == 200
        && (bodyText homeRes).startsWith "<!DOCTYPE html>"
        && homeRes.header? "vary" == some "HX-Request"
        && homeRes.header? "x-content-type-options" == some "nosniff"
        && homeRes.header? "referrer-policy" == some "same-origin"
        && homeRes.header? "content-security-policy" == some "frame-ancestors 'none'"),
    ("router: unauthenticated request to auth route is redirected (303 or HX-Redirect) without touching DB",
      unauthRes.status == 303 && unauthRes.header? "location" == some "/"
        && unauthHtmx.status == 200 && unauthHtmx.header? "hx-redirect" == some "/"
        && (lb1.db.rows notes.table.name).isEmpty),
    ("router: mutating browser route refuses missing CSRF token, cross-origin, and missing Origin/Sec-Fetch-Site with 403",
      noCsrfRes.status == 403 && badOriginRes.status == 403 && noOriginHdrRes.status == 403),
    ("router: pre-login AnonCsrf enforces signed cookie + form token + sameOrigin and rejects expired tokens",
      anonNoOrigin.status == 403 && anonNoCookie.status == 403 && anonBadTok.status == 403
        && anonOk.status == 200 && anonExpired.status == 403),
    ("router: CSRF fails closed when origin or keys are unset, matches header case-insensitively, and allows cross-origin Bearer",
      noOriginRes.status == 403 && noKeysRes.status == 403 && upperCsrfRes.status == 303
        && bearerMixedCsrf.status == 303),
    ("router: per-route maxBodyBytes refuses oversized body with 413 before handler runs",
      tooBigRes.status == 413),
    ("router: Form.run collects field errors and preserves submitted values",
      badFormRes.status == 422 && (bodyText badFormRes).contains "body is required"),
    ("router: valid cookie + CSRF commits to DB, sets flash cookie, and Response.view negotiates htmx fragments",
      okCreate.status == 303 && (okCreate.header? "set-cookie").isSome
        && (bodyText homeAfter).contains "ada: hello"
        && (bodyText homeAfter).startsWith "<!DOCTYPE html>"
        && (bodyText fragAfter).contains "ada: hello"
        && !(bodyText fragAfter).startsWith "<!DOCTYPE html>"
        && fragAfter.header? "vary" == some "HX-Request"),
    ("router: Bearer API route skips cookie CSRF and omits HTML security headers",
      apiRes.status == 201 && (bodyText apiRes).contains "\"author\":\"bot\""
        && (apiRes.header? "content-security-policy").isNone),
    ("router: static asset returns ETag and 304 on If-None-Match, ignores POST, and never sets cookies",
      css1.status == 200 && css1.header? "etag" == some cssAsset.etag
        && css1.header? "content-type" == some "text/css; charset=utf-8"
        && css1.header? "x-content-type-options" == some "nosniff"
        && css304.status == 304 && css304.body.isEmpty
        && cssPost.status == 404
        && (cssWithFlash.header? "set-cookie").isNone),
    ("router: Path.post (</) suffix combinator matches and links cleanly",
      Routes.userPosts.link slug == "/u/ada/posts"
        && suffixRes.status == 200 && bodyText suffixRes == "posts:ada"),
    ("router: encrypted flash cookie round-trips, clears only on 2xx HTML without new flash, and expires",
      flashSet.status == 303 && !flashCookieVal.contains "Saved!"
        && (bodyText withFlash).contains "Saved!"
        && (withFlash.header? "set-cookie").any (·.contains "Max-Age=0")
        && !(bodyText expiredFlash).contains "Saved!"
        && (resetFlash.headers.filter fun (k, v) => k.toLower == "set-cookie" && v.contains "Max-Age=0").isEmpty
        && (apiWithFlash.header? "set-cookie").isNone),
    ("router cors: preflight allows listed origin/method/headers with 204 and refuses unlisted or duplicate Origin with 403",
      preOk.status == 204
        && preOk.header? "access-control-allow-origin" == some "https://app.example"
        && preOk.header? "access-control-allow-credentials" == some "true"
        && preOk.header? "access-control-allow-methods" == some "GET, POST"
        && preOk.header? "access-control-max-age" == some "600"
        && preOk.header? "vary" == some "Origin"
        && preBadOrigin.status == 403 && (preBadOrigin.header? "access-control-allow-origin").isNone
        && preBadOrigin.header? "vary" == some "Origin"
        && preDupOrigin.status == 403 && (preDupOrigin.header? "access-control-allow-origin").isNone
        && preBadMethod.status == 403 && (preBadMethod.header? "access-control-allow-origin").isNone
        && preBadHdr.status == 403 && (preBadHdr.header? "access-control-allow-origin").isNone),
    ("router cors: actual responses attach allow-list/credentials/expose/Vary, keep Vary: Origin on disallowed/duplicate origins, and wildcard omits credentials",
      corsApiOk.status == 201
        && corsApiOk.header? "access-control-allow-origin" == some "https://app.example"
        && corsApiOk.header? "access-control-allow-credentials" == some "true"
        && corsApiOk.header? "access-control-expose-headers" == some "x-request-id"
        && corsApiOk.header? "vary" == some "Origin"
        && (corsApiDisallowed.header? "access-control-allow-origin").isNone
        && corsApiDisallowed.header? "vary" == some "Origin"
        && (corsDupOrigin.header? "access-control-allow-origin").isNone
        && corsDupOrigin.header? "vary" == some "Origin"
        && corsAnyRes.header? "access-control-allow-origin" == some "*"
        && (corsAnyRes.header? "access-control-allow-credentials").isNone),
    ("router ctx: requestId? and traceparent? return validated values and reject malformed headers",
      ctxWithTrace.requestId? == some "req-42" && ctxWithTrace.traceparent? == some goodTp
        && ctxBadTrace.requestId? == none && ctxBadTrace.traceparent? == none),
    ("form: Form.form renders typed htmx action and hidden CSRF field",
      formHtml.render == "<form hx-post=\"/items\"><input type=\"hidden\" name=\"csrf\" value=\"tok123\"><button>Go</button></form>"),
    ("form: Form.form supports custom csrfField and non-GET/POST methods for htmx and plain HTML",
      let delRoute : Route Nat := .delete ("items" /> .nat)
      let getRoute : Route Unit := .get (.seg "search")
      let delHtmx := Form.form delRoute 7 (csrf := some "t1") (htmx := true) (csrfField := "_csrf")
      let delPlain := Form.form delRoute 7 (csrf := some "t2") (htmx := false) (csrfField := "_csrf")
      let getPlain := Form.form getRoute () (htmx := false)
      delHtmx.render == "<form hx-delete=\"/items/7\"><input type=\"hidden\" name=\"_csrf\" value=\"t1\"></form>"
        && delPlain.render == "<form method=\"post\" action=\"/items/7\"><input type=\"hidden\" name=\"_csrf\" value=\"t2\"><input type=\"hidden\" name=\"_method\" value=\"DELETE\"></form>"
        && getPlain.render == "<form method=\"get\" action=\"/search\"></form>"),
    ("form: Form.int64 accepts Int64 bounds and rejects overflow/underflow without wraparound",
      let run (v : String) := Form.runData (Form.int64 "n") (Form.Data.ofFields [("n", v)])
      (run "9223372036854775807").toOption == some Int64.maxValue
        && (run "-9223372036854775808").toOption == some Int64.minValue
        && (run "0").toOption == some 0
        && (run "9223372036854775808" matches .error _)
        && (run "-9223372036854775809" matches .error _)
        && (run "18446744073709551617" matches .error _)
        && (run "-18446744073709551617" matches .error _)),
    ("form: Form.requiredRaw preserves surrounding spaces for passwords while rejecting empty/missing",
      let run (fs : List (String × String)) := Form.runData (Form.requiredRaw "pw") (Form.Data.ofFields fs)
      (run [("pw", "  s3cr3t  ")]).toOption == some "  s3cr3t  "
        && (run [("pw", " ")]).toOption == some " "
        && (run [("pw", "")] matches .error _)
        && (run [] matches .error _)),
    ("compose: Program.combine + Handler.sum + Queries.sum + Router.mount run end-to-end through RouterLoopback",
      let pLeft : Db.Program Unit Int64 := {
        schema := [notes.table]
        handler := { ids := 1, txnAt := fun c () => pure (c.id 0) }
        kind := fun () => "left"
        liveTables := ["notes"] }
      let pRight : Db.Program Unit Nat := {
        schema := [notes.table]
        handler := { ids := 2, txnAt := fun _ () => (Db.Query.pure 7).txn }
        queries := fun () => some ⟨Db.Query.pure 7, fun _ => rfl⟩
        kind := fun () => "right"
        live := fun () => true
        liveTables := ["notes", "other"]
        ordered := fun () => true }
      let combined := pLeft.combine pRight
      let rPing : Route Unit := .get (.seg "ping")
      let rPrefixed := rPing.pre "v1"
      let leftEp : Endpoint String Unit Int64 :=
        Endpoint.txn (.post (.seg "id")) (fun () _ => .ok ((), fun n => Response.text s!"L:{n}" 200))
          RoutePolicy.api
      let rightEp : Endpoint String Unit Nat :=
        Endpoint.queryAuth rPing (fun () _ me => .ok ((), fun n => Response.text s!"R:{me.user}:{n}" 200))
          RoutePolicy.api
      let baseRouter : Router String (Unit ⊕ Unit) (Int64 ⊕ Nat) := { auth := authScheme, endpoints := [] }
      let mounted := baseRouter
        |>.mount ["a"] [leftEp.mapLeft]
        |>.mount ["b", "v1"] [rightEp.mapRight]
        |>.mount ["assets"] [Endpoint.static [cssAsset]]
      let lb0 := RouterLoopback.program mounted combined (now_ms := 1000)
      let (lb1, resLeft) := lb0.send { method := .post, path := ["a", "id"] }
      let (lb2, resUnauth) := lb1.send { method := .get, path := ["b", "v1", "ping"] }
      let (lb3, resAuth) := lb2.send {
        method := .get, path := ["b", "v1", "ping"]
        headers := [("authorization", "Bearer bot-secret")] }
      let (_, resAsset) := lb3.send { method := .get, path := ["assets", "static", "app.css"] }
      combined.schema.length == 1
        && combined.handler.ids == 2
        && (combined.queries (.inl ())).isNone
        && (combined.queries (.inr ())).isSome
        && combined.kind (.inl ()) == "left" && combined.kind (.inr ()) == "right"
        && !combined.live (.inl ()) && combined.live (.inr ())
        && combined.liveTables == ["notes", "other"]
        && !combined.ordered (.inl ()) && combined.ordered (.inr ())
        && rPrefixed.link () == "/v1/ping"
        && (rPrefixed.match? { method := .get, path := ["v1", "ping"] }).isSome
        && resLeft.status == 200 && (bodyText resLeft).startsWith "L:"
        && resUnauth.status == 303
        && resAuth.status == 200 && bodyText resAuth == "R:bot:7"
        && resAsset.status == 200 && bodyText resAsset == "body{color:#111}") ]

def liveTests : IO (List (String × Bool)) := Lanes.block do
  let mem ← Db.Memory.Database.new (begin := some ⟨0, by decide⟩)
  let .ok started ← Http.start mem program
    | return [("router live: store starts", false)]
  let edgeHits ← IO.mkRef 0
  let edgeRoute : EdgeRoute String Req Ans :=
    EdgeRoute.txn Routes.edgeAdd (policy := { csrf := false })
      (edge := fun () _ => do
        edgeHits.modify (· + 1)
        return .ok "computed-off-loop")
      (handle := fun () _ tag =>
        .ok (.add "edge" tag, fun
          | .added n => Response.text s!"edge:{n.author}:{n.body}" 201
          | .listed _ => Response.text "unexpected" 500))
  let secretRoute : EdgeRoute String Req Ans :=
    EdgeRoute.ioAuth (.get (.seg "edge-secret")) (fun () _ _ => pure (Response.text "secret"))
  let server ← Http.serve
    (App.router started appRouter [edgeRoute, secretRoute] { live := { keys := [testKeys.current] } })
    { port := 0, cores := 1
      arrives := fun r => r.path == ["custom-arrive"]
      arrive := some fun r =>
        if r.path == ["custom-arrive"] then pure (.error (Response.text "custom-ok"))
        else pure (.ok r) }
  let port := server.port
  let homeResp ← Client.fetch port { method := .get, path := [] }
  let homeBody := bodyText homeResp
  let homeToken := (homeResp.header? Live.tokenHeader).getD ""
  let homeLive := !homeToken.isEmpty
    && (homeResp.header? "lanes-version").isSome
    && homeBody.contains "data-lanes-live=\"/items/live\""
    && homeBody.contains "data-lanes-token=\""
    && homeBody.contains "data-lanes-version=\""
  let fragResp ← Client.fetch port {
    method := .get, path := ["items", "live"]
    headers := [(Live.watchingHeader, homeToken)] }
  let noRewatch := fragResp.status == 200 && fragResp.header? "lanes-rewatch" == some "0"
  let scriptResp ← Client.fetch port { method := .get, path := Live.scriptPath }
  let scriptBody := bodyText scriptResp
  let scriptOk := scriptResp.status == 200
    && scriptBody.contains "morphHtml" && scriptBody.contains "htmx.process"
    && scriptBody.contains "lanesToken"
  let edgeResp ← Client.fetch port { method := .post, path := ["edge-add"] }
  let edgeBody := bodyText edgeResp
  let hitsAfterEdge ← edgeHits.get
  let customArriveResp ← Client.fetch port { method := .get, path := ["custom-arrive"] }
  let nonLiveResp ← Client.fetch port { method := .get, path := ["nonlive-fallback"] }
  let secretResp ← Client.fetch port { method := .get, path := ["edge-secret"] }
  let cssResp ← Client.fetch port { method := .get, path := ["static", "app.css"] }
  let css304 ← Client.fetch port {
    method := .get, path := ["static", "app.css"]
    headers := [("if-none-match", cssAsset.etag)] }
  server.stop
  -- Regression test for #698: Dispatch.prepare runs exactly once per request on core loops.
  let prepDispatch : Cores.Dispatch Empty := {
    prepare := fun r => { r with headers := ("x-prep", "1") :: r.headers }
    decode := fun _ r =>
      let count := (r.headers.filter (·.1 == "x-prep")).length
      .error (Response.text s!"prep={count}") }
  let prepServer ← Http.serve {
    run := fun cfg => serveDispatch prepDispatch (fun _ => return fun _ => return {
      forward := fun e => Empty.elim e
      ready := fun _ _ => pure ()
      turn := pure false
      tick := pure ()
      wakeAt := pure none
      stop := pure () }) cfg
  } { port := 0, cores := 1 }
  let prepResp ← Client.fetch prepServer.port { method := .get, path := [] }
  let prepBody := bodyText prepResp
  prepServer.stop
  let oauthTests ← if ← Testing.OAuth.hasOpenssl then do
      let provider ← Testing.OAuth.Fake.start
      try
        let signIn ← OAuth.SignIn.start {
          providers := [(provider.oidc "id", provider.client testOrigin "id")]
          key := some (Hmac.Key.of "shared-oauth-cluster-key".toUTF8)
          secure := false, http := { timeout_ms := 5000 } }
        let oauthEdges := signIn.routes fun id _ =>
          .ok (.add id.subject (id.email.getD "none"), fun
            | .added n => Response.text s!"oauth:{n.author}:{n.body}" 200
            | .listed _ => Response.text "unexpected" 500)
        let oServer ← Http.serve
          (App.router started appRouter oauthEdges { live := { keys := [testKeys.current] } })
          { port := 0, cores := 1 }
        let b ← Testing.Browser.new oServer.port testOrigin
        let res ← Testing.OAuth.signIn b provider "id" { subject := "sub-42", email := some "ada@test" }
        oServer.stop
        pure [("router live: OAuth.SignIn.routes delivers typed Identity into txn and clears sign-in cookie",
          Testing.status res == 200 && Testing.text res == "oauth:sub-42:ada@test"
            && (res.bind (·.header? "set-cookie")).any (fun c => c.contains "lanes-sign-in=" && c.contains "Max-Age=0"))]
      finally provider.stop
    else Lanes.Testing.skip "router live: OAuth.SignIn.routes" .openssl
  let corsLiveRouter : Router String Req Ans := {
    appRouter with
    cors := some {
      origins := .allowList ["https://app.example"] (credentials := true)
      allowMethods := [.get, .post]
      allowHeaders := ["content-type", "authorization"] }
  }
  let corsServer ← Http.serve
    (App.router started corsLiveRouter [edgeRoute, secretRoute] { live := { keys := [testKeys.current] } })
    { port := 0, cores := 1 }
  let cPort := corsServer.port
  let livePreOk ← Client.fetch cPort {
    method := .options, path := ["api", "items"]
    headers := [("origin", "https://app.example"), ("access-control-request-method", "POST")] }
  let livePreBad ← Client.fetch cPort {
    method := .options, path := ["api", "items"]
    headers := [("origin", "https://evil.example"), ("access-control-request-method", "POST")] }
  let liveCors404 ← Client.fetch cPort {
    method := .get, path := ["no-such-route"]
    headers := [("origin", "https://app.example")] }
  let liveCorsStatic ← Client.fetch cPort {
    method := .get, path := ["static", "app.css"]
    headers := [("origin", "https://app.example")] }
  let liveCorsEdge ← Client.fetch cPort {
    method := .post, path := ["edge-add"]
    headers := [("origin", "https://app.example")] }
  let liveCorsEdgeDeny ← Client.fetch cPort {
    method := .get, path := ["edge-secret"]
    headers := [("origin", "https://app.example")] }
  corsServer.stop
  return [
    ("router live: full-SSR liveQuery returns hydrated HTML with live token/version headers and attrs",
      homeResp.status == 200 && homeLive),
    ("router live: SSR watchRoute matches fragment URL and avoids rewatch (lanes-rewatch: 0)",
      noRewatch),
    ("router live: /_lanes/live.js serves morphing, htmx.process, and SSR hydration",
      scriptOk),
    ("router live: per-route EdgeRoute runs off-loop only for matching route and chains with caller arrive",
      edgeResp.status == 201 && edgeBody == "edge:edge:computed-off-loop"
        && hitsAfterEdge == 1 && customArriveResp.status == 200 && bodyText customArriveResp == "custom-ok"),
    ("router live: non-live query on liveQuery endpoint falls back cleanly without failing watch",
      nonLiveResp.status == 200 && bodyText nonLiveResp == "fb:fb:false"),
    ("router live: EdgeRoute enforces auth policy via onUnauthenticated redirect",
      secretResp.status == 303 && secretResp.header? "location" == some "/"),
    ("router live: static asset serves 200 and 304 over live HTTP",
      cssResp.status == 200 && css304.status == 304),
    ("router live: CORS preflight (204/403) and CORS headers on 404, static, and EdgeRoute work on live server",
      livePreOk.status == 204
        && livePreOk.header? "access-control-allow-origin" == some "https://app.example"
        && livePreBad.status == 403 && (livePreBad.header? "access-control-allow-origin").isNone
        && liveCors404.status == 404
        && liveCors404.header? "access-control-allow-origin" == some "https://app.example"
        && liveCorsStatic.status == 200
        && liveCorsStatic.header? "access-control-allow-origin" == some "https://app.example"
        && liveCorsEdge.status == 201
        && liveCorsEdge.header? "access-control-allow-origin" == some "https://app.example"
        && liveCorsEdgeDeny.status == 303
        && liveCorsEdgeDeny.header? "access-control-allow-origin" == some "https://app.example"),
    ("cores: Bridge.prepare runs exactly once per request (#698)",
      prepBody == "prep=1") ] ++ oauthTests

end LanesTests.Router
