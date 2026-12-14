import Rookery.Migrations
import Rookery.Web
import Tests.Model
import Lanes.Testing

/-! # Pure `Loopback` and Argon2id tests for rookery -/

namespace Rookery.Check

open Lanes Lanes.Db Lanes.Http Rookery

namespace RouterTests

open Rookery.Web Lanes.Http

def settings : Settings :=
  { keys := .of (.of "test key, thirty-two bytes or more of it".toUTF8)
    password := { cost := { ops := 1, mem_kib := 8 }, pepper := "pepper".toUTF8 }
    origin := "http://127.0.0.1:8080", secure := false }

def salt : ByteArray := (OffloadOp.seededBytes 1 16).val

theorem salt_size : salt.size = 16 := (OffloadOp.seededBytes 1 16).property

def mkLoopback (db : RookeryDb := RookeryDb.empty) (now_ms : Nat := 1500 * 1000)
    (s : Settings := settings) (cfg : Config := Rookery.Check.config) :
    Loopback RookeryDb RookeryError Cmd :=
  { Loopback.ofSchema (Web.router cfg s) (cmdHandler cfg).run db with now_ms }

def cookieOf (name : Name) (session : Int64) (at_s : Nat := 1000) : String :=
  sessionToken settings name session at_s

/-- `route`'s request with the cookies `cookies` from this site's origin. -/
def request {α β : Type} (route : Route α β) (a : α) (b : β) (cookies : List (String × String) := [])
    (headers : List (String × String) := []) (body : String := "") (arrived_ms : Nat := 0) :
    Http.Request :=
  let cookie := if cookies.isEmpty then [] else [("cookie", Http.cookieHeader cookies)]
  { route.request a b (("origin", settings.origin) :: cookie ++ headers) body.toUTF8 with arrived_ms }

/-- A browser's page of `route`, as the session `cookie` signs it in, if any. -/
def getPage {α β : Type} (route : Route α β) (a : α) (b : β) (cookie : Option String)
    (more : List (String × String) := []) (arrived_ms : Nat := 0) : Http.Request :=
  request route a b ((cookie.map ((settings.sessionCookie, ·))).toList ++ more) (arrived_ms := arrived_ms)

/-- A browser's form posted to `route`, encoded as a browser encodes it. -/
def webPost (route : Route Unit) (fields : List (String × String)) (cookie : Option String)
    (extraHeaders : List (String × String) := []) (arrived_ms : Nat := 0) : Http.Request :=
  request route () () (cookie.map ((settings.sessionCookie, ·))).toList
    (("content-type", "application/x-www-form-urlencoded") :: extraHeaders)
    (Http.encodeForm fields) arrived_ms

/-- A bot's call of `route`, under `/api`, with the token `token` and the JSON body `body`. -/
def apiReq {α β : Type} (route : Route α β) (a : α) (b : β) (token : String)
    (body : Option Json := none) : Http.Request :=
  let r := request route a b
    (headers := ("authorization", s!"Bearer {token}") ::
      (body.map fun _ => ("content-type", "application/json")).toList)
    (body := (body.map (·.compress)).getD "")
  { r with path := "api" :: r.path }

def contains (bytes : ByteArray) (text : String) : Bool :=
  (((String.fromUTF8? bytes).getD "").splitOn text).length > 1

/-- The JSON body of a response, decoded. -/
def jsonOf {α : Type} [FromJson α] (resp : Http.Response) : Option α :=
  (String.fromUTF8? resp.body).bind fun t =>
    (Json.parse t).toOption.bind fun j => (fromJson? j).toOption

def stored : String := ((settings.password.hash salt salt_size "longenough").map Auth.Phc.encode).getD ""
def storedOther : String :=
  (({ settings.password with cost := { ops := 1, mem_kib := 16 } }.hash salt salt_size "longenough").map Auth.Phc.encode).getD ""

/-- Pre-seeded DB with member `ann` and session 7 opened at 1000s. -/
def seededDb : RookeryDb :=
  seed (Auth.Rows.Sessions.create (E := RookeryError) RookeryDb.sessionsRef 7 "ann" 1000)
    (seed (signUpTxn Rookery.Check.config "ann" stored false))

def timelineAt (at_ms : Nat) (cookie : String := cookieOf ann 7) : Http.Request :=
  getPage Routes.timeline () none (some cookie) (arrived_ms := at_ms)

/-- A bot's change numbered `seq`. -/
def change (seq : Int64) (text : Option Body := none) (id : Option Int64 := none) : Json :=
  toJson ({ seq, text, id } : Web.Change)

def tests : List (String × Bool) :=
  let csrf := Auth.formToken settings.keys (numbered 7 ann)
  let annCk := some (cookieOf ann 7)
  let lb0 := mkLoopback seededDb (now_ms := 1500 * 1000)
  -- Full SSR home + static CSS + PRG post + Flash consumption/clearing + HTMX fragment
  let (lb1, homeLoggedIn) := lb0.send (getPage Routes.home () none annCk)
  let (lb2, css) := lb1.send (getPage Routes.style () () none)
  let (lb3, prgPosted) := lb2.send (webPost Routes.post [("body", "hello"), ("csrf", csrf)] annCk)
  let flashVal := (Lanes.Testing.setCookie (some prgPosted) settings.flash.cookie).getD ""
  let (lb4, homeWithFlash) := lb3.send
    (getPage Routes.home () none annCk [(settings.flash.cookie, flashVal)])
  let (_, homeNoFlash) := lb4.send (getPage Routes.home () none annCk)
  let (_, htmxPosted) := lb4.send
    (webPost Routes.post [("body", "htmx post"), ("csrf", csrf)] annCk [("hx-request", "true")])
  -- The timeline route and the home page read and leave the DB untouched; a page of older posts
  -- is live on itself, its cursor kept.
  let (lbTl, tlResp) := lb4.send (getPage Routes.timeline () none annCk)
  let (lbOlder, olderHome) := lb4.send
    (getPage Routes.home () (some { posted_s := 1500, id := 9 }) annCk)
  -- Expiry & idle checks on the timeline
  let shortSettings : Settings := { settings with session_s := 100 }
  let shortCk := sessionToken shortSettings ann 7 1000
  let lbShort := mkLoopback seededDb (now_ms := 1050 * 1000) (s := shortSettings)
  let expires_s := 1000 + shortSettings.session_s
  let (_, liveBeforeExp) := lbShort.send (timelineAt ((expires_s - 1) * 1000 + 999) shortCk)
  let (_, liveAtExp) := lbShort.send (timelineAt (expires_s * 1000) shortCk)
  let ends_s := 1000 + Rookery.Check.config.idle_s
  let (_, liveBeforeIdle) := lb0.send (timelineAt ((ends_s - 1) * 1000))
  let (_, liveAtIdle) := lb0.send (timelineAt (ends_s * 1000))
  -- End-to-end browser signup + PRG flash + login + token + API idempotency + keyset pagination
  let lbFresh := mkLoopback RookeryDb.empty (now_ms := 2000 * 1000)
  let (lbS1, signUpResp) := lbFresh.send
    (webPost Routes.signUp [("name", "bob"), ("password", "bob password"), ("bot", "yes")] none)
  let signUpFlash := (Lanes.Testing.setCookie (some signUpResp) settings.flash.cookie).getD ""
  let (lbS2, loginWithFlash) := lbS1.send
    (request Routes.login () () [(settings.flash.cookie, signUpFlash)])
  let (lbS3, logInResp) := lbS2.send
    (webPost Routes.logIn [("name", "bob"), ("password", "bob password")] none)
  let bobCk := (Lanes.Testing.setCookie (some logInResp) settings.sessionCookie).getD ""
  let bobSid := match lbS3.db.sessions.entries.head? with | some (k, _) => k | none => 0
  let bobCsrf := Auth.formToken settings.keys (numbered bobSid bob)
  let (lbS4, tokResp) := lbS3.send
    (webPost Routes.token [("csrf", bobCsrf)] (some bobCk) [("hx-request", "true")])
  let bobTok := apiToken settings bob 1 2000
  let (lbS5, apiP1) := lbS4.send (apiReq Routes.apiPost () () bobTok (change 1 (Body.ofString? "first")))
  let (lbS6, apiP1Retry) := lbS5.send (apiReq Routes.apiPost () () bobTok (change 1 (Body.ofString? "first")))
  let (lbS7, apiReused) := lbS6.send (apiReq Routes.apiPost () () bobTok (change 1 (Body.ofString? "diff")))
  let (lbS8, apiP2) := (lbS7.atTime (2001 * 1000)).send
    (apiReq Routes.apiPost () () bobTok (change 2 (Body.ofString? "second")))
  let (lbS9, apiStale) := lbS8.send (apiReq Routes.apiPost () () bobTok (change 1 (Body.ofString? "old")))
  let (_, apiPage1) := lbS9.send (apiReq Routes.apiTimeline () none bobTok)
  let page1 : Option FeedPage := jsonOf apiPage1
  let (_, apiPage2) := lbS9.send
    (apiReq Routes.apiTimeline () (page1.bind (·.next_cursor) |>.map fun c => ⟨c.before_s, c.before_id⟩) bobTok)
  let page2 : Option FeedPage := jsonOf apiPage2
  let secondAt := (page1.bind (·.posts.head?)).map fun q => ((⟨q.posted_s, q.id⟩ : TimelineCursor))
  let (_, apiMiddle) := lbS9.send (apiReq Routes.apiTimeline () secondAt bobTok)
  let middle : Option FeedPage := jsonOf apiMiddle
  -- Password rehash through Loopback when stored hash has another cost
  let (lbRehash, rehashLogin) := (mkLoopback (seed (signUpTxn Rookery.Check.config "ann" storedOther false))
    (now_ms := 3000 * 1000)).send (webPost Routes.logIn [("name", "ann"), ("password", "longenough")] none)
  -- Negative security & boundary cases
  let forged := (cookieOf ann 7).replace ".7.ann" ".7.bob"
  let (lbForged, forgedResp) := lb0.send (webPost Routes.post [("body", "hello"), ("csrf", csrf)] (some forged))
  let (lbBadCsrf, badCsrfResp) := lb0.send
    (webPost Routes.post [("body", "hello"), ("csrf", Auth.formToken settings.keys (numbered 8 ann))] annCk)
  let (lbCrossLogin, crossLoginResp) := lb0.send
    (webPost Routes.logIn [("name", "ann"), ("password", "longenough")] none [("origin", "https://evil.example")])
  let hello := change 4 (Body.ofString? "hello")
  let (_, apiForged) := lb0.send
    (apiReq Routes.apiPost () () ((apiToken settings ann 2 0).replace ".2.ann" ".2.bob") hello)
  let (_, apiCookie) := lb0.send (apiReq Routes.apiPost () () (cookieOf bob 2) hello)
  let (_, apiNoSeq) := lb0.send
    (apiReq Routes.apiPost () () (apiToken settings bob 2 0) (Json.mkObj [("text", "hello")]))
  let untyped := apiReq Routes.apiPost () () (apiToken settings bob 2 0) hello
  let (lbNoType, apiNoType) := lb0.send { untyped with headers := untyped.headers.filter (·.1 != "content-type") }
  let (_, apiTextPlain) := lb0.send
    { untyped with headers := untyped.headers.map fun h => if h.1 == "content-type" then (h.1, "text/plain") else h }
  let (lbLong, longResp) := lb0.send
    (webPost Routes.post [("body", String.ofList (List.replicate 281 'a')), ("csrf", csrf)] annCk)
  let (_, loginLoggedIn) := lb1.send (getPage Routes.login () () annCk)
  let (_, methodNotAllowed) := lb0.send { request Routes.post () () with method := .delete }
  let big : Nat := 2 ^ 63
  let (_, apiBigDel) := lb0.send
    (apiReq Routes.apiDelete () () (apiToken settings bob 2 0)
      (Json.mkObj [("id", toJson big), ("seq", toJson (5 : Nat))]))
  -- A profile shows the one button that changes whether its viewer follows it
  let lbBob := mkLoopback (seed (signUpTxn Rookery.Check.config "bob" stored false) seededDb)
  let (lbFollowed, _) := lbBob.send (webPost Routes.follow [("name", "bob"), ("csrf", csrf)] annCk)
  let bobSlug : Slug := ⟨"bob", by decide⟩
  let (_, notFollowing) := lbBob.send (getPage Routes.profile bobSlug none annCk)
  let (_, following) := lbFollowed.send (getPage Routes.profile bobSlug none annCk)
  -- A session logged out lets no one in on any route, with the cookie kept
  let (lbOut, loggedOut) := lbBob.send (webPost Routes.logOut [("csrf", csrf)] annCk)
  let (_, profileOut) := lbOut.send (getPage Routes.profile bobSlug none annCk)
  let (_, loginOut) := lbOut.send (getPage Routes.login () () annCk)
  -- The login page gives its forms the token bound to the kept cookie (`openCsrf`), so a log-in
  -- with that cookie passes the router's check, and one without it is checked as anyone's
  let (_, logInAgain) := lbOut.send
    (webPost Routes.logIn [("name", "ann"), ("password", "longenough")] none)
  let (_, logInStale) := lbOut.send
    (webPost Routes.logIn [("name", "ann"), ("password", "longenough"), ("csrf", csrf)] annCk)
  -- A store that fails: pages that need no session are still served, as to no one
  let failing : Loopback RookeryDb RookeryError Cmd :=
    { lbBob with runQuery := fun _ _ _ => .failed .unavailable }
  let (_, loginFailing) := failing.send (getPage Routes.login () () annCk)
  let (_, timelineFailing) := failing.send (getPage Routes.timeline () none annCk)
  let (lbLoginFailing, loginPostFailing) := failing.send
    (webPost Routes.logIn [("name", "ann"), ("password", "longenough"), ("csrf", csrf)] annCk)
  -- A profile no account has is not found, on the page and in the API
  let zedSlug : Slug := ⟨"zed", by decide⟩
  let (_, noAccount) := lbBob.send (getPage Routes.profile zedSlug none annCk)
  let (_, apiNoAccount) := lbBob.send (apiReq Routes.apiProfile zedSlug none "")
  let (_, apiBob) := lbBob.send (apiReq Routes.apiProfile bobSlug none "")
  -- A full page of the home timeline links the older page, inside its live region; that page is live on itself
  let lbOne := mkLoopback seededDb (cfg := { Rookery.Check.config with timelineMax := 1 })
  let (lbOne1, _) := lbOne.send (webPost Routes.post [("body", "one"), ("csrf", csrf)] annCk)
  let (lbOne2, _) := (lbOne1.atTime (1501 * 1000)).send
    (webPost Routes.post [("body", "two"), ("csrf", csrf)] annCk)
  let (_, homeNewest) := lbOne2.send (getPage Routes.home () none annCk)
  let newest := (lbOne2.db.posts.rows.find? (·.body == "two")).map fun q => (⟨q.posted_s, q.id⟩ : TimelineCursor)
  let (_, homeOlder) := lbOne2.send (getPage Routes.home () newest annCk)
  let olderHref := ((newest.map fun c => Routes.home.linkWithParams () (some c)).getD "").replace "&" "&amp;"
  [ ("migrations: pinned Migration.ofSchema compiles PostgreSQL and SQLite DDL matching RookeryDb.schema",
      migrations.foldl (fun s m => m.schema s) [] == RookeryDb.schema
        && (Db.Migration.postgresFiles migrations).map (·.1) == ["0001_initial"]
        && (Db.Migration.sqliteFiles migrations).map (·.1) == ["0001_initial"]),
    ("loopback: GET / full-SSRs timeline with live region and security headers; static CSS has ETag",
      homeLoggedIn.status == 200 && contains homeLoggedIn.body "<div id=\"timeline\" data-lanes-live=\"/\""
        && homeLoggedIn.header? "x-content-type-options" == some "nosniff"
        && css.status == 200 && (css.header? "etag").isSome),
    ("loopback: browser POST /post uses PRG 303 redirect + Flash cookie, rendered once then cleared",
      prgPosted.status == 303 && prgPosted.header? "location" == some "/" && !flashVal.isEmpty
        && homeWithFlash.status == 200 && contains homeWithFlash.body "Posted #"
        && contains homeWithFlash.body "hello"
        && homeWithFlash.headers.any (fun (k, v) => k == "set-cookie"
          && v.startsWith (settings.flash.cookie ++ "=") && (v.splitOn "Max-Age=0").length > 1)
        && !contains homeNoFlash.body "class=\"flash\""),
    ("loopback: HTMX POST /post still returns an HTML fragment",
      htmxPosted.status == 200 && contains htmxPosted.body "Posted #"),
    ("loopback: GET /timeline and a page of older posts are read-only, and the page's timeline is live on that page, its cursor kept",
      tlResp.status == 200 && lbTl.commits == lb4.commits
        && contains tlResp.body "hello" && lbTl.db == lb4.db
        && olderHome.status == 200 && lbOlder.commits == lb4.commits && lbOlder.db == lb4.db
        && contains olderHome.body "data-lanes-live=\"/?before_s=1500&amp;before_id=9\""),
    ("loopback: the timeline refuses at token expiry (303) and accepts 1 ms before",
      liveBeforeExp.status == 200 && liveAtExp.status == 303),
    ("loopback: the timeline refuses past session idle lifetime (303) and accepts before",
      liveBeforeIdle.status == 200 && liveAtIdle.status == 303),
    ("loopback: PRG signup + flash + login + token + API post/retry/reused/stale + keyset pagination",
      signUpResp.status == 303 && contains loginWithFlash.body "Signed up. Log in."
        && logInResp.status == 303 && !bobCk.isEmpty
        && tokResp.status == 200 && contains tokResp.body "Bearer "
        && apiP1.status == 201 && apiP1Retry.status == 201 && apiP1Retry.body == apiP1.body
        && lbS6.db == lbS5.db
        && apiReused.status == 422 && apiP2.status == 201 && apiStale.status == 409
        && apiPage1.status == 200 && (page1.map (·.posts.map (·.body))) == some ["second", "first"]
        && (page1.bind (·.next_cursor)).isSome
        && apiPage2.status == 200 && (page2.map (·.posts.map (·.body))) == some []
        && (page2.bind (·.next_cursor)).isNone
        && apiMiddle.status == 200 && (middle.map (·.posts.map (·.body))) == some ["first"]),
    ("loopback: login through Router rehashes stored Argon2id hash when cost changes",
      rehashLogin.status == 303 && (lbRehash.db.members.get "ann").map (·.hash) == some stored),
    ("loopback: forged cookie redirects 303 without touching DB",
      forgedResp.status == 303 && lbForged.db == lb0.db),
    ("loopback: form token of another session and cross-origin anonymous login return 403 without touching DB",
      badCsrfResp.status == 403 && lbBadCsrf.db == lb0.db
        && crossLoginResp.status == 403 && lbCrossLogin.db == lb0.db),
    ("loopback: forged API token and session cookie on /api/* return 401; missing seq returns 400",
      apiForged.status == 401 && apiCookie.status == 401 && apiNoSeq.status == 400),
    ("loopback: an API body with no Content-Type, or one that is not JSON, is refused 415 without touching DB",
      apiNoType.status == 415 && apiTextPlain.status == 415 && lbNoType.db == lb0.db),
    ("loopback: post over 280 chars is rejected via PRG flash without mutating DB",
      longResp.status == 303 && lbLong.db == lb0.db),
    ("loopback: GET /login embeds session CSRF token for logged-in users",
      loginLoggedIn.status == 200 && contains loginLoggedIn.body s!"name=\"csrf\" value=\"{csrf}\""),
    ("loopback: wrong HTTP method returns 405 Method Not Allowed",
      methodNotAllowed.status == 405 && (methodNotAllowed.header? "allow").isSome),
    ("loopback: delete refuses post ids >= 2^63 on both web and API",
      (Form.runFirst deleteForm (webPost Routes.delete [("id", toString big), ("csrf", csrf)] annCk)).toOption.isNone
        && apiBigDel.status == 400),
    ("loopback: a profile shows Follow to a viewer who does not follow it, and Unfollow once they do",
      notFollowing.status == 200 && contains notFollowing.body ">Follow<"
        && !contains notFollowing.body ">Unfollow<"
        && following.status == 200 && contains following.body ">Unfollow<"
        && !contains following.body ">Follow<"),
    ("loopback: after log-out the kept cookie lets no one in: the profile has no Follow and no form token",
      loggedOut.status == 303 && lbOut.db.sessions.get 7 == none
        && notFollowing.status == 200 && contains notFollowing.body s!"value=\"{csrf}\""
        && profileOut.status == 200 && !contains profileOut.body ">Follow<"
        && !contains profileOut.body csrf
        && loginOut.status == 200 && !contains loginOut.body "Log out"
        && logInAgain.status == 303 && logInStale.status == 303),
    ("loopback: with the store failing, GET /login with a session cookie is served (200) as to no one; /timeline and a POST to /login are 503, nothing committed",
      loginFailing.status == 200 && timelineFailing.status == 503
        && loginPostFailing.status == 503 && lbLoginFailing.commits == failing.commits),
    ("cookie: the session cookie is __Host- when served over https, so no sibling subdomain sets it",
      { settings with secure := true }.sessionCookie == "__Host-rookery_session"
        && settings.sessionCookie == "rookery_session"),
    ("loopback: a profile no account has is answered 404, on the page and in the API",
      noAccount.status == 404 && contains noAccount.body "No such account."
        && !contains noAccount.body ">Follow<"
        && apiNoAccount.status == 404 && apiBob.status == 200),
    ("loopback: a full home timeline links its older page inside its live region, and the older page is live on itself",
      homeNewest.status == 200 && contains homeNewest.body ">two<" && !contains homeNewest.body ">one<"
        && newest.isSome && contains homeNewest.body s!"class=\"older\" href=\"{olderHref}\""
        && contains homeNewest.body s!"class=\"older\" href=\"{olderHref}\">Older posts</a></div>"
        && homeOlder.status == 200 && contains homeOlder.body ">one<" && !contains homeOlder.body ">two<"
        && contains homeOlder.body s!"data-lanes-live=\"{olderHref}\""),
    ("aborts: only a stale hash and a taken id are transient (answered as a store failure); each other has its own status",
      [RookeryError.staleHash, .idCollision].all (·.transient)
        && ([RookeryError.badToken, .staleSeq, .reusedSeq, .nameTaken, .accountsFull, .locked].map
          fun e => (e.transient, e.status)) == [(false, 401), (false, 409), (false, 422), (false, 409),
            (false, 503), (false, 429)]),
    ("argon2id: the check verifies, refuses a wrong or missing hash, and hashes again at another cost",
      check settings salt salt_size "longenough" (some stored) == .right stored none
        && check settings salt salt_size "wrong one" (some stored) == .wrong (some stored)
        && check settings salt salt_size "longenough" none == .wrong none
        && check settings salt salt_size "longenough" (some storedOther) == .right storedOther (some stored)) ]

end RouterTests

end Rookery.Check
