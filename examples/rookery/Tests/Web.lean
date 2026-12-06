import Rookery.Web
import Tests.Model
import Lanes.Testing

/-! # Pure `EffectRouter.Loopback` and Argon2id tests for rookery -/

namespace Rookery.Check

open Lanes Lanes.Db Lanes.Http Lanes.Http.Effect Rookery

namespace RouterTests

open Rookery.Web Lanes.Http

def settings : Settings :=
  { keys := .of (.of "test key".toUTF8)
    password := { cost := { ops := 1, mem_kib := 8 }, pepper := "pepper".toUTF8 }
    origin := "http://127.0.0.1:8080", secure := false }

def salt : ByteArray := ByteArray.mk (Array.replicate 16 7)

def mkLoopback (db : RookeryDb := RookeryDb.empty) (now_ms : Nat := 1500 * 1000)
    (s : Settings := settings) (cfg : Config := Rookery.Check.config) :
    Effect.Loopback RookeryQuery RookeryTxn RookeryDb PasswordExt RookeryError :=
  { router := Web.router cfg s
    runQuery := fun m d q =>
      match q.run m (fun i => Int64.ofNat i) 0 d with
      | .ok (v, _, _) => .ok v
      | .error e => .aborted e
    runCmd := fun m ids d t =>
      match t.run m ids 0 d with
      | .ok r => .ok r
      | .error e => .aborted e
    runExt := runPasswordExtPure s salt rfl
    db, now_ms }

def cookieOf (name : Name) (session : Int64) (at_s : Nat := 1000) : String :=
  sessionToken settings name session at_s

def request (method : Method) (path : List String) (headers : List (String × String) := [])
    (body : String := "") (query : List (String × String) := []) (arrived_ms : Nat := 0) :
    Http.Request :=
  { method, path, query, headers := ("origin", settings.origin) :: headers,
    body := body.toUTF8, arrived_ms }

def webPost (path : String) (fields : List (String × String)) (cookie : Option String)
    (extraHeaders : List (String × String) := []) (arrived_ms : Nat := 0) : Http.Request :=
  let ck := (cookie.map fun c => [("cookie", s!"{sessionCookie}={c}")]).getD []
  request .post [path]
    (("content-type", "application/x-www-form-urlencoded") :: ck ++ extraHeaders)
    ("&".intercalate (fields.map fun (k, v) => s!"{k}={v}"))
    [] arrived_ms

def apiReq (method : Method) (path : List String) (token : String) (body : String := "")
    (query : List (String × String) := []) : Http.Request :=
  request method ("api" :: path) [("authorization", s!"Bearer {token}")] body query

def contains (bytes : ByteArray) (text : String) : Bool :=
  (((String.fromUTF8? bytes).getD "").splitOn text).length > 1

def setCookieValue (resp : Http.Response) (name : String) : Option String :=
  let pref := name ++ "="
  resp.headers.findSome? fun (k, v) =>
    if k.toLower == "set-cookie" && v.startsWith pref then
      some (((v.drop pref.length).toString.splitOn ";").headD "")
    else none

def setCookieRaw (resp : Http.Response) (name : String) : Option String :=
  let pref := name ++ "="
  resp.headers.findSome? fun (k, v) =>
    if k.toLower == "set-cookie" && v.startsWith pref then some v else none

def same {α : Type} [DecidableEq α] : Except Http.Response α → Except Http.Response α → Bool
  | .ok a, .ok b => a == b
  | .error a, .error b => a == b
  | _, _ => false

def status {α : Type} : Except Http.Response α → Nat
  | .ok _ => 0
  | .error r => r.status

/-- Pre-seeded DB with member `ann` and session 7 opened at 1000s. -/
def seededDb : RookeryDb :=
  let db0 : RookeryDb := RookeryDb.empty
  let stored := ((settings.password.hash salt rfl "longenough").map Auth.Phc.encode).getD ""
  let db1 := match (signUpTxn Rookery.Check.config "ann" stored false).run {} (fun i => Int64.ofNat i) 0 db0 with
    | .ok (_, d, _) => d
    | .error _ => db0
  let db2 := match (Auth.Rows.Sessions.openM (E := RookeryError) RookeryDb.sessionsRef 7 "ann" 1000).run
      {} (fun i => Int64.ofNat i) 0 db1 with
    | .ok (_, d, _) => d
    | .error _ => db1
  db2

def stored : String := ((settings.password.hash salt rfl "longenough").map Auth.Phc.encode).getD ""
def storedOther : String :=
  (({ settings.password with cost := { ops := 1, mem_kib := 16 } }.hash salt rfl "longenough").map Auth.Phc.encode).getD ""

def liveAt (at_ms : Nat) : Http.Request :=
  request .get ["timeline", "live"] [("cookie", s!"{sessionCookie}={cookieOf ann 7}")] "" [] at_ms

def tests : List (String × Bool) :=
  let csrf := Auth.formToken settings.keys (sessionOf ann 7)
  let anonCsrf := Auth.formToken settings.keys ""
  let lb0 := mkLoopback seededDb (now_ms := 1500 * 1000)
  -- Full SSR home + static CSS + PRG post + Flash consumption/clearing + HTMX fragment
  let (lb1, homeLoggedIn) := lb0.send
    (request .get [] [("cookie", s!"{sessionCookie}={cookieOf ann 7}")])
  let (lb2, css) := lb1.send (request .get ["style.css"])
  let (lb3, prgPosted) := lb2.send
    (webPost "post" [("body", "hello"), ("csrf", csrf)] (some (cookieOf ann 7)))
  let flashVal := (setCookieValue prgPosted settings.flash.cookie).getD ""
  let (lb4, homeWithFlash) := lb3.send
    (request .get [] [("cookie", s!"{sessionCookie}={cookieOf ann 7}; {settings.flash.cookie}={flashVal}")])
  let (_, homeNoFlash) := lb4.send
    (request .get [] [("cookie", s!"{sessionCookie}={cookieOf ann 7}")])
  let (_, htmxPosted) := lb4.send
    (webPost "post" [("body", "htmx post"), ("csrf", csrf)] (some (cookieOf ann 7)) [("hx-request", "true")])
  -- Live timeline route: read-only, emits lanes-version, leaves DB untouched
  let (lbLive, liveResp) := lb4.send (liveAt (1500 * 1000))
  -- Expiry & idle checks on live timeline
  let shortSettings : Settings := { settings with session_s := 100 }
  let shortCk := sessionToken shortSettings ann 7 1000
  let shortLiveAt (at_ms : Nat) : Http.Request :=
    request .get ["timeline", "live"] [("cookie", s!"{sessionCookie}={shortCk}")] "" [] at_ms
  let lbShort := mkLoopback seededDb (now_ms := 1050 * 1000) (s := shortSettings)
  let expires_s := 1000 + shortSettings.session_s
  let (_, liveBeforeExp) := lbShort.send (shortLiveAt ((expires_s - 1) * 1000 + 999))
  let (_, liveAtExp) := lbShort.send (shortLiveAt (expires_s * 1000))
  let ends_s := 1000 + Rookery.Check.config.idle_s
  let (_, liveBeforeIdle) := lb0.send (liveAt ((ends_s - 1) * 1000))
  let (_, liveAtIdle) := lb0.send (liveAt (ends_s * 1000))
  -- End-to-end browser signup + PRG flash + login + token + API idempotency + keyset pagination
  let lbFresh := mkLoopback RookeryDb.empty (now_ms := 2000 * 1000)
  let (lbS1, signUpResp) := lbFresh.send
    (webPost "signup" [("name", "bob"), ("password", "bob password"), ("bot", "yes"), ("csrf", anonCsrf)] none)
  let signUpFlash := (setCookieValue signUpResp settings.flash.cookie).getD ""
  let (lbS2, loginWithFlash) := lbS1.send
    (request .get ["login"] [("cookie", s!"{settings.flash.cookie}={signUpFlash}")])
  let (lbS3, logInResp) := lbS2.send
    (webPost "login" [("name", "bob"), ("password", "bob password"), ("csrf", anonCsrf)] none)
  let bobCk := (setCookieValue logInResp sessionCookie).getD ""
  let bobSid := match lbS3.db.sessions.entries.head? with | some (k, _) => k | none => 0
  let bobCsrf := Auth.formToken settings.keys (sessionOf bob bobSid)
  let (lbS4, tokResp) := lbS3.send
    (webPost "token" [("csrf", bobCsrf)] (some bobCk) [("hx-request", "true")])
  let bobTok := apiToken settings bob 1 2000
  let (lbS5, apiP1) := lbS4.send (apiReq .post ["post"] bobTok "{\"text\": \"first\", \"seq\": 1}")
  let (lbS6, apiP1Retry) := lbS5.send (apiReq .post ["post"] bobTok "{\"text\": \"first\", \"seq\": 1}")
  let (lbS7, apiReused) := lbS6.send (apiReq .post ["post"] bobTok "{\"text\": \"diff\", \"seq\": 1}")
  let (lbS8, apiP2) := (lbS7.atTime (2001 * 1000)).send
    (apiReq .post ["post"] bobTok "{\"text\": \"second\", \"seq\": 2}")
  let (lbS9, apiStale) := lbS8.send (apiReq .post ["post"] bobTok "{\"text\": \"old\", \"seq\": 1}")
  let (_, apiPage1) := lbS9.send (apiReq .get ["timeline"] bobTok)
  let (_, apiPage2) := lbS9.send (apiReq .get ["timeline"] bobTok "" [("before_s", "2001"), ("before_id", "999999")])
  -- Password rehash through EffectRouter.Loopback when stored hash has another cost
  let dbOther :=
    match (signUpTxn Rookery.Check.config "ann" storedOther false).run {} (fun i => Int64.ofNat i) 0 RookeryDb.empty with
    | .ok (_, d, _) => d
    | .error _ => RookeryDb.empty
  let (lbRehash, rehashLogin) := (mkLoopback dbOther (now_ms := 3000 * 1000)).send
    (webPost "login" [("name", "ann"), ("password", "longenough"), ("csrf", anonCsrf)] none)
  -- Negative security & boundary cases
  let forged := (cookieOf ann 7).replace ".7.ann" ".7.bob"
  let (lbForged, forgedResp) := lb0.send (webPost "post" [("body", "hello"), ("csrf", csrf)] (some forged))
  let (lbBadCsrf, badCsrfResp) := lb0.send
    (webPost "post" [("body", "hello"), ("csrf", Auth.formToken settings.keys (sessionOf ann 8))] (some (cookieOf ann 7)))
  let (_, apiForged) := lb0.send
    (apiReq .post ["post"] ((apiToken settings ann 2 0).replace ".2.ann" ".2.bob") "{\"text\": \"hello\", \"seq\": 4}")
  let (_, apiCookie) := lb0.send
    (apiReq .post ["post"] (cookieOf bob 2) "{\"text\": \"hello\", \"seq\": 4}")
  let (_, apiNoSeq) := lb0.send
    (apiReq .post ["post"] (apiToken settings bob 2 0) "{\"text\": \"hello\"}")
  let (lbLong, longResp) := lb0.send
    (webPost "post" [("body", String.ofList (List.replicate 281 'a')), ("csrf", csrf)] (some (cookieOf ann 7)))
  let (_, loginLoggedIn) := lb1.send
    (request .get ["login"] [("cookie", s!"{sessionCookie}={cookieOf ann 7}")])
  let (_, methodNotAllowed) := lb0.send (request .delete ["post"])
  let big := toString (2 ^ 63)
  let (_, apiBigDel) := lb0.send
    (apiReq .post ["delete"] (apiToken settings bob 2 0) s!"\{\"id\": {big}, \"seq\": 5}")
  [ ("loopback: GET / full-SSRs timeline with live region and security headers; static CSS has ETag",
      homeLoggedIn.status == 200 && contains homeLoggedIn.body "data-lanes-live=\"/timeline/live\""
        && homeLoggedIn.header? "x-content-type-options" == some "nosniff"
        && css.status == 200 && (css.header? "etag").isSome),
    ("loopback: browser POST /post uses PRG 303 redirect + Flash cookie, rendered once then cleared",
      prgPosted.status == 303 && prgPosted.header? "location" == some "/" && !flashVal.isEmpty
        && homeWithFlash.status == 200 && contains homeWithFlash.body "Posted #"
        && contains homeWithFlash.body "hello"
        && (setCookieRaw homeWithFlash settings.flash.cookie).any (fun v => (v.splitOn "Max-Age=0").length > 1)
        && !contains homeNoFlash.body "class=\"flash\""),
    ("loopback: HTMX POST /post still returns an HTML fragment",
      htmxPosted.status == 200 && contains htmxPosted.body "Posted #"),
    ("loopback: GET /timeline/live runs a read-only liveQuery and leaves the DB untouched",
      liveResp.status == 200 && lbLive.liveVersion == lb4.liveVersion + 1
        && contains liveResp.body "hello" && lbLive.db == lb4.db),
    ("loopback: live timeline refuses at token expiry (303) and accepts 1 ms before",
      liveBeforeExp.status == 200 && liveAtExp.status == 303),
    ("loopback: live timeline refuses past session idle lifetime (303) and accepts before",
      liveBeforeIdle.status == 200 && liveAtIdle.status == 303),
    ("loopback: PRG signup + flash + login + token + API post/retry/reused/stale + keyset pagination",
      signUpResp.status == 303 && contains loginWithFlash.body "Signed up. Log in."
        && logInResp.status == 303 && !bobCk.isEmpty
        && tokResp.status == 200 && contains tokResp.body "Bearer "
        && apiP1.status == 201 && apiP1Retry.status == 201 && apiP1Retry.body == apiP1.body
        && lbS6.db == lbS5.db
        && apiReused.status == 422 && apiP2.status == 201 && apiStale.status == 409
        && apiPage1.status == 200 && contains apiPage1.body "\"second\"" && contains apiPage1.body "\"next_cursor\""
        && apiPage2.status == 200 && contains apiPage2.body "\"first\""),
    ("loopback: login through EffectRouter rehashes stored Argon2id hash when cost changes",
      rehashLogin.status == 303 && (lbRehash.db.members.get "ann").map (·.hash) == some stored),
    ("loopback: forged cookie redirects 303 without touching DB",
      forgedResp.status == 303 && lbForged.db == lb0.db),
    ("loopback: form token of another session returns 403 without touching DB",
      badCsrfResp.status == 403 && lbBadCsrf.db == lb0.db),
    ("loopback: forged API token and session cookie on /api/* return 401; missing seq returns 400",
      apiForged.status == 401 && apiCookie.status == 401 && apiNoSeq.status == 400),
    ("loopback: post over 280 chars is rejected via PRG flash without mutating DB",
      longResp.status == 303 && lbLong.db == lb0.db),
    ("loopback: GET /login embeds session CSRF token for logged-in users",
      loginLoggedIn.status == 200 && contains loginLoggedIn.body s!"name=\"csrf\" value=\"{csrf}\""),
    ("loopback: wrong HTTP method returns 405 Method Not Allowed",
      methodNotAllowed.status == 405 && (methodNotAllowed.header? "allow").isSome),
    ("loopback: delete refuses post ids >= 2^63 on both web and API",
      (deleteOp (webPost "delete" [("id", big), ("csrf", csrf)] (some (cookieOf ann 7)))).toOption.isNone
        && apiBigDel.status == 400),
    ("argon2id: hashSignUp hashes password with salt",
      same (hashSignUp settings salt rfl (webPost "signup" [("name", "ann"), ("password", "longenough")] none))
        (.ok (.signUp ann stored false))),
    ("argon2id: checkLogIn verifies, rejects wrong/missing, rehashes on cost change, and 503s on store error",
      same (checkLogIn settings salt rfl (.ok (some stored))
          (webPost "login" [("name", "ann"), ("password", "longenough")] none))
          (.ok (.logIn ann (.right stored none)))
        && same (checkLogIn settings salt rfl (.ok (some stored))
          (webPost "login" [("name", "ann"), ("password", "wrong one")] none))
          (.ok (.logIn ann (.wrong (some stored))))
        && same (checkLogIn settings salt rfl (.ok none)
          (webPost "login" [("name", "ann"), ("password", "longenough")] none))
          (.ok (.logIn ann (.wrong none)))
        && same (checkLogIn settings salt rfl (.ok (some storedOther))
          (webPost "login" [("name", "ann"), ("password", "longenough")] none))
          (.ok (.logIn ann (.right storedOther (some stored))))
        && status (checkLogIn settings salt rfl (.failed "unavailable")
          (webPost "login" [("name", "ann"), ("password", "longenough")] none)) == 503
        && status (checkLogIn settings salt rfl (.unknown "timeout")
          (webPost "login" [("name", "ann"), ("password", "longenough")] none)) == 503) ]

end RouterTests

end Rookery.Check
