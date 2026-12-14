import Rookery.Migrations
import Tests.Fixtures

/-! # Rookery's router on a `Loopback`: each scenario a session of requests from the typed routes -/

namespace Rookery.Check.RouterTests

open Lanes Lanes.Db Lanes.Http Rookery Rookery.Web
open Lanes.Testing (text shows setCookie field)
open Http.Loopback (fetch peek)

/-- Ann's session cookie and form token, of the seeded session 7. -/
def annCookie : Option String := some (cookieOf ann 7)
def annCsrf : String := csrfOf ann 7

/-- A form of ann's, posted under her session. -/
def asAnn (route : Route Unit) (fields : List (String × String)) (arrived_ms : Nat := 0) :
    Http.Request :=
  formPost route (fields ++ [("csrf", annCsrf)]) annCookie (arrived_ms := arrived_ms)

/-- The flash cookie a response sets. -/
def flashOf (r : Http.Response) : Option String := setCookie (some r) settings.flash.cookie

/-- A page of `route` as ann's browser asks it, with the flash cookie `flash` when given. -/
def annPage {α β : Type} (route : Route α β) (a : α) (b : β) (flash : Option String := none)
    (arrived_ms : Nat := 0) : Http.Request :=
  let r := request route a b annCookie (arrived_ms := arrived_ms)
  match flash with
  | some f => { r with headers := r.headers.map fun (k, v) =>
      if k == "cookie" then (k, v ++ "; " ++ settings.flash.cookie ++ "=" ++ f) else (k, v) }
  | none => r

/-- Every fixture's transactions commit, so no test runs on a database its fixture failed to
make. -/
def fixtures : List (String × Bool) :=
  [ ("fixtures: the seeded databases commit",
      (seed? (signUpTxn config "ann" stored false)).toOption.isSome
        && (seed? (Auth.Rows.Sessions.create (E := RookeryError) RookeryDb.sessionsRef 7 "ann" 1000)
          (seed (signUpTxn config "ann" stored false))).toOption.isSome
        && (seed? (signUpTxn config "bob" stored false) seededDb).toOption.isSome
        && (seed? (newTokenTxn config 1000 "ann" 7) seededDb).toOption.isSome
        && (seed? (signUpTxn config "ann" storedOther false)).toOption.isSome) ]

def migrations : List (String × Bool) :=
  [ ("migrations: 0001 builds RookeryDb.schema, on PostgreSQL and SQLite",
      Rookery.migrations.foldl (fun s m => m.schema s) [] == RookeryDb.schema
        && (Db.Migration.postgresFiles Rookery.migrations).map (·.1) == ["0001_initial"]
        && (Db.Migration.sqliteFiles Rookery.migrations).map (·.1) == ["0001_initial"]) ]

/-- A post through the form goes on to home (`303`) with its notice, shown once. -/
def posting : List (String × Bool) :=
  (mkLoopback seededDb).session do
    let home ← fetch (annPage Routes.home () none)
    let css ← fetch (stylesheet.request)
    let posted ← fetch (asAnn Routes.post [("body", "hello")])
    let flash := (flashOf posted).getD ""
    let noticed ← fetch (annPage Routes.home () none (some flash))
    let after ← fetch (annPage Routes.home () none)
    let long ← fetch (asAnn Routes.post [("body", String.ofList (List.replicate 281 'a'))])
    let db ← peek (·.db)
    return [
      ("loopback: GET / shows a member's timeline in a live region, with the router's security headers",
        home.status == 200 && shows (text home) "<div id=\"timeline\" data-lanes-live=\"/\""
          && home.header? "x-content-type-options" == some "nosniff"
          && home.header? "cache-control" == some "no-store"),
      ("loopback: the stylesheet is served with an ETag",
        css.status == 200 && (css.header? "etag").isSome),
      ("loopback: a post goes on to home (303) with its notice, shown once",
        posted.status == 303 && posted.header? "location" == some "/" && !flash.isEmpty
          && noticed.status == 200 && shows (text noticed) "<p id=\"notice\" role=\"status\">Posted #"
          && shows (text noticed) "hello"
          && !shows (text after) "<p id=\"notice\""),
      ("loopback: a post over 280 characters is shown again (422), why beside its field, and nothing is stored",
        long.status == 422 && shows (text long) "A post is one to 280 characters."
          && shows (text long) "<span class=\"error\" role=\"alert\">"
          && (db.posts.entries.map (·.2.body)) == ["hello"]) ]

/-- A page of older posts is a whole page, live on itself, its cursor kept. -/
def olderPages : List (String × Bool) :=
  (mkLoopback seededDb (s := { settings with config := { config with timelineMax := 1 } })).session do
    discard <| fetch (asAnn Routes.post [("body", "one")])
    discard <| fetch (asAnn Routes.post [("body", "two")] (arrived_ms := 1501 * 1000))
    let db ← peek (·.db)
    let newest := (db.posts.rows.find? (·.body == "two")).map fun q =>
      ({ before_s := q.posted_s, before_id := q.id } : TimelineCursor)
    let olderHref := ((newest.map fun c => Routes.home.linkWithParams () (some c)).getD "").replace "&" "&amp;"
    let first ← fetch (annPage Routes.home () none)
    let older ← fetch (annPage Routes.home () newest)
    let after ← peek (·.db)
    return [
      ("loopback: a full home timeline links its older page inside its live region, and the older page is live on itself",
        first.status == 200 && shows (text first) ">two<" && !shows (text first) ">one<"
          && newest.isSome && shows (text first) s!"class=\"older\" href=\"{olderHref}\">Older posts</a></div>"
          && older.status == 200 && shows (text older) ">one<" && !shows (text older) ">two<"
          && shows (text older) s!"data-lanes-live=\"{olderHref}\"" && after == db) ]

/-- A session ends at its cookie's expiry and when idle too long. -/
def expiry : List (String × Bool) :=
  let short : Web.Settings := { settings with config := { config with session_s := 100 } }
  let shortCookie := cookieOf ann 7 (s := short)
  let reqAt (ms : Nat) (cookie : String) := request Routes.home () none (some cookie) (arrived_ms := ms)
  let ends_s := 1000 + config.idle_s
  [ ("loopback: a session cookie opens until its expiry, and not at it",
      shows (text ((mkLoopback seededDb (s := short)).send (reqAt (1099 * 1000 + 999) shortCookie)).2)
          "id=\"timeline\""
        && !shows (text ((mkLoopback seededDb (s := short)).send (reqAt (1100 * 1000) shortCookie)).2)
          "id=\"timeline\""),
    ("loopback: a session idle past idle_s lets no one in",
      shows (text ((mkLoopback seededDb).send (reqAt ((ends_s - 1) * 1000) (cookieOf ann 7))).2) "id=\"timeline\""
        && !shows (text ((mkLoopback seededDb).send (reqAt (ends_s * 1000) (cookieOf ann 7))).2) "id=\"timeline\"") ]

/-- Sign up, log in, take a token from the page, and post through the API with it. -/
def signUpToApi : List (String × Bool) :=
  (mkLoopback RookeryDb.empty (now_ms := 2000 * 1000)).session do
    let up ← fetch (formPost Routes.signUp [("name", "bob"), ("password", "bob password"), ("bot", "yes")])
    let loginPage ← fetch (request Routes.login () () (headers := [("cookie",
      Http.cookieHeader [(settings.flash.cookie, (flashOf up).getD "")])]))
    let short ← fetch (formPost Routes.signUp [("name", "cyd"), ("password", "short")])
    let taken ← fetch (formPost Routes.signUp [("name", "bob"), ("password", "bob password")])
    let loggedIn ← fetch (formPost Routes.logIn [("name", "bob"), ("password", "bob password")])
    let bobCookie := setCookie (some loggedIn) settings.sessionCookie
    let home ← fetch (request Routes.home () none bobCookie)
    let made ← fetch (formPost Routes.token [("csrf", (field (some home) "csrf").getD "")] bobCookie)
    let shown ← fetch (request Routes.home () none bobCookie (headers := [("cookie",
      Http.cookieHeader [(settings.sessionCookie, bobCookie.getD ""),
        (settings.flash.cookie, (flashOf made).getD "")])]))
    let token := ((Lanes.Testing.between (some shown) "Authorization: Bearer " "<").getD "")
    let p1 ← fetch (apiCall Routes.post () () token (postBody (seqOf 1) ⟨"first", rfl⟩))
    let retry ← fetch (apiCall Routes.post () () token (postBody (seqOf 1) ⟨"first", rfl⟩))
    let reused ← fetch (apiCall Routes.post () () token (postBody (seqOf 1) ⟨"diff", rfl⟩))
    let db₁ ← peek (·.db)
    let p2 ← fetch (apiCall Routes.post () () token (postBody (seqOf 2) ⟨"second", rfl⟩))
    let stale ← fetch (apiCall Routes.post () () token (postBody (seqOf 1) ⟨"old", rfl⟩))
    let page1 ← fetch (apiCall Routes.timeline () none token)
    let feed1 : Option FeedPage := jsonOf page1
    let page2 ← fetch (apiCall Routes.timeline () (feed1.bind (·.next_cursor)) token)
    let feed2 : Option FeedPage := jsonOf page2
    let replaced ← fetch (formPost Routes.token [("csrf", (field (some home) "csrf").getD "")] bobCookie)
    let afterNew ← fetch (apiCall Routes.timeline () none token)
    return [
      ("loopback: a sign-up goes on to the log-in page (303) with its notice",
        up.status == 303 && up.header? "location" == some "/login"
          && shows (text loginPage) "Signed up. Log in."),
      ("loopback: a short password and a taken name are refused (422), each beside its field of the sign-up form",
        short.status == 422 && shows (text short) "A password has at least 8 characters."
          && taken.status == 422 && shows (text taken) "That name is taken."),
      ("loopback: a log-in sets the session cookie and goes home",
        loggedIn.status == 303 && bobCookie.isSome && home.status == 200 && shows (text home) "id=\"timeline\""),
      ("loopback: the token the page shows posts through the API; a retry is answered as recorded",
        made.status == 303 && !token.isEmpty
          && p1.status == 201 && (jsonOf p1 : Option ActReply).isSome
          && retry.status == 201 && retry.body == p1.body),
      ("loopback: a seq used for another post is refused (422) and changes nothing; an older seq is stale (409)",
        reused.status == 422 && p2.status == 201 && stale.status == 409
          && (db₁.posts.entries.length == 1)),
      ("loopback: the API's timeline pages by its cursor",
        (feed1.map (·.posts.map (·.body))) == some ["second", "first"]
          && (feed1.bind (·.next_cursor)).isSome
          && (feed2.map (·.posts.map (·.body))) == some []),
      ("loopback: a new token ends the one before it on every route of the API (401)",
        replaced.status == 303 && afterNew.status == 401) ]

/-- What is refused before the database: a forged or replaced credential, a cross-origin form, a
form token of another session, a wrong method. -/
def refusals : List (String × Bool) :=
  let lb := mkLoopback (seed (newTokenTxn config 1000 "ann" 7) seededDb)
  let forged := String.ofList ((cookieOf ann 7).toList.set 0 (if (cookieOf ann 7).front == 'a' then 'b' else 'a'))
  let (lbForged, forgedResp) := lb.send (formPost Routes.post [("body", "hello"), ("csrf", annCsrf)] (some forged))
  let (lbBadCsrf, badCsrf) := lb.send
    (formPost Routes.post [("body", "hello"), ("csrf", csrfOf ann 8)] annCookie)
  let (lbCross, cross) := lb.send
    (formPost Routes.logIn [("name", "ann"), ("password", "longenough")] (sentFrom := "https://evil.example"))
  let hello := postBody (seqOf 4) ⟨"hello", rfl⟩
  let (_, apiCookie) := lb.send (apiCall Routes.post () () (cookieOf ann 7) hello)
  let (_, apiNoSeq) := lb.send (apiCall Routes.post () () (tokenOf ann 1) (Json.mkObj [("text", "hello")]))
  let untyped := apiCall Routes.post () () (tokenOf ann 1) hello
  let (lbNoType, apiNoType) := lb.send
    { untyped with headers := untyped.headers.filter (·.1 != "content-type") }
  let (_, apiTextPlain) := lb.send { untyped with headers := untyped.headers.map fun h =>
    if h.1 == "content-type" then (h.1, "text/plain") else h }
  let (_, methodNotAllowed) := lb.send { request Routes.post () () with method := .delete }
  let big : Nat := 2 ^ 63
  let (_, apiBigDel) := lb.send (apiCall Routes.delete () () (tokenOf ann 1)
    (Json.mkObj [("id", toJson big), ("seq", toJson (5 : Nat))]))
  [ ("loopback: a forged cookie lets no one in, and nothing is stored",
      forgedResp.status == 303 && forgedResp.header? "location" == some "/login" && lbForged.db == lb.db),
    ("loopback: another session's form token and a cross-origin log-in are refused (403) before the database",
      badCsrf.status == 403 && lbBadCsrf.db == lb.db && cross.status == 403 && lbCross.db == lb.db),
    ("loopback: a session cookie is no API token (401), and a body without its seq is refused (400)",
      apiCookie.status == 401 && apiNoSeq.status == 400),
    ("loopback: an API body with no Content-Type, or one that is not JSON, is refused (415) before the database",
      apiNoType.status == 415 && apiTextPlain.status == 415 && lbNoType.db == lb.db),
    ("loopback: a wrong HTTP method is answered 405 with Allow",
      methodNotAllowed.status == 405 && (methodNotAllowed.header? "allow").isSome),
    ("loopback: a post number of 2^63 or more is refused by the form and by the API body",
      (Form.run deleteForm (asAnn Routes.delete [("id", toString big)])).toOption.isNone
        && apiBigDel.status == 400) ]

/-- A follow refused for an account that is there is answered on that account's profile, where
its button is, with why as the page's notice. -/
def followLimit : List (String × Bool) :=
  let full := seed ((List.range maxFollowed).forM fun i =>
    RookeryDb.followsRef.insert_ { follower := "ann", followee := s!"m{i}" })
    (seed (signUpTxn config "bob" stored false) seededDb)
  let (_, refused) := (mkLoopback full).send
    (formPost Routes.follow [("name", "bob"), ("csrf", annCsrf)] annCookie)
  [ ("loopback: a follow past the limit is refused (422) on the profile it was asked from, why its notice",
      refused.status == 422 && shows (text refused) "<h1>bob</h1>"
        && shows (text refused) s!"<p id=\"notice\" role=\"status\">You can follow at most {maxFollowed} accounts.</p>"
        && shows (text refused) ">Follow<") ]

/-- A profile shows the one button that changes whether its viewer follows it, and a follow goes
to that profile. -/
def profiles : List (String × Bool) :=
  let bobSlug : Slug := ⟨"bob", by decide⟩
  let zedSlug : Slug := ⟨"zed", by decide⟩
  (mkLoopback (seed (signUpTxn config "bob" stored false) seededDb)).session do
    let before ← fetch (annPage Routes.profile bobSlug none)
    let followed ← fetch (asAnn Routes.follow [("name", "bob")])
    let after ← fetch (annPage Routes.profile bobSlug none (flashOf followed))
    let noAccount ← fetch (annPage Routes.profile zedSlug none)
    let apiNoAccount ← fetch (apiCall Routes.profile zedSlug none "")
    let apiBob ← fetch (apiCall Routes.profile bobSlug none "")
    let followNobody ← fetch (asAnn Routes.follow [("name", "zed")])
    return [
      ("loopback: a profile shows Follow to a viewer who does not follow it; a follow goes there, with its notice and Unfollow",
        before.status == 200 && shows (text before) ">Follow<" && !shows (text before) ">Unfollow<"
          && followed.status == 303 && followed.header? "location" == some "/u/bob"
          && after.status == 200 && shows (text after) ">Unfollow<" && !shows (text after) ">Follow<"
          && shows (text after) "<p id=\"notice\" role=\"status\">Following.</p>"),
      ("loopback: a profile no account has is answered 404, on the page and in the API",
        noAccount.status == 404 && shows (text noAccount) "No such account."
          && apiNoAccount.status == 404 && apiBob.status == 200),
      ("loopback: a follow of no account is shown again (422), why beside the name",
        followNobody.status == 422 && shows (text followNobody) "No such account."
          && shows (text followNobody) "value=\"zed\"") ] ++ followLimit

/-- A session logged out is logged out on every route, its cookie kept or not. -/
def loggingOut : List (String × Bool) :=
  let bobSlug : Slug := ⟨"bob", by decide⟩
  let lb := mkLoopback (seed (signUpTxn config "bob" stored false) seededDb)
  lb.session do
    let loginIn ← fetch (annPage Routes.login () ())
    let out ← fetch (asAnn Routes.logOut [])
    let db ← peek (·.db)
    let profileOut ← fetch (annPage Routes.profile bobSlug none)
    let loginOut ← fetch (annPage Routes.login () ())
    let again ← fetch (formPost Routes.logIn [("name", "ann"), ("password", "longenough")])
    let stale ← fetch (formPost Routes.logIn [("name", "ann"), ("password", "longenough"), ("csrf", annCsrf)] annCookie)
    let failing : Loopback RookeryDb RookeryError Cmd := { lb with runQuery := fun _ _ _ => .failed .unavailable }
    let (_, loginFailing) := failing.send (annPage Routes.login () ())
    let (_, postFailing') := failing.send (asAnn Routes.post [("body", "hi")])
    let (lbPostFailing, postFailing) := failing.send
      (formPost Routes.logIn [("name", "ann"), ("password", "longenough"), ("csrf", annCsrf)] annCookie)
    return [
      ("loopback: the log-in page gives a member's forms their session's token",
        loginIn.status == 200 && shows (text loginIn) s!"name=\"csrf\" value=\"{annCsrf}\""),
      ("loopback: after log-out the kept cookie lets no one in: the profile has no Follow and no form token",
        out.status == 303 && db.sessions.get 7 == none
          && profileOut.status == 200 && !shows (text profileOut) ">Follow<" && !shows (text profileOut) annCsrf
          && loginOut.status == 200 && !shows (text loginOut) "Log out"
          && again.status == 303 && stale.status == 303),
      ("loopback: with the store failing, GET /login is served (200) as to no one; a member's post and a log-in are 503, nothing committed",
        loginFailing.status == 200 && postFailing'.status == 503
          && postFailing.status == 503 && lbPostFailing.commits == failing.commits) ]

/-- Passwords: a log-in rehashes a hash of another cost, and checks only the stored hash. -/
def passwords : List (String × Bool) :=
  let (lbRehash, rehashed) := (mkLoopback (seed (signUpTxn config "ann" storedOther false))
    (now_ms := 3000 * 1000)).send (formPost Routes.logIn [("name", "ann"), ("password", "longenough")])
  let strict : Web.Settings := { settings with config := { config with minPassword := 40 } }
  let (_, strictLogIn) := (mkLoopback seededDb (s := strict)).send
    (formPost Routes.logIn [("name", "ann"), ("password", "longenough")])
  let (_, wrong) := (mkLoopback seededDb).send
    (formPost Routes.logIn [("name", "ann"), ("password", "not it at all")])
  [ ("loopback: a log-in rehashes a stored hash of another cost",
      rehashed.status == 303 && (lbRehash.db.members.get "ann").map (·.hash) == some stored),
    ("loopback: a password policy raised after sign-up locks no member out",
      strictLogIn.status == 303),
    ("loopback: a wrong password is shown again (422), why beside the password",
      wrong.status == 422 && shows (text wrong) "Wrong name or password."),
    ("cookie: the session cookie is __Host- when served over https, so no sibling subdomain sets it",
      { settings with origin := "https://rookery.example" }.sessionCookie == "__Host-rookery_session"
        && settings.sessionCookie == "rookery_session"),
    ("argon2id: the check verifies, refuses a wrong or missing hash, and hashes again at another cost",
      check settings salt salt_size "longenough" (some stored) == .right stored none
        && check settings salt salt_size "wrong one" (some stored) == .wrong (some stored)
        && check settings salt salt_size "longenough" none == .wrong none
        && check settings salt salt_size "longenough" (some storedOther) == .right storedOther (some stored)) ]

def tests : List (String × Bool) :=
  fixtures ++ migrations ++ posting ++ olderPages ++ expiry ++ signUpToApi ++ refusals ++ profiles
    ++ loggingOut ++ passwords

end Rookery.Check.RouterTests
