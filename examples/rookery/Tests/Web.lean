import Rookery.Migrations
import Tests.Fixtures

/-! # Rookery's router on a `Loopback`: each scenario a session of requests built from the typed
routes, each page read by what it means (`Testing.page`) -/

namespace Rookery.Check.RouterTests

open Lanes Lanes.Db Lanes.Http Rookery Rookery.Web
open Lanes.Testing (text shows setCookie page)
open Lanes.Testing.Html (Page Element)
open Http.Loopback (fetch peek)

/-- The flash cookie a response sets. -/
def flashOf (r : Http.Response) : Option String := setCookie (some r) settings.flash.cookie

/-- A page of `route` as ann's browser asks it, with the flash cookie `flash` when given. -/
def annPage {α β : Type} (route : Route α β) (a : α) (b : β) (flash : Option String := none)
    (arrived_ms : Nat := 0) : Http.Request :=
  { route.request a b (("origin", origin) :: cookies annCookie flash) with arrived_ms }

/-- The page's notice. -/
def noticeOf (p : Page) : Option String := (p.byId noticeId).map (·.text)

/-- The error of the form that submits to `route`. -/
def errorOf (p : Page) (route : Route Unit) : Option String := (p.formFor? route ()).bind errorIn

/-- The texts of the posts a page shows, in its order. -/
def bodies (p : Page) : List String :=
  (p.elements "article").filterMap fun a =>
    ((Lanes.Testing.Html.Node.elementsAll a.children).find? (·.tag == "p")).map (·.text)

/-- Each seeded database commits what it is meant to, and the hashes are Argon2id's. -/
def fixtures : IO (List (String × Bool)) := pure <|
  let signedUp (db : RookeryDb) (n : Name) (hash : PasswordHash) (kind : Kind) :=
    match seed? (signUpTxn config n hash kind) db with
    | .ok (.signedUp, db') => (db'.members.get n).any fun m => m.hash == hash && m.kind == kind
    | _ => false
  [ ("fixtures: every seeded database commits what it is meant to, and the hashes are Argon2id's",
      signedUp RookeryDb.empty ann stored .person
        && signedUp RookeryDb.empty ann storedOther .person
        && signedUp seededDb bob stored .bot
        && (seededDb.sessions.get 7).any (fun r => r.user == ann.val && r.started_s == 1000)
        && (withBob.members.get bob).any (·.kind == .bot)
        && (withBobSession.sessions.get 8).any (·.user == bob.val)
        && (match seed? (newTokenTxn config 1000 bob ⟨8⟩) withBobSession with
          | .ok (.open (.made ⟨1⟩), db) => (db.members.get bob).any (·.token == some ⟨1⟩)
          | _ => false)
        && (settings.password.hash salt salt_size "longenough").isSome) ]

/-- The pinned migrations make the schema the application declares. -/
def migrations : IO (List (String × Bool)) := pure <|
  [ ("migrations: they declare RookeryDb.schema, on PostgreSQL and SQLite",
      Lanes.Testing.migrationsDeclare Rookery.migrations RookeryDb.schema) ]

/-- A post through the form goes on to home (`303`) with its notice, shown once. -/
def posting : IO (List (String × Bool)) := pure <|
  (mkLoopback seededDb).session do
    let home ← fetch (annPage Routes.home () none)
    let css ← fetch stylesheet.request
    let posted ← fetch (asAnn Routes.post [("body", "hello")])
    let noticed ← fetch (annPage Routes.home () none (flashOf posted))
    let after ← fetch (annPage Routes.home () none)
    let long ← fetch (asAnn Routes.post [("body", String.ofList (List.replicate 281 'a'))])
    let control ← fetch (asAnn Routes.post [("body", "a\x00b")])
    let loneCr ← fetch (asAnn Routes.post [("body", "a\rb")])
    let lines ← fetch (asAnn Routes.post [("body", "line one\r\n\tline two")])
    let db ← peek (·.db)
    return [
      ("loopback: GET / shows a member's timeline in a region live on that page, not kept by a cache",
        home.status == 200 && home.header? "cache-control" == some "no-store"
          && home.header? "x-content-type-options" == some "nosniff"
          && page home fun p => ((p.byId timelineId).bind (·.attr? "data-lanes-live")) == some "/"),
      ("loopback: pages, redirects with flash and validation errors each forbid storage once",
        [home, posted, noticed, long].all fun r =>
          headerValues r.headers "cache-control" == ["no-store"] && (r.header? "etag").isNone),
      ("loopback: the stylesheet keeps its ETag and its own cache policy",
        css.status == 200 && (css.header? "etag").isSome && css.header? "cache-control" != some "no-store"),
      ("loopback: a post goes on to home (303) with its notice",
        posted.status == 303 && posted.header? "location" == some "/"
          && page noticed fun p => (noticeOf p).any (·.startsWith "Posted #")),
      ("loopback: the notice is shown once", page after fun p => (noticeOf p).isNone),
      ("loopback: a post over 280 characters is shown again (422), why beside its text, and not stored",
        long.status == 422
          && (page long fun p => errorOf p Routes.post == some "A post is at most 280 characters.")),
      ("loopback: a post with a NUL byte, or a carriage return not before a line feed, is refused (422), why beside its text",
        control.status == 422 && loneCr.status == 422
          && (page control fun p =>
            errorOf p Routes.post == some "A post has no control characters but tabs and line breaks.")),
      ("loopback: a post of lines as a browser's text box sends them (CRLF), and a tab, is stored as sent",
        lines.status == 303),
      ("loopback: of the four posts, the two within the rules are stored",
        (db.posts.rows.map (·.body.val)).toArray.qsort (· < ·) == #["hello", "line one\r\n\tline two"]) ]

/-- A page of older posts is a whole page, live on itself, its cursor kept. -/
def olderPages : IO (List (String × Bool)) := pure <|
  (mkLoopback seededDb (s := { settings with config := { config with timelineMax := 1 } })).session do
    discard <| fetch (asAnn Routes.post [("body", "one")])
    discard <| fetch (asAnn Routes.post [("body", "two")] (arrived_ms := 1501 * 1000))
    let db ← peek (·.db)
    let newest := (db.posts.rows.find? (·.body.val == "two")).map fun q =>
      ({ before_s := q.posted_s, before_id := q.id } : TimelineCursor)
    let olderHref := (newest.map fun c => Routes.home.linkWithParams () (some c)).getD ""
    let first ← fetch (annPage Routes.home () none)
    let older ← fetch (annPage Routes.home () newest)
    let after ← peek (·.db)
    return [
      ("loopback: a full home timeline shows its newest post, and links the older page inside its live region",
        page first fun p => bodies p == ["two"]
          && ((p.byId timelineId).map fun t =>
            (Lanes.Testing.Html.Node.elementsAll t.children).any (·.attr? "href" == some olderHref)) == some true),
      ("loopback: the older page shows the older post, and is live on itself",
        page older fun p => bodies p == ["one"]
          && ((p.byId timelineId).bind (·.attr? "data-lanes-live")) == some olderHref),
      ("loopback: reading the pages writes nothing", after == db) ]

/-- A session ends at its cookie's expiry and when idle too long. -/
def expiry : IO (List (String × Bool)) := pure <|
  let short : Web.Settings := { settings with config := { config with session_s := 100 } }
  let shortCookie := cookieOf ann 7 (s := short)
  let reqAt (ms : Nat) (cookie : String) := request Routes.home () none (some cookie) (arrived_ms := ms)
  let shows (lb : Loopback RookeryDb RookeryError Cmd) (r : Http.Request) :=
    page (lb.send r).2 fun p => (p.byId timelineId).isSome
  let ends_s := 1000 + config.idle_s
  [ ("loopback: a session cookie lets its member in until its expiry",
      shows (mkLoopback seededDb (s := short)) (reqAt (1099 * 1000 + 999) shortCookie)),
    ("loopback: a session cookie lets no one in at its expiry",
      !shows (mkLoopback seededDb (s := short)) (reqAt (1100 * 1000) shortCookie)),
    ("loopback: a session lets its member in until idle_s after its last use",
      shows (mkLoopback seededDb) (reqAt ((ends_s - 1) * 1000) (cookieOf ann 7))),
    ("loopback: a session idle for idle_s lets no one in",
      !shows (mkLoopback seededDb) (reqAt (ends_s * 1000) (cookieOf ann 7))) ]

/-- Sign up a bot, log in, take a token from the page, and post through the API with it. -/
def signUpToApi : IO (List (String × Bool)) := pure <|
  (mkLoopback RookeryDb.empty (now_ms := 2000 * 1000)).session do
    let up ← fetch (formPost Routes.signUp [("name", "bob"), ("password", "bob password"), ("bot", "yes")])
    let loginPage ← fetch (request Routes.login () () (headers := cookies none (flashOf up)))
    let short ← fetch (formPost Routes.signUp [("name", "cyd"), ("password", "short")])
    let taken ← fetch (formPost Routes.signUp [("name", "bob"), ("password", "bob password")])
    let loggedIn ← fetch (formPost Routes.logIn [("name", "bob"), ("password", "bob password")])
    let bobCookie := setCookie (some loggedIn) settings.session.cookieName
    let home ← fetch (request Routes.home () none bobCookie)
    let csrf := (formField home Routes.token "csrf").getD ""
    let made ← fetch (formPost Routes.token [("csrf", csrf)] bobCookie)
    let shown ← fetch (request Routes.home () none (headers := cookies bobCookie (flashOf made)))
    let token := (((Lanes.Testing.Html.parse (text shown)).bind (·.byId noticeId)).bind fun n =>
      (n.text.dropPrefix? "Authorization: Bearer ").map (·.toString)).getD ""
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
    let replaced ← fetch (formPost Routes.token [("csrf", csrf)] bobCookie)
    let afterNew ← fetch (apiCall Routes.timeline () none token)
    let bodies (f : Option FeedPage) := f.map (·.posts.map (·.body.val))
    return [
      ("loopback: a sign-up goes on to the log-in page (303) with its notice",
        up.status == 303 && up.header? "location" == some "/login"
          && page loginPage fun p => noticeOf p == some "Signed up. Log in."),
      ("loopback: a short password is refused (422), why beside the sign-up form's password",
        short.status == 422
          && page short fun p => errorOf p Routes.signUp == some "A password has at least 8 characters."),
      ("loopback: a taken name is refused (422), why beside the sign-up form's name",
        taken.status == 422 && page taken fun p => errorOf p Routes.signUp == some "That name is taken."),
      ("loopback: a log-in sets the session cookie and goes home",
        loggedIn.status == 303 && bobCookie.isSome && page home fun p => (p.byId timelineId).isSome),
      ("loopback: a bot's new token is shown once on the page it goes to",
        made.status == 303 && !token.isEmpty),
      ("loopback: the token the page shows posts through the API (201), with its typed reply",
        p1.status == 201 && (jsonOf p1 : Option ActReply).any (· matches .posted _)),
      ("loopback: a change retried with its seq is answered as recorded", retry.status == 201 && retry.body == p1.body),
      ("loopback: a seq used for another change is refused (422), and nothing is stored",
        reused.status == 422 && db₁.posts.size == 1),
      ("loopback: a later seq posts (201), and an earlier one is stale (409)",
        p2.status == 201 && stale.status == 409),
      ("loopback: the API's timeline pages by its cursor",
        bodies feed1 == some ["second", "first"] && (feed1.bind (·.next_cursor)).isSome
          && bodies feed2 == some []),
      ("loopback: a new token ends the one before it on every route of the API (401)",
        replaced.status == 303 && afterNew.status == 401) ]

/-- A person's account takes no API token. -/
def personToken : IO (List (String × Bool)) := pure <|
  let (lb, made) := (mkLoopback seededDb).send (asAnn Routes.token [])
  let annHome := ((mkLoopback seededDb).send (request Routes.home () none annCookie)).2
  let bobHome := ((mkLoopback withBobSession).send
    (request Routes.home () none (some (cookieOf bob 8 (kind := .bot))))).2
  [ ("loopback: a person's account is refused a token (422) on its home page, why its notice, and no token is stored",
      made.status == 422 && (lb.db.members.get ann).any (·.token == none)
        && page made fun p => noticeOf p == some "Only a bot's account takes an API token."),
    ("loopback: the home page offers a token to a bot's account and not to a person's",
      (page annHome fun p => (p.byId timelineId).isSome && (p.formFor? Routes.token ()).isNone)
        && page bobHome fun p => (p.byId timelineId).isSome && (p.formFor? Routes.token ()).isSome) ]

/-- What is refused before the database: a forged or replaced credential, a cross-origin form, a
form token of another session, a body that is not JSON, a wrong method. -/
def refusals : IO (List (String × Bool)) := pure <|
  let lb := mkLoopback withBob
  let lbBot := mkLoopback (seed (newTokenTxn config 1000 bob ⟨8⟩) withBobSession)
  let forged := String.ofList ((cookieOf ann 7).toList.set 0 (if (cookieOf ann 7).front == 'a' then 'b' else 'a'))
  let (lbForged, forgedResp) := lb.send (formPost Routes.post [("body", "hello"), ("csrf", annCsrf)] (some forged))
  let (lbBadCsrf, badCsrf) := lb.send (formPost Routes.post [("body", "hello"), ("csrf", csrfOf ann 8)] annCookie)
  let (lbCross, cross) := lb.send
    (formPost Routes.logIn [("name", "ann"), ("password", "longenough")] (sentFrom := "https://evil.example"))
  let hello := postBody (seqOf 4) ⟨"hello", rfl⟩
  let (_, apiCookie) := lbBot.send (apiCall Routes.post () () (cookieOf bob 8) hello)
  let (_, apiNoSeq) := lbBot.send (apiCall Routes.post () () (tokenOf bob 1) (Json.mkObj [("text", "hello")]))
  let untyped := apiCall Routes.post () () (tokenOf bob 1) hello
  let (lbNoType, apiNoType) := lbBot.send { untyped with headers := untyped.headers.filter (·.1 != "content-type") }
  let (_, apiTextPlain) := lbBot.send { untyped with headers := untyped.headers.map fun h =>
    if h.1 == "content-type" then (h.1, "text/plain") else h }
  let (_, methodNotAllowed) := lb.send { request Routes.post () () with method := .delete }
  let big : Nat := 2 ^ 63
  let (_, apiBigDel) := lbBot.send (apiCall Routes.delete () () (tokenOf bob 1)
    (Json.mkObj [("id", toJson big), ("seq", toJson (5 : Nat))]))
  [ ("loopback: a forged cookie lets no one in: to the log-in page, and nothing is stored",
      forgedResp.status == 303 && forgedResp.header? "location" == some "/login" && lbForged.db == lb.db),
    ("loopback: another session's form token is refused (403) before the database",
      badCsrf.status == 403 && lbBadCsrf.db == lb.db),
    ("loopback: a log-in from another origin is refused (403) before the database",
      cross.status == 403 && lbCross.db == lb.db),
    ("loopback: a session cookie is no API token (401)", apiCookie.status == 401),
    ("loopback: a body without its seq is refused (400)", apiNoSeq.status == 400),
    ("loopback: an API body with no Content-Type, or one that is not JSON, is refused (415) before the database",
      apiNoType.status == 415 && apiTextPlain.status == 415 && lbNoType.db == lbBot.db),
    ("loopback: a wrong HTTP method is answered 405 with Allow",
      methodNotAllowed.status == 405 && (methodNotAllowed.header? "allow").isSome),
    ("loopback: a post number of 2^63 or more is refused by the form and by the API body (400)",
      (Form.run deleteForm (asAnn Routes.delete [("id", toString big)])).toOption.isNone
        && apiBigDel.status == 400) ]

/-- A follow refused for an account that is there is answered on that account's profile, where
its button is, with why as the page's notice. -/
def followLimit : IO (List (String × Bool)) := pure <|
  let followees := (List.range maxFollowed).filterMap fun i => (Name.parse s!"m{i}").toOption
  let full := seed (followees.forM fun n => RookeryDb.followsRef.insert_ { follower := ann, followee := n })
    withBob
  let (_, refused) := (mkLoopback full).send (asAnn Routes.follow [("name", "bob")])
  [ ("loopback: a follow past the limit is refused (422) on the profile it was asked from, why its notice",
      followees.length == maxFollowed && refused.status == 422 && page refused fun p =>
        noticeOf p == some s!"You can follow at most {maxFollowed} accounts."
          && (p.elements "h1").any (·.text == "bob") && (p.formFor? Routes.follow ()).isSome) ]

/-- A profile shows the one button that changes whether its viewer follows it, and a follow goes
to that profile with its notice. -/
def profiles : IO (List (String × Bool)) := pure <|
  let zed : Name := ⟨"zed", rfl⟩
  let badPath : List String := ["u", "Not-A-Name"]
  (mkLoopback withBob).session do
    let before ← fetch (annPage Routes.profile bob none)
    let followed ← fetch (asAnn Routes.follow [("name", "bob")])
    let after ← fetch (annPage Routes.profile bob none (flashOf followed))
    let noAccount ← fetch (annPage Routes.profile zed none)
    let noName ← fetch { annPage Routes.profile bob none with path := badPath }
    let apiBob ← fetch (apiCall Routes.profile bob none "")
    let apiNoAccount ← fetch (apiCall Routes.profile zed none "")
    let followNobody ← fetch (asAnn Routes.follow [("name", "zed")])
    let followSelf ← fetch (asAnn Routes.follow [("name", "ann")])
    return [
      ("loopback: a profile shows Follow to a viewer who does not follow it",
        before.status == 200 && page before fun p =>
          (p.formFor? Routes.follow ()).isSome && (p.formFor? Routes.unfollow ()).isNone),
      ("loopback: a follow goes to that profile (303), which shows its notice and Unfollow",
        followed.status == 303 && followed.header? "location" == some "/u/bob"
          && page after fun p => noticeOf p == some "Following." && (p.formFor? Routes.unfollow ()).isSome
            && (p.formFor? Routes.follow ()).isNone),
      ("loopback: a profile no account has is answered 404, its page saying so",
        noAccount.status == 404 && shows noAccount "No such account."),
      ("loopback: a profile path that is no name matches no route (404)", noName.status == 404),
      ("loopback: the API answers a member's profile (200), and one no account has 404 in JSON",
        apiBob.status == 200 && apiNoAccount.status == 404
          && apiNoAccount.header? "content-type" == some "application/json"),
      ("loopback: a follow of no account is shown again (422), why beside the name, the name kept",
        followNobody.status == 422 && page followNobody fun p =>
          errorOf p Routes.follow == some "No such account."
            && ((p.formFor? Routes.follow ()).bind (·.field? "name")) == some "zed"),
      ("loopback: following oneself is refused (422) on one's own profile, why its notice",
        followSelf.status == 422 && page followSelf fun p =>
          noticeOf p == some "Your timeline has your own posts already.") ]

/-- A session logged out is logged out on every route, its cookie kept or not. -/
def loggingOut : IO (List (String × Bool)) := pure <|
  let lb := mkLoopback withBob
  let formToken (p : Page) (route : Route Unit) := (p.formFor? route ()).bind (·.field? "csrf")
  lb.session do
    let loginIn ← fetch (annPage Routes.login () ())
    let out ← fetch (asAnn Routes.logOut [])
    let db ← peek (·.db)
    let profileOut ← fetch (annPage Routes.profile bob none)
    let loginOut ← fetch (annPage Routes.login () ())
    let again ← fetch (formPost Routes.logIn [("name", "ann"), ("password", "longenough")])
    let stale ← fetch (formPost Routes.logIn [("name", "ann"), ("password", "longenough"), ("csrf", annCsrf)] annCookie)
    let failing : Loopback RookeryDb RookeryError Cmd := { lb with runQuery := fun _ _ _ => .failed .unavailable }
    let (_, loginFailing) := failing.send (annPage Routes.login () ())
    let (_, postFailing) := failing.send (asAnn Routes.post [("body", "hi")])
    let (lbLogInFailing, logInFailing) := failing.send
      (formPost Routes.logIn [("name", "ann"), ("password", "longenough"), ("csrf", annCsrf)] annCookie)
    return [
      ("loopback: the log-in page gives a member's forms their session's token",
        page loginIn fun p => formToken p Routes.logIn == some annCsrf),
      ("loopback: logging out closes the session (303)", out.status == 303 && db.sessions.get 7 == none),
      ("loopback: the live timeline's query answers no session once its session is logged out",
        (watchTimelineQuery config 1000 ann ⟨7⟩).runQuery {} seededDb matches .ok (.open _)
          && (watchTimelineQuery config 1000 ann ⟨7⟩).runQuery {} db matches .ok .noSession),
      ("loopback: after log-out the kept cookie's profile has no Follow and no form token",
        page profileOut fun p => (p.formFor? Routes.follow ()).isNone && !shows profileOut annCsrf),
      ("loopback: after log-out the log-in page has no Log out", page loginOut fun p => (p.formFor? Routes.logOut ()).isNone),
      ("loopback: a log-in with no cookie, and one with the closed session's, both log in (303)",
        again.status == 303 && stale.status == 303),
      ("loopback: with the store failing, GET /login is served (200) as to no one",
        loginFailing.status == 200),
      ("loopback: with the store failing, a member's post and a log-in are 503, nothing committed",
        postFailing.status == 503 && logInFailing.status == 503
          && lbLogInFailing.commits == failing.commits) ]

/-- Passwords: a log-in rehashes a hash of another cost, and checks only the stored hash. -/
def passwords : IO (List (String × Bool)) := pure <|
  let (lbRehash, rehashed) := (mkLoopback (seed (signUpTxn config ann storedOther .person))
    (now_ms := 3000 * 1000)).send (formPost Routes.logIn [("name", "ann"), ("password", "longenough")])
  let strict : Web.Settings := { settings with config := { config with minPassword := 40 } }
  let (_, strictLogIn) := (mkLoopback seededDb (s := strict)).send
    (formPost Routes.logIn [("name", "ann"), ("password", "longenough")])
  let (_, wrong) := (mkLoopback seededDb).send
    (formPost Routes.logIn [("name", "ann"), ("password", "not it at all")])
  [ ("loopback: a log-in rehashes a stored hash of another cost",
      rehashed.status == 303 && (lbRehash.db.members.get ann).map (·.hash) == some stored),
    ("loopback: a password rule raised after sign-up locks no member out", strictLogIn.status == 303),
    ("loopback: a wrong password is shown again (422), why beside the log-in form's password",
      wrong.status == 422 && page wrong fun p => errorOf p Routes.logIn == some "Wrong name or password."),
    ("cookie: the session cookie is __Host- when served over https, so no sibling subdomain sets it",
      { settings with origin := "https://rookery.example" }.session.cookieName == "__Host-rookery_session"
        && settings.session.cookieName == "rookery_session"),
    ("argon2id: the check verifies a right password", check settings salt salt_size "longenough" (some stored) == .right stored none),
    ("argon2id: the check refuses a wrong password",
      check settings salt salt_size "wrong one" (some stored) == .wrong (some stored)),
    ("argon2id: the check refuses a name with no account", check settings salt salt_size "longenough" none == .wrong none),
    ("argon2id: the check hashes a right password again at the deployment's cost",
      check settings salt salt_size "longenough" (some storedOther) == .right storedOther (some stored)) ]

/-- A request from the IPv4 address `10.0.0.<octet>`. -/
def fromAddr (octet : Fin 256) (r : Http.Request) : Http.Request :=
  { r with peerAddr := some (.v4 ⟨0x0a000000 + octet.val, by omega⟩) }

/-- A log-in as `name` with `password`, from `10.0.0.<octet>` (none given: no address), at `ms`. -/
def logInFrom (octet? : Option (Fin 256)) (password : String) (ms : Nat := 1500 * 1000)
    (name := "ann") : Http.Request :=
  let r := formPost Routes.logIn [("name", name), ("password", password)] (arrived_ms := ms)
  (octet?.map (fromAddr · r)).getD r

/-- Failed log-ins lock out the visitor that made them, by its address, until its window of
`lockout_s` ends, and no one else: a visitor guessing at a member's password does not lock the
member out, and a right password of its own resets nothing. -/
def lockout : IO (List (String × Bool)) := pure <|
  let at_ms : Nat := 1500 * 1000
  let windowEnd := at_ms + config.lockout_s * 1000
  (mkLoopback withBob).session do
    let wrong ← fetch (logInFrom (some 1) "not it at all")
    let noAccount ← fetch (logInFrom (some 1) "longenough" (name := "zed"))
    let locked ← fetch (logInFrom (some 1) "longenough")
    let other ← fetch (logInFrom (some 2) "longenough")
    let held ← fetch (logInFrom (some 1) "longenough" (windowEnd - 1000))
    let lifted ← fetch (logInFrom (some 1) "longenough" windowEnd)
    -- Between guesses at ann's password, a log-in to an account of the guesser's own.
    let guess ← fetch (logInFrom (some 3) "not it at all")
    let own ← fetch (logInFrom (some 3) "longenough" (name := "bob"))
    let again ← fetch (logInFrom (some 3) "not it either")
    let afterOwn ← fetch (logInFrom (some 3) "longenough")
    -- With no address known, the name is counted: two failures at bob's lock out no one else.
    let noAddr₁ ← fetch (logInFrom none "wrong" (name := "bob"))
    let noAddr₂ ← fetch (logInFrom none "wrong" (name := "bob"))
    let noAddrBob ← fetch (logInFrom none "longenough" (name := "bob"))
    let noAddrAnn ← fetch (logInFrom none "longenough")
    return [
      ("loopback: a wrong password, and a name with no account, each count against the visitor",
        wrong.status == 422 && noAccount.status == 422),
      ("loopback: at maxFailures the visitor is locked out (429), its right password refused, why beside the name",
        locked.status == 429 && page locked fun p =>
          errorOf p Routes.logIn == some "Too many failed log-ins. Try again later."),
      ("loopback: another visitor logs the same member in while the first is locked out (303)",
        other.status == 303),
      ("loopback: the lock holds one second before its window ends, and lifts at its end",
        held.status == 429 && lifted.status == 303),
      ("loopback: a log-in to the guesser's own account between guesses resets nothing: the next is locked out (429)",
        guess.status == 422 && own.status == 303 && again.status == 422 && afterOwn.status == 429),
      ("loopback: with no address known, failures count against the name logged in as, and lock out no other",
        noAddr₁.status == 422 && noAddr₂.status == 422 && noAddrBob.status == 429
          && noAddrAnn.status == 303) ]

/-- The failures table holds at most `maxVisitors` visitors: one more with no row is refused before
its password is used (`503`), one it holds is counted as before, and the prune of windows run out
makes room. -/
def visitorCap : IO (List (String × Bool)) := pure <|
  let two : Web.Settings := { settings with config := { config with maxVisitors := 2 } }
  let at_ms : Nat := 1500 * 1000
  let windowEnd := at_ms + config.lockout_s * 1000
  let lb := mkLoopback seededDb (s := two)
  lb.session do
    let first ← fetch (logInFrom (some 1) "wrong")
    let atBound ← fetch (logInFrom (some 2) "wrong")
    let held ← peek (·.db.failures.size)
    let pastBound ← fetch (logInFrom (some 3) "longenough")
    let known ← fetch (logInFrom (some 1) "longenough")
    let size ← peek (·.db.failures.size)
    let prune (lb : Loopback RookeryDb RookeryError Cmd) :=
      { lb with db := seed (pruneFailures (Int64.ofNat (windowEnd - config.lockout_s * 1000 + 1000))) lb.db
                now_ms := windowEnd }
    let pruned ← peek fun lb => (prune lb).db
    let afterPrune ← peek fun lb => ((prune lb).send (logInFrom (some 3) "longenough" windowEnd)).2
    return [
      ("loopback: the failures table takes visitors up to maxVisitors", first.status == 422
        && atBound.status == 422 && held == 2),
      ("loopback: one visitor past maxVisitors is refused (503), its right password unused, why as the notice",
        pastBound.status == 503 && page pastBound fun p =>
          noticeOf p == some "Too many log-ins are failing just now. Try again later."),
      ("loopback: a visitor the full table holds logs in, and the table holds no more",
        known.status == 303 && size == 2),
      ("loopback: the prune of windows run out empties the table, and the visitor past it logs in",
        pruned.failures.size == 0 && afterPrune.status == 303) ]

/-- A visitor is its IPv4 address, or its IPv6 address's `/64`; an IPv4-mapped address is its
IPv4 address. -/
def visitors : IO (List (String × Bool)) := pure <|
  let v6 (n : Nat) (h : n < 2 ^ 128 := by decide) := Visitor.ofAddr (.v6 ⟨n, h⟩)
  [ ("visitor: no known address keeps the username key", (Visitor.name ann).key == "@ann"),
    ("visitor: the adjacent IPv6 network has its own key",
      (v6 0x20010db8000000010000000000000001).key == "2001:db8:0:1::/64"),
    ("visitor: two addresses of one IPv6 /64 are one visitor, and of two are two",
      (v6 (0x20010db8000000000000000000000001)).key == (v6 0x20010db800000000ffffffffffffffff).key
        && (v6 0x20010db8000000000000000000000001).key != (v6 0x20010db8000000010000000000000001).key
        && (v6 0x20010db8000000000000000000000001).key == "2001:db8::/64"),
    ("visitor: an IPv4-mapped IPv6 address is its IPv4 address",
      (v6 0x00000000000000000000ffff0a000001).key == (Visitor.ofAddr (.v4 ⟨0x0a000001, by decide⟩)).key
        && (v6 0x00000000000000000000ffff0a000001).key == "10.0.0.1") ]

/-- No cache keeps a page, a profile to no one and one no account has included. -/
def caching : IO (List (String × Bool)) := pure <|
  let lb := mkLoopback withBob
  let anonymous := (lb.send (request Routes.profile bob none)).2
  let missing := (lb.send (request Routes.profile ⟨"zed", rfl⟩ none)).2
  [ ("loopback: a profile asked by no one, and one no account has (404), are kept by no cache",
      anonymous.status == 200 && anonymous.header? "cache-control" == some "no-store"
        && missing.status == 404 && missing.header? "cache-control" == some "no-store") ]

/-- The sessions `ann` holds after three log-ins at seconds 1, 2 and 3, under ids 1, 2 and 3, with
`maxSessions := 2`. -/
def afterThree : TableMap Int64 Auth.Rows.SessionRow :=
  let two : Config := { config with maxSessions := 2 }
  ([1, 2, 3].foldl (fun db (k : Nat) =>
    seed (openSessionTxn two (Int64.ofNat k) ann) db (firstId := k))
    (seed (signUpTxn two ann stored .person))).sessions

/-- A log-in past `maxSessions` closes the oldest session. -/
def sessionLimit : IO (List (String × Bool)) := pure <|
  [ ("rookery: a log-in past maxSessions closes the oldest session and keeps the newer ones",
      (afterThree.get 1).isNone && (afterThree.get 2).isSome && (afterThree.get 3).isSome) ]

/-- An occupied drawn id aborts `.retry .idCollision` fail-closed without closing sessions or
advancing the rate-limit window. -/
def collisionFailsClosed : IO (List (String × Bool)) := pure <|
  let two : Config := { config with maxSessions := 2 }
  let dbSess := [1, 2].foldl (fun db (k : Nat) =>
    seed (openSessionTxn two (Int64.ofNat k) ann) db (firstId := k))
    (seed (signUpTxn two ann stored .person))
  let sessCollides :=
    match (openSessionTxn two 3 ann).run {} (fun _ => 1) 0 dbSess with
    | .error (.retry .idCollision) =>
      (dbSess.sessions.get 1).isSome && (dbSess.sessions.get 2).isSome
    | _ => false
  let dbPost := seed (postTxn config 10 ann ⟨"first", rfl⟩)
    (seed (signUpTxn config ann stored .person)) (firstId := 7)
  let postCollides :=
    match (postTxn config 11 ann ⟨"dup", rfl⟩).run {} (fun _ => 7) 0 dbPost with
    | .error (.retry .idCollision) =>
      (dbPost.posts.get (ann, 7)).map (·.body.val) == some "first"
        && (dbPost.windows.get ann).map (·.count) == some 1
    | _ => false
  [ ("rookery: openSessionTxn aborts idCollision on an occupied id without closing sessions",
      sessCollides),
    ("rookery: postTxn aborts idCollision on an occupied id without advancing the rate-limit window",
      postCollides) ]

/-- The router's tests in `Loopback`, and the pure checks beside them. -/
def tests : List (IO (List (String × Bool))) :=
  [fixtures, migrations, posting, olderPages, expiry, signUpToApi, personToken, refusals, profiles,
    followLimit, loggingOut, passwords, lockout, visitorCap, visitors, caching, sessionLimit,
    collisionFailsClosed]

end Rookery.Check.RouterTests
