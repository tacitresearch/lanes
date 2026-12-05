import Rookery.Web
import Tests.Model
import Lanes.Testing

/-! # Pure router loopback and Argon2id tests for rookery -/

namespace Rookery.Check

open Lanes Lanes.Db Lanes.Http Rookery

/-! ## The router and Argon2id helpers, without a socket -/

namespace RouterTests

open Rookery.Web Lanes.Http

def settings : Settings :=
  { keys := .of (.of "test key".toUTF8)
    password := { cost := { ops := 1, mem_kib := 8 }, pepper := "pepper".toUTF8 }
    origin := "http://127.0.0.1:8080", secure := false }

def cookieOf (name : Name) (session : Int64) : String := sessionToken settings name session 1000

def request (method : Method) (path : List String) (headers : List (String × String))
    (body : String) : Http.Request :=
  { method, path, headers := ("origin", settings.origin) :: headers, body := body.toUTF8 }

def webPost (path : String) (fields : List (String × String)) (cookie : Option String) :
    Http.Request :=
  request .post [path]
    (("content-type", "application/x-www-form-urlencoded")
      :: (cookie.map fun c => [("cookie", s!"{sessionCookie}={c}")]).getD [])
    ("&".intercalate (fields.map fun (k, v) => s!"{k}={v}"))

def apiPost (path : String) (body : String) (token : String) : Http.Request :=
  request .post ["api", path] [("authorization", s!"Bearer {token}")] body

def salt : ByteArray := ByteArray.mk (Array.replicate 16 7)

def asked (r : Http.Request) : Except Http.Response Ask :=
  match (Web.router settings).decide r with
  | .respond resp => .error resp
  | .query a _ | .liveQuery a _ _ | .txn a _ => .ok a

def same {α : Type} [DecidableEq α] : Except Http.Response α → Except Http.Response α → Bool
  | .ok a, .ok b => a == b
  | .error a, .error b => a == b
  | _, _ => false

def status {α : Type} : Except Http.Response α → Nat
  | .ok _ => 0
  | .error r => r.status

def contains (bytes : ByteArray) (text : String) : Bool :=
  (((String.fromUTF8? bytes).getD "").splitOn text).length > 1

/-- The hash stored at a cost, and the same password stored at another. -/
def stored : String := ((settings.password.hash salt rfl "longenough").map Auth.Phc.encode).getD ""
def storedOther : String :=
  (({ settings.password with cost := { ops := 1, mem_kib := 16 } }.hash salt rfl "longenough").map Auth.Phc.encode).getD ""

/-- A read of the timeline's live route with `ann`'s session 7, as the server hands it on, read at
`at_ms`. -/
def liveAt (at_ms : Nat) : Http.Request :=
  { request .get ["timeline", "live"] [("cookie", s!"{sessionCookie}={cookieOf ann 7}")] "" with arrived_ms := at_ms }

/-- `ann`'s session 7, begun and last used at 1000, when its cookie was signed (`cookieOf`). -/
def opened : Db.Db :=
  match (Auth.Rows.Sessions.open Rookery.Check.config.sessions 7 "ann" 1000).run
      (Db.Db.empty (schema Rookery.Check.config)) with
  | .ok (_, db) => db
  | .error _ => {}

def replyOn (r : Http.Request) : Option Reply :=
  match asked r with
  | .ok a =>
    match (Rookery.run Rookery.Check.config a.at_s 9 a.request).run opened with
    | .ok (reply, _) => some reply
    | .error _ => none
  | .error _ => none

def gate : List (String × Bool) :=
  [ ("live: the timeline's live route is a live query of the program, and leaves `ann`'s session row as it was",
      match (Web.router settings).decide (liveAt 1500000) with
      | .liveQuery a _ _ =>
        (program Rookery.Check.config).live a && ((queries Rookery.Check.config) a).isSome
          && match ((handler Rookery.Check.config).txnAt {} a).run opened with
            | .ok (_, db) => db == opened
            | .error _ => false
      | _ => false) ]

def tests : List (String × Bool) := gate ++
  let csrf := Auth.formToken settings.keys (sessionOf ann 7)
  let hello : Body := ⟨"hello", rfl⟩
  let lb0 := Http.RouterLoopback.start (Web.router settings) (handler Rookery.Check.config) opened
    (now_ms := 1500 * 1000)
  let (lb1, homeLoggedIn) := lb0.send { request .get [] [("cookie", s!"{sessionCookie}={cookieOf ann 7}")] "" with arrived_ms := 1500 * 1000 }
  let (lb2, css) := lb1.get Routes.style ()
  let (_, postedResp) := lb2.send { webPost "post" [("body", "hello"), ("csrf", csrf)] (some (cookieOf ann 7)) with arrived_ms := 1500 * 1000 }
  [ ("router: a session's cookie makes a request of its account, whatever the form says",
      same ((asked (webPost "post" [("body", "hello"), ("csrf", csrf), ("name", "bob")]
          (some (cookieOf ann 7)))).map (·.request))
        (.ok (.web ann 7 (.post hello)))),
    ("router: a cookie whose payload names another account does not verify",
      let forged := (cookieOf ann 7).replace ".7.ann" ".7.bob"
      status (asked (webPost "post" [("body", "hello"), ("csrf", csrf)] (some forged))) == 303),
    ("router: a form token of another session is refused",
      status (asked (webPost "post" [("body", "hello"),
        ("csrf", Auth.formToken settings.keys (sessionOf ann 8))] (some (cookieOf ann 7)))) == 403),
    ("router: an API token makes a request of its account and generation",
      same ((asked (apiPost "post" "{\"text\": \"hello\", \"seq\": 4}" (apiToken settings bob 2 0))).map (·.request))
        (.ok (.api bob 2 4 (.post hello)))),
    ("router: an API token that does not verify is refused",
      status (asked (apiPost "post" "{\"text\": \"hello\", \"seq\": 4}"
        ((apiToken settings ann 2 0).replace ".2.ann" ".2.bob"))) == 401),
    ("router: a session cookie is no API token",
      status (asked (apiPost "post" "{\"text\": \"hello\", \"seq\": 4}" (cookieOf bob 2))) == 401),
    ("router: a change through the API carries its seq",
      status (asked (apiPost "post" "{\"text\": \"hello\"}" (apiToken settings bob 2 0))) == 400),
    ("router: a sign-up's password enters the system only as its hash, with a random salt",
      same (hashSignUp settings salt rfl (webPost "signup" [("name", "ann"), ("password", "longenough")] none))
        (.ok (.signUp ann stored false))),
    ("router: a log-in's password is checked against the stored hash",
      same (checkLogIn settings salt rfl (.committed (some stored))
          (webPost "login" [("name", "ann"), ("password", "longenough")] none))
          (.ok (.logIn ann (.right stored none)))
        && same (checkLogIn settings salt rfl (.committed (some stored))
          (webPost "login" [("name", "ann"), ("password", "wrong one")] none))
          (.ok (.logIn ann (.wrong (some stored))))
        && same (checkLogIn settings salt rfl (.committed none)
          (webPost "login" [("name", "ann"), ("password", "longenough")] none))
          (.ok (.logIn ann (.wrong none)))),
    ("router: a hash stored at another cost verifies, and is made again at the deployment's",
      same (checkLogIn settings salt rfl (.committed (some storedOther))
          (webPost "login" [("name", "ann"), ("password", "longenough")] none))
        (.ok (.logIn ann (.right storedOther (some stored))))),
    ("router: a log-in whose stored hash read failed or is unknown is answered 503",
      let logIn := webPost "login" [("name", "ann"), ("password", "longenough")] none
      status (checkLogIn settings salt rfl (.failed .unavailable) logIn) == 503
        && status (checkLogIn settings salt rfl .unknown logIn) == 503),
    ("router: GET / full-SSRs the timeline with live region, static CSS has ETag, and loopback posts",
      homeLoggedIn.status == 200 && contains homeLoggedIn.body "data-lanes-live=\"/timeline/live\""
        && homeLoggedIn.header? "x-content-type-options" == some "nosniff"
        && css.status == 200 && (css.header? "etag").isSome
        && postedResp.status == 200 && contains postedResp.body "Posted #"),
    ("router: a read of the timeline's live route is judged at the time the server read it",
      ((asked (liveAt 5000999)).map (·.at_s)).toOption == some 5000
        && ((asked (liveAt 7000000)).map (·.at_s)).toOption == some 7000),
    ("router: a read of the live route at the session token's expiry is refused, and one a second before is not",
      let expires_s := 1000 + settings.session_s
      status (asked (liveAt ((expires_s - 1) * 1000 + 999))) == 0
        && status (asked (liveAt (expires_s * 1000))) == 303),
    ("router: a read of the live route past the session row's idle lifetime is answered noSession",
      let ends_s := 1000 + Rookery.Check.config.idle_s
      (replyOn (liveAt ((ends_s - 1) * 1000))).any (fun | .feed _ => true | _ => false)
        && replyOn (liveAt (ends_s * 1000)) == some .noSession),
    ("router: a post too long is refused before it reaches the system",
      status (asked (webPost "post" [("body", String.ofList (List.replicate 281 'a')),
        ("csrf", csrf)] (some (cookieOf ann 7)))) == 200),
    ("router: GET /login includes a CSRF token for logged-in users so /login and /signup do not 403",
      let (_, loginLoggedIn) := lb1.send
        { request .get ["login"] [("cookie", s!"{sessionCookie}={cookieOf ann 7}")] "" with arrived_ms := 1500 * 1000 }
      loginLoggedIn.status == 200 && contains loginLoggedIn.body s!"name=\"csrf\" value=\"{csrf}\""),
    ("router: delete refuses post ids >= 2^63 on both web and API",
      let big := toString (2 ^ 63)
      (deleteOp (webPost "delete" [("id", big), ("csrf", csrf)] (some (cookieOf ann 7)))).toOption.isNone
        && status (asked (apiPost "delete" s!"\{\"id\": {big}, \"seq\": 5}" (apiToken settings bob 2 0))) == 400) ]

end RouterTests


end Rookery.Check
