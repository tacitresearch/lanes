import Rookery
import Rookery.Live
import Lanes.Testing

/-!
# Model checks, the bridge, and rookery on PostgreSQL

The relay beside the store's model (`Lanes/Db/Model.lean`), with rookery's own transactions:
every order of a script's requests, each sent once those it waits for are answered, and in the
last scenario answers lost, a lost `COMMIT` taking effect late or never, and the process
restarting. Each claim is judged in every database the store may hold. Bounds are small enough
to reach: two accounts, one session, two failures, three posts kept, one follow, two posts a
window, timelines of two. Every `always` has `sometimes` witnesses beside it (rule 5.3).

The model gives each call one fresh id of its own, its request's number (`Db.ownIds`): the
session a log-in numbered 3 opens is session 3, and the post of request 6 is post 6.

Then the bridge, without a socket. Then, with `LANES_POSTGRES` set, rookery over HTTP on a real
PostgreSQL, killed and started again (`Rookery.Live`).
-/

namespace Rookery.Check

open Lanes Lanes.Db

def config : Config :=
  { maxAccounts := 2, maxSessions := 1, maxFailures := 2, maxPosts := 3, maxFollows := 1,
    maxPerWindow := 2, timelineMax := 2, window_s := 10, lockout_s := 10 }

def ann : Name := ⟨"ann", rfl⟩
def bob : Name := ⟨"bob", rfl⟩
def hi : Body := ⟨"hi", rfl⟩
def yo : Body := ⟨"yo", rfl⟩

/-- A request, numbered, and the requests whose answers it waits for. -/
abbrev Script := List (Nat × Ask × List Nat)

def at0 (r : Request) : Ask := { at_s := 0, request := r }

/-- The browser and the bot: the requests still to send, and what came back. -/
structure Client where
  toSend : Script
  answered : List (Nat × Response) := []
  failed : List Nat := []
  unknown : List Nat := []
  deriving DecidableEq, Hashable

instance : BEq Client := instBEqOfDecidableEq

def Client.ready (d : Client) (waits : List Nat) : Bool :=
  waits.all fun w => d.answered.any (·.1 == w) || d.failed.contains w || d.unknown.contains w

def client (script : Script) : Outside (Relay.sig Ask Response) Client where
  init := { toSend := script }
  allow d
    | .request n a =>
      match d.toSend.find? (·.1 == n) with
      | some (_, a', waits) =>
        if a' == a && d.ready waits then some { d with toSend := d.toSend.filter (·.1 != n) } else none
      | none => none
    | .store _ => none
  observe d
    | .answered n r => { d with answered := d.answered ++ [(n, r)] }
    | .failed n => { d with failed := d.failed ++ [n] }
    | .unknown n => { d with unknown := d.unknown ++ [n] }
    | .call _ => d

abbrev D := Client × Db.State Ask Response

def world (script : Script) :=
  (client script).both
    (Db.outside {} (handler config) (Db.Db.empty (schema config)) (Relay.port Ask Response)
      (Db.ownIds (handler config)))
    fun x => x matches .request ..

def samples (losses : Bool) (d : D) : List (Relay.In Ask Response) :=
  d.1.toSend.map (fun (n, a, _) => .request n a)
    ++ Db.samples (handler config) (Relay.port Ask Response) losses losses d.2 (Db.ownIds (handler config))

abbrev W := World (Relay.system Ask Response) D

/-! ## The claims, in every database the store may hold -/

def rowsOf {α : Type} (t : TableOf α) (db : Db.Db) : List α := (db.rows t.table.name).filterMap t.ofRow

def everyDb (w : W) (p : Db.Db → Bool) : Bool := w.driver.2.worlds.all fun world => p world.db

def someDb (w : W) (p : Db.Db → Bool) : Bool := w.driver.2.worlds.any fun world => p world.db

/-- Every bound of `Config` holds. -/
def bounded (db : Db.Db) : Bool :=
  let ms := rowsOf members db
  let sessions := rowsOf (Auth.Rows.Sessions.table config.sessions) db
  let attempts := rowsOf (Auth.Rows.Failures.table config.failures) db
  ms.length ≤ config.maxAccounts && ms.all fun m =>
    ((rowsOf posts db).filter (·.author == m.name)).length ≤ config.maxPosts
      && ((rowsOf follows db).filter (·.follower == m.name)).length ≤ config.maxFollows
      && (rowsOf windows db).all (·.count.toInt ≤ config.maxPerWindow)
      && (sessions.filter (·.user == m.name)).length ≤ config.maxSessions
      && attempts.all (·.failures.toInt ≤ config.maxFailures)

/-- No two posts have one id, and no two sessions: a call's id is given to one row. -/
def freshIds (db : Db.Db) : Bool :=
  let ids := (rowsOf posts db).map (·.id)
  let sessions := (rowsOf (Auth.Rows.Sessions.table config.sessions) db).map (·.id)
  ids.eraseDups.length == ids.length && sessions.eraseDups.length == sessions.length

/-- A member's posts are only ever its own: each post's author is a member. -/
def authored (db : Db.Db) : Bool :=
  (rowsOf posts db).all fun p => (rowsOf members db).any (·.name == p.author)

/-- A member has at most one API change remembered. -/
def oneKey (db : Db.Db) : Bool :=
  (rowsOf members db).all fun m =>
    ((rowsOf keys.rows db).filter fun (k, _) => k.startsWith (m.name ++ "/")).length ≤ 1

/-- Every API change remembered is under the key of its member's last: so a member has at most
one (`oneKey`), and the search can say so, since `oneKey` alone does not survive a sign-up beside
another's key. -/
def lastKey (db : Db.Db) : Bool :=
  (rowsOf keys.rows db).all fun (k, _) => (rowsOf members db).any fun m => k == keyOf m.name m.lastSeq

/-- `bob`'s API change of a later `seq` is remembered and the first one's is not: what `oneKey`
and `lastKey` hold of is reached (rule 5.3). -/
def replaced (db : Db.Db) : Bool :=
  (rowsOf members db).any fun m => m.name == bob.val && m.lastSeq > 1 &&
    (rowsOf keys.rows db).any (·.1 == keyOf m.name m.lastSeq) &&
    !(rowsOf keys.rows db).any (·.1 == keyOf m.name 1)

def answers (w : W) : List (Nat × Response) := w.driver.1.answered

def replyOf (w : W) (n : Nat) : Option Reply := ((answers w).find? (·.1 == n)).map (·.2.reply)

def always : List (Check.Property W) :=
  [ .always "every bound of Config holds, in every database the store may hold" (everyDb · bounded),
    .always "no two posts have one id, and no two sessions" (everyDb · freshIds),
    .always "every post's author is a member" (everyDb · authored),
    .always "a member has at most one API change remembered" (everyDb · oneKey),
    .always "every API change remembered is its member's last" (everyDb · lastKey) ]

def check (script : Script) (claims : List (Check.Property W)) (losses := false) (restarts := 0) :=
  Check.system (Relay.system Ask Response)
    { env := { mayRestart := restarts > 0 }, driver := (world script).driver (samples losses),
      maxRestarts := restarts }
    (always ++ claims) {}

/-! ## Scripts -/

def signUp (n : Name) (bot := false) : Ask := at0 (.signUp n "hash" bot)
def logIn (n : Name) (checked : Checked := .right "hash" none) (at_s : Int64 := 0) : Ask :=
  { at_s, request := .logIn n checked }
def wrong : Checked := .wrong (some "hash")
def web (n : Name) (session : Int64) (op : Action) (at_s : Int64 := 0) : Ask :=
  { at_s, request := .web n session op }
def api (n : Name) (seq : Int64) (op : Action) (token : Int64 := 1) : Ask :=
  at0 (.api n token seq op)

/-- Both sign up and log in (sessions 3 and 4); `bob` follows `ann`; `ann` posts twice (posts 6
and 7), deletes her first post; `bob` reads his timeline after the delete, and `ann`'s posts are
read; `bob` tries to delete `ann`'s second post. -/
def social : Script :=
  [ (1, signUp ann, []), (2, signUp bob, [1]), (3, logIn ann, [2]), (4, logIn bob, [3]),
    (5, web bob 4 (.follow ann), [4]), (6, web ann 3 (.post hi), [5]), (7, web ann 3 (.post yo), [6]),
    (8, web ann 3 (.delete 6), [7]), (9, web bob 4 .timeline, [8]), (10, at0 (.profile ann false), [8]),
    (11, web bob 4 (.delete 7), [8]) ]

def feedIds (r : Option Reply) : List Int64 :=
  match r with
  | some (.feed ps _) => ps.map (·.id)
  | _ => []

def socialClaims : List (Check.Property W) :=
  [ .always "a post deleted is in no read asked for after its delete was answered" fun w =>
      replyOf w 8 != some .deleted || (!(feedIds (replyOf w 9)).contains 6 && !(feedIds (replyOf w 10)).contains 6),
    .always "a member cannot delete another's post" fun w => replyOf w 11 != some .deleted,
    .sometimes "a timeline shows a post of another account" fun w => feedIds (replyOf w 9) == [7],
    .sometimes "a post is deleted" fun w => replyOf w 8 == some .deleted ]

/-- `bob`, a bot, gets a token and posts: once with `seq` 1, again with it, as a bot that retries;
an older `seq`; two more, the window full; another change with a used `seq`. -/
def bots : Script :=
  [ (1, signUp bob true, []), (2, logIn bob, [1]), (3, at0 (.newToken bob 2), [2]),
    (4, api bob 1 (.post hi), [3]), (5, api bob 1 (.post hi), [3]), (6, api bob 0 (.post yo), [4, 5]),
    (7, api bob 2 (.post yo), [4, 5]), (8, api bob 3 (.post yo), [7]), (9, api bob 3 (.follow ann), [8]),
    (10, api bob 4 .timeline (token := 2), [8]) ]

def botClaims : List (Check.Property W) :=
  [ .always "a change sent twice with one seq is acted on once" fun w =>
      everyDb w fun db => ((rowsOf posts db).filter (·.body == "hi")).length ≤ 1,
    .always "both are answered as the first was" fun w =>
      match replyOf w 4, replyOf w 5 with
      | some a, some b => a == b
      | _, _ => true,
    .always "an older seq is stale" fun w => (replyOf w 6).all (· == .stale),
    .always "another change with a used seq is refused" fun w => (replyOf w 9).all (· == .reused),
    .always "a token of another generation is refused" fun w => (replyOf w 10).all (· == .badToken),
    .sometimes "the window is full" fun w => replyOf w 8 == some .rateLimited,
    .sometimes "an API change is remembered under a later seq, the earlier one's forgotten" fun w =>
      someDb w replaced,
    .sometimes "a retry is answered as the first" fun w =>
      (replyOf w 4).isSome && replyOf w 4 == replyOf w 5 ]

/-- Two wrong passwords lock `ann`; the right one is refused while locked, and let in once the
lock's time has passed; a second log-in of `bob` closes his first session; a session is no key
to another account; a log-out ends a session. -/
def abuse : Script :=
  [ (1, signUp ann, []), (2, signUp bob, [1]), (3, logIn ann wrong, [2]), (4, logIn ann wrong, [3]),
    (5, logIn ann, [4]), (6, logIn ann (at_s := 20), [5]), (7, logIn bob, [6]), (8, logIn bob, [7]),
    (9, web bob 7 .timeline, [8]), (10, web ann 8 (.post hi), [8]), (11, web bob 8 .timeline, [9, 10]),
    (12, at0 (.logOut bob 8), [11]), (13, web bob 8 .timeline, [12]) ]

def abuseClaims : List (Check.Property W) :=
  [ .always "a locked account is refused, even the right password" fun w =>
      (replyOf w 5).all (· == .locked),
    .always "a log-in past maxSessions closes the oldest session" fun w =>
      replyOf w 8 == none || (replyOf w 9).all (· == .noSession),
    .always "a session is no key to another account" fun w => (replyOf w 10).all (· == .noSession),
    .always "a session closed is closed" fun w => (replyOf w 13).all (· == .noSession),
    .sometimes "a lock lifts after its time" fun w => replyOf w 6 == some (.loggedIn 6 20),
    .sometimes "a session is let in" fun w => (replyOf w 11).any fun | .feed _ _ => true | _ => false ]

/-- A post, its answer lost, sent again with its `seq`, while the process restarts. -/
def lost : Script :=
  [ (1, signUp bob true, []), (2, logIn bob, [1]), (3, at0 (.newToken bob 2), [2]),
    (4, api bob 1 (.post hi), [3]), (5, api bob 1 (.post hi), [4]) ]

def lostClaims : List (Check.Property W) :=
  [ .always "a change sent twice with one seq is acted on once, with lost answers and restarts" fun w =>
      everyDb w fun db => ((rowsOf posts db).filter (·.body == "hi")).length ≤ 1,
    .sometimes "an answer is lost" fun w => w.driver.2.worlds.any fun world => !world.lost.isEmpty,
    .sometimes "the retry is answered as a post" fun w => (replyOf w 5).any fun | .posted _ => true | _ => false ]

/-- `ann` logs in, and her hash is stored again as `new`. Then a log-in checked against the first
hash, whose transaction aborts, and one checked against the new one. -/
def stale : Script :=
  [ (1, signUp ann, []), (2, logIn ann (.right "hash" (some "new")), [1]), (3, logIn ann, [2]),
    (4, logIn ann (.right "new" none), [2]) ]

def staleClaims : List (Check.Property W) :=
  [ .always "a log-in checked against a hash no longer stored opens no session" fun w =>
      replyOf w 3 == none
        && everyDb w fun db => !(rowsOf (Auth.Rows.Sessions.table config.sessions) db).any (·.id == 3),
    .sometimes "such a log-in is sent" fun w =>
      !w.driver.1.toSend.any (·.1 == 3) && everyDb w fun db => (rowsOf members db).all (·.hash == "new"),
    .sometimes "a log-in checked against the hash stored is let in" fun w =>
      replyOf w 4 == some (.loggedIn 4 0) ]

/-! ## The bridge, without a socket -/

namespace Bridge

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
  request .post [path] ((cookie.map fun c => [("cookie", s!"{sessionCookie}={c}")]).getD [])
    ("&".intercalate (fields.map fun (k, v) => s!"{k}={v}"))

def apiPost (path : String) (body : String) (token : String) : Http.Request :=
  request .post ["api", path] [("authorization", s!"Bearer {token}")] body

def salt : ByteArray := ByteArray.mk (Array.replicate 16 7)

/-- As the server takes a request: `arrive`, then `prepare`, then `decode`. -/
def decoded (r : Http.Request) (stored : Option String := none) :
    Except Http.Response (Relay.In Ask Response) :=
  decode settings 9 (prepare settings (arrive settings salt stored r))

def asked (r : Http.Request) (stored : Option String := none) : Except Http.Response Request :=
  (decoded r stored).map fun | .request _ a => a.request | _ => .profile ⟨"x", rfl⟩ false

def same : Except Http.Response Request → Except Http.Response Request → Bool
  | .ok a, .ok b => a == b
  | .error a, .error b => a == b
  | _, _ => false

def status : Except Http.Response Request → Nat
  | .ok _ => 0
  | .error r => r.status

def contains (bytes : ByteArray) (text : String) : Bool :=
  (((String.fromUTF8? bytes).getD "").splitOn text).length > 1

/-- The hash stored at a cost, and the same password stored at another. -/
def stored : String := (settings.password.hash salt rfl "longenough").encode
def storedOther : String :=
  ({ settings.password with cost := { ops := 1, mem_kib := 16 } }.hash salt rfl "longenough").encode

/-- A pull of the timeline's stream with `ann`'s session 7, as the server hands it on, read at
`at_ms`. -/
def pullAt (at_ms : Nat) : Http.Request :=
  let head := request .get ["timeline", "events"] [("cookie", s!"{sessionCookie}={cookieOf ann 7}")] ""
  { Stream.tag (Stream.pull head 0 none) 3 with arrived_ms := at_ms }

/-- Pull `index` of the timeline's stream, whose last event was `after`. -/
def pullAfter (after : Option String) (index : Nat := 1) : Http.Request :=
  let head := request .get ["timeline", "events"] [("cookie", s!"{sessionCookie}={cookieOf ann 7}")] ""
  Stream.tag (Stream.pull head index after) 3

/-- The time a request is judged at in the system, in seconds. -/
def judgedAt (r : Http.Request) : Option Int64 :=
  match decoded r with
  | .ok (.request _ a) => some a.at_s
  | _ => none

/-- `ann`'s session 7, begun and last used at 1000, when its cookie was signed (`cookieOf`). -/
def opened : Db.Db :=
  match (Auth.Rows.Sessions.open Rookery.Check.config.sessions 7 "ann" 1000).run
      (Db.Db.empty (schema Rookery.Check.config)) with
  | .ok (_, db) => db
  | .error _ => {}

/-- The reply to a request taken as the server takes it, its transaction run on `opened`. -/
def replyOn (r : Http.Request) : Option Reply :=
  match decoded r with
  | .ok (.request id a) =>
    match (Rookery.run Rookery.Check.config a.at_s (Int64.ofNat id) a.request).run opened with
    | .ok (reply, _) => some reply
    | .error _ => none
  | _ => none

def gate : List (String × Bool) :=
  let other := request .get ["timeline"] [] ""
  [ ("gate: a pull of the timeline's stream whose last event is the fan-out's head is answered "
      ++ "nothing, without the store",
      (Web.pulled 5 (pullAfter (some "5"))).any fun r => Stream.part r == .nothing),
    ("gate: so is one whose last event is past the head, which another instance read first",
      (Web.pulled 5 (pullAfter (some "6"))).isSome),
    ("gate: one behind the head goes to the store", (Web.pulled 5 (pullAfter (some "4"))).isNone),
    ("gate: one that has had no event goes to the store", (Web.pulled 5 (pullAfter none)).isNone),
    ("gate: one whose last event is not a number goes to the store",
      (Web.pulled 5 (pullAfter (some "x"))).isNone),
    ("gate: the first pull of a stream goes to the store, whatever last event the client names",
      (Web.pulled 5 (pullAfter (some "999999999") 0)).isNone),
    ("gate: a pull of another path goes to the system", (Web.pulled 5 (Stream.tag (Stream.pull other 1 (some "9")) 3)).isNone),
    ("gate: a request that is not a pull goes to the system", (Web.pulled 5 other).isNone) ]

def tests : List (String × Bool) := gate ++
  let csrf := Auth.formToken settings.keys (sessionOf ann 7)
  let hello : Body := ⟨"hello", rfl⟩
  [ ("bridge: a session's cookie makes a request of its account, whatever the form says",
      same (asked (webPost "post" [("body", "hello"), ("csrf", csrf), ("name", "bob")]
          (some (cookieOf ann 7))))
        (.ok (.web ann 7 (.post hello)))),
    ("bridge: a cookie whose payload names another account does not verify",
      let forged := (cookieOf ann 7).replace ".7.ann" ".7.bob"
      same (asked (webPost "post" [("body", "hello"), ("csrf", csrf)] (some forged)))
        (.error notLoggedIn)),
    ("bridge: a form token of another session is refused",
      status (asked (webPost "post" [("body", "hello"),
        ("csrf", Auth.formToken settings.keys (sessionOf ann 8))] (some (cookieOf ann 7)))) == 403),
    ("bridge: an API token makes a request of its account and generation",
      same (asked (apiPost "post" "{\"text\": \"hello\", \"seq\": 4}" (apiToken settings bob 2 0)))
        (.ok (.api bob 2 4 (.post hello)))),
    ("bridge: an API token that does not verify is refused",
      status (asked (apiPost "post" "{\"text\": \"hello\", \"seq\": 4}"
        ((apiToken settings ann 2 0).replace ".2.ann" ".2.bob"))) == 401),
    ("bridge: a session cookie is no API token",
      status (asked (apiPost "post" "{\"text\": \"hello\", \"seq\": 4}" (cookieOf bob 2))) == 401),
    ("bridge: a change through the API carries its seq",
      status (asked (apiPost "post" "{\"text\": \"hello\"}" (apiToken settings bob 2 0))) == 400),
    ("bridge: a sign-up's password enters the system only as its hash, with a random salt",
      same (asked (webPost "signup" [("name", "ann"), ("password", "longenough")] none))
        (.ok (.signUp ann stored false))),
    ("bridge: a log-in's password is checked against the stored hash",
      same (asked (webPost "login" [("name", "ann"), ("password", "longenough")] none) (some stored))
          (.ok (.logIn ann (.right stored none)))
        && same (asked (webPost "login" [("name", "ann"), ("password", "wrong one")] none) (some stored))
          (.ok (.logIn ann (.wrong (some stored))))
        && same (asked (webPost "login" [("name", "ann"), ("password", "longenough")] none) none)
          (.ok (.logIn ann (.wrong none)))),
    ("bridge: a hash stored at another cost verifies, and is made again at the deployment's",
      same (asked (webPost "login" [("name", "ann"), ("password", "longenough")] none) (some storedOther))
        (.ok (.logIn ann (.right storedOther (some stored))))),
    ("bridge: a hash is read for a log-in only, and a log-in whose hash was not read is answered 503",
      let logIn := webPost "login" [("name", "ann"), ("password", "longenough")] none
      let unread (read : Db.Result (Option String)) : Nat :=
        match entered settings salt (some read) logIn with
        | .ok _ => 0
        | .error answer => answer.status
      hashToRead logIn == some "ann"
        && hashToRead (webPost "signup" [("name", "ann"), ("password", "longenough")] none) == none
        && unread (.failed .unavailable) == 503 && unread .unknown == 503
        && unread (.committed (some stored)) == 0),
    ("bridge: what enters the system holds no password, no cookie and no token",
      let prepared := prepare settings (arrive settings salt (some stored) (webPost "login"
        [("name", "ann"), ("password", "longenough")] (some (cookieOf ann 7))))
      let api := prepare settings (apiPost "post" "{}" (apiToken settings bob 2 0))
      !contains prepared.body "longenough" && !(prepared.headers.any (·.1 == "cookie"))
        && !(api.headers.any (·.1 == "authorization"))),
    ("bridge: a header the server writes that a client sends itself is dropped",
      let claimed := request .post ["api", "post"] [(verifiedToken, "2.bob")]
        "{\"text\": \"hello\", \"seq\": 4}"
      let checked := request .post ["login"] [(passwordChecked, "right hash")] "name=ann"
      status (asked claimed) == 401 && status (asked checked) == 500),
    ("bridge: a pull of the timeline's stream is judged at the time the server read it",
      judgedAt (pullAt 5000999) == some 5000 && judgedAt (pullAt 7000000) == some 7000),
    ("bridge: a pull read at the session token's expiry is refused, and one a second before is not",
      let expires_s := 1000 + settings.session_s
      status (asked (pullAt ((expires_s - 1) * 1000 + 999))) == 0
        && same (asked (pullAt (expires_s * 1000))) (.error notLoggedIn)),
    ("bridge: a pull read past the session row's idle lifetime is answered noSession",
      let ends_s := 1000 + Rookery.Check.config.idle_s
      (replyOn (pullAt ((ends_s - 1) * 1000))).any (fun | .feed _ _ => true | _ => false)
        && replyOn (pullAt (ends_s * 1000)) == some .noSession),
    ("bridge: a post too long is refused before it reaches the system",
      status (asked (webPost "post" [("body", String.ofList (List.replicate 281 'a')),
        ("csrf", csrf)] (some (cookieOf ann 7)))) == 200) ]

end Bridge

/-! ## Running them -/

def live : IO (List (String × Bool)) := do
  let some spec ← IO.getEnv "LANES_POSTGRES"
    | return ← Lanes.Testing.skip "rookery on PostgreSQL" .postgres
  let [host, portText] := spec.splitOn ":" | return [("LANES_POSTGRES is host:port", false)]
  let pg : Postgres.Client.Config :=
    { host, port := (portText.toNat?.getD 5432).toUInt16, sslmode := .disable,
      conn := { user := "lanes_trust", database := "lanes_test" } }
  let dir : System.FilePath := ".lake/live"
  if ← dir.pathExists then IO.FS.removeDirAll dir
  IO.FS.createDirAll dir
  Rookery.Live.run dir pg

/-- The invariant, tried from every small database that satisfies it, reachable or not. Columns
that no transaction decides by take one value. The bounds are 1, where the model check's are 2,
so that a database of two rows can already be at a bound: a third post in a window, or a second
failed log-in, is then a step from it. -/
def found (rows_max work_max : Nat) : Find.Report :=
  let config : Config := { config with
    maxPerWindow := 1, maxPerWindow_lt := by decide, maxFailures := 1, maxFailures_lt := by decide }
  let zero : List Value := [.int 0]
  let problem := Find.Problem.of (handler config)
    [{ name := "no window holds more than maxPerWindow posts", holds := WindowsWithin config },
      { name := "no account has more than maxFailures failed log-ins, and one with that many is locked",
        holds := FailuresBounded config },
      { name := "every API change remembered is its member's last", holds := fun db => lastKey db = true }]
    (schema config) (pools := { ints := [0, 1] }) (now_ms := [0])
    (only := [("members", [("hash", [.text "a"]), ("bot", [.bool true]), ("last_seq", zero), ("locked_at_s", zero)]),
      ("posts", [("body", [.text "a"]), ("posted_s", zero)]), ("windows", [("start_s", zero)]),
      ("counters", [("name", [.text "members"])]), ("api_keys", []),
      ("sessions", [("started_s", zero), ("used_s", zero)])])
    (isQuery := fun q => (queries config q).isSome)
  Find.Problem.run { problem with
    kinds := Sample.kinds Request, kind := fun q => Sample.kind q.request, rows_max, work_max }

/-- `lake exe rookeryCheck find` runs these alone (`Find.command`). -/
def searches : List Find.Search :=
  [{ name := "every transaction keeps the bounds, and each API change remembered its member's last", bounds := { rows_max := some 2, work_max := 300000 }
     run := fun b => found (b.rows_max.getD 2) b.work_max }]

def main (args : List String) : IO UInt32 := do
  if let some find := Find.command args searches then return ← find
  let json := Testing.wantsJson args
  let results : List (String × Check.Report W (Event (Relay.sig Ask Response))) :=
    [ ("posts, a follow, a timeline after a delete, a delete by another", check social socialClaims),
      ("a bot's token, a post retried with its seq, an older seq, the window full, a seq reused",
        check bots botClaims),
      ("a lock and its lifting, a session closed by another log-in, a session of another account",
        check abuse abuseClaims),
      ("a log-in checked against a hash stored again since", check stale staleClaims),
      ("a post retried with its seq, answers lost and the process restarting",
        check lost lostClaims (losses := true) (restarts := 1)) ]
  let checks := results.map fun (name, r) =>
    Testing.Result.check s!"rookery beside the store's model: {name}" r r.renderSystem
  unless json do
    for (name, r) in results do IO.println s!"== {name}\n{r.renderSystem}"
  Testing.report args (checks ++ searches.map (·.result) ++
    Testing.Result.tests Bridge.tests ++ Testing.Result.tests (← live))

end Rookery.Check

def main (args : List String) : IO UInt32 := Rookery.Check.main args
