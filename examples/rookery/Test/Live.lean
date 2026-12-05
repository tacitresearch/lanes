import Rookery.Serve
import Lanes.Services.Postgres
import Lanes.Testing

/-!
rookery over HTTP on PostgreSQL, as a browser and a bot use it: `rookery` started as a process
on a port of its own, on tables that hold nothing, a person and a bot signed up, posts made,
followed and read in timelines, a post deleted, a bot's post retried, the rate limit reached, a
log-out; then the process killed with SIGKILL and started again, with everything as it was. Then
started at another Argon2id cost, after which a log-in stores the password's hash again at that
cost; and with a short lock, which five wrong passwords close and time lifts. Also what must be
refused: a delete of another account's post, a token that does not verify, a form without its
token. A person is a `Testing.Browser`; the bot calls the API with `Http.Client.fetch`.

It needs `lake build` first (it starts `.lake/build/bin/rookery`) and `LANES_POSTGRES`.
-/

open Lanes Lanes.Http Lanes.Testing Std Std.Async

namespace Rookery.Live

/-- The origin pages are served from, as the process is told it. Its port is the system's
choice, so the origin is a name of its own. -/
def origin : String := "http://rookery.test"

def sessionCookie : String := "rookery_session"

def api (port : UInt16) (method : Method) (p : String) (token : String) (body : String := "") :
    IO Http.Response :=
  Http.Client.fetch port
    { method, path := segments p
      headers := [("Authorization", s!"Bearer {token}"), ("Content-Type", "application/json")]
      body := body.toUTF8 }

def body (r : Http.Response) : String := text (some r)

def contains (s part : String) : Bool :=
  (s.splitOn part).length > 1

def hxRedirect (r : Option Http.Response) : Option String :=
  r.bind (·.headers.lookup "hx-redirect")

/-- A new browser at the site on `port`. -/
def browser (port : UInt16) : IO Browser := Browser.new port origin

/-- Whether the browser is logged in after the log-in form: its session cookie is set. -/
def logIn (b : Browser) (name password : String) : Async Bool := do
  discard <| b.post ["login"] [("name", name), ("password", password)]
  return (← b.cookie sessionCookie).isSome

def signUp (b : Browser) (name password : String) (bot := false) : Async Bool := do
  let up ← b.post ["signup"]
    ([("name", name), ("password", password)] ++ if bot then [("bot", "yes")] else [])
  return shows up "Signed up" && (← logIn b name password)

/-- What the browser shows after a form of the home page is sent, as its button sends it, with
the page's form token. -/
def send (b : Browser) (p : String) (fields : List (String × String)) : Async String := do
  return text (← b.submit (← b.get []) (segments p) fields)

def get (b : Browser) (p : String) : Async String := do
  return text (← b.get (segments p))

/-- The token a page shows after `New token`. -/
def tokenOf (fragment : String) : Option String :=
  match fragment.splitOn "Bearer " with
  | [_, rest] => (rest.splitOn "<").head?
  | _ => none

/-- The timeline's live route, as the browser's `lanesLive` reads it, with the session's cookie. -/
def timelineLive (b : Browser) : IO Http.Response := do
  let cookie := ((← b.cookie sessionCookie).map fun c => [("cookie", s!"{sessionCookie}={c}")]).getD []
  Http.Client.fetch b.port { method := .get, path := ["timeline", "live"], headers := cookie }

/-- The live stream of `token`, as `lanesLive` opens it, with the session's cookie, until it says
`changed`; `watching` runs once the stream watches. -/
def watchLive (b : Browser) (token : String) (watching : Async Unit) (timeout_ms : Nat := 10000) :
    IO (List Sse.Event) := do
  let cookie := ((← b.cookie sessionCookie).map fun c => [("cookie", s!"{sessionCookie}={c}")]).getD []
  Http.Client.events b.port
    { method := .get, path := Http.Live.streamPath, query := [("w", token)], headers := cookie }
    (fun es => es.any (·.event == some "changed")) timeout_ms
    (onEvent := fun e => if e.event == some "watching" then watching else pure ())

abbrev Process := IO.Process.Child { stdin := .null, stdout := .piped, stderr := .piped }

/-- The port in the line `rookery listening on http://<host>:<port>`. -/
def portOf (line : String) : Option UInt16 :=
  ((line.trimAscii.toString.splitOn ":").getLast?.bind String.toNat?).map (·.toUInt16)

/-- `rookery` on the database, on a port the system chose, with a cost of Argon2id in KiB and a
lock of `lockout_s`, the port it says it listens on, and the first line it writes to standard
error, which says how it serves. It says so once it listens; `none`, and the process killed, if
it says nothing within a minute. -/
def start (dir : System.FilePath) (pg : Postgres.Client.Config) (mem_kib : Nat := 1000)
    (lockout_s : Nat := 300) : Async (Option (Process × UInt16 × String)) := do
  let child : Process ← IO.Process.spawn
    { cmd := ".lake/build/bin/rookery"
      args := #["0", (dir / "rookery.secrets").toString, toString mem_kib, "2", toString lockout_s]
      env := #[("PGHOST", some pg.host), ("PGPORT", some (toString pg.port)),
        ("PGUSER", some pg.conn.user), ("PGDATABASE", some pg.conn.database),
        ("PGSSLMODE", some "disable"), ("PGPASSWORD", none), ("ROOKERY_ORIGIN", some origin)]
      stdin := .null, stdout := .piped, stderr := .piped }
  let line ← IO.asTask (prio := .dedicated) child.stdout.getLine
  let first ← IO.Promise.new
  discard <| IO.asTask (prio := .dedicated) do
    first.resolve (← child.stderr.getLine)
    -- Read to the end, so that the process never waits on a full pipe.
    repeat
      if (← child.stderr.getLine).isEmpty then break
  let said ← Async.race (some <$> await line) (do Async.sleep 60000; return none)
  match (said.bind (·.toOption)).bind portOf with
  | some port =>
    let how ← Async.race (some <$> await first.result!) (do Async.sleep 5000; return none)
    return some (child, port, how.getD "")
  | none => child.kill; return none

def stop (p : Process) : IO Unit := do
  p.kill
  discard p.wait

/-- The post ids in a timeline fragment, in order. -/
def ids (page : String) : List Nat :=
  ((page.splitOn " · #").drop 1).filterMap fun rest => (rest.takeWhile Char.isDigit).toNat?

/-- The number after `mark` in a text: a post's id, which the store gave, so the test reads it. -/
def numberAfter (mark text : String) : Nat :=
  (((text.splitOn mark)[1]?.map fun rest => rest.takeWhile Char.isDigit).bind (·.toNat?)).getD 0

/-- A timeline orders the posts of one second by id, and ids are not in the order of time. So a
post that must show as the newer one is made in a later second. -/
def nextSecond : Async Unit := Async.sleep 1100

/-- The hash stored for a name. -/
def storedHash (pg : Postgres.Client.Config) (name : String) : Async (Option String) := do
  let pool ← Postgres.Pool.new pg
  let store : Postgres.Typed.Driver String (Option String) :=
    { pool, handler := Serve.hashOf }
  let res ← store.call name
  pool.close
  match res with
  | .committed h => return h
  | _ => return none

def run (dir : System.FilePath) (pg : Postgres.Client.Config) : IO (List (String × Bool)) := Lanes.block do
  let errors ← Postgres.Typed.reset pg (schema {}) ["0001_rookery.sql", "0002_drop_timeline_events.sql"] [{}]
  unless errors.isEmpty do return [(s!"live: the tables are dropped: {errors}", false)]
  let some (server, port, served) ← start dir pg | return [("live: rookery starts", false)]
  let ann ← browser port
  let bob ← browser port
  unless ← signUp ann "ann" "ann password" do stop server; return [("live: ann signs up", false)]
  unless ← signUp bob "bob" "bob password" (bot := true) do
    stop server; return [("live: bob signs up", false)]
  let first ← send ann "/post" [("body", "hello, rookery")]
  nextSecond
  let second ← send ann "/post" [("body", "a second post <b>escaped</b>")]
  let (a, b) := (numberAfter "Posted #" first, numberAfter "Posted #" second)
  let follows ← send bob "/follow" [("name", "ann")]
  let bobTimeline ← get bob "/timeline"
  let issued ← send bob "/token" []
  let some token := tokenOf issued | stop server; return [("live: bob gets a token", false)]
  -- The live route as it is; once its stream watches, bob posts, and the stream says it changed.
  let posted ← IO.mkRef (none : Option (Http.Response × Http.Response))
  nextSecond
  let before ← timelineLive bob
  let watchToken := (before.header? Http.Live.tokenHeader).getD ""
  let stolen ← Http.Client.events port
    { method := .get, path := Http.Live.streamPath, query := [("w", watchToken)] }
    (fun es => !es.isEmpty) 5000
  let events ← watchLive bob watchToken do
    if (← posted.get).isNone then
      let beep ← api port .post "/api/post" token "{\"text\": \"beep\", \"seq\": 1}"
      let retried ← api port .post "/api/post" token "{\"text\": \"beep\", \"seq\": 1}"
      posted.set (some (beep, retried))
  let some (beep, retried) ← posted.get | stop server; return [("live: bob posts", false)]
  let c := numberAfter "\"id\":" (body beep)
  let after ← timelineLive bob
  discard <| send ann "/follow" [("name", "bob")]
  let annTimeline ← get ann "/timeline"
  let deleted ← send ann "/delete" [("id", toString a)]
  let bobAfterDelete ← get bob "/timeline"
  let annProfile ← api port .get "/api/u/ann" token
  let notHers ← api port .post "/api/delete" token s!"\{\"id\": {b}, \"seq\": 2}"
  let annStill ← get bob "/timeline"
  nextSecond
  let more ← api port .post "/api/post" token "{\"text\": \"boop\", \"seq\": 3}"
  let d := numberAfter "\"id\":" (body more)
  let limited ← api port .post "/api/post" token "{\"text\": \"one too many\", \"seq\": 4}"
  let reused ← api port .post "/api/post" token "{\"text\": \"another\", \"seq\": 4}"
  let stale ← api port .post "/api/post" token "{\"text\": \"old\", \"seq\": 2}"
  let forged ← api port .get "/api/timeline" (String.ofList (token.toList.set 0
    (if token.front == 'f' then 'e' else 'f')))
  let noToken ← ann.post ["post"] [("body", "no form token")]
  let beforeKill ← get bob "/timeline"
  -- A browser that kept ann's cookie after she logged out.
  let kept ← browser port
  if let some c ← ann.cookie sessionCookie then kept.keep { name := sessionCookie, value := c }
  let loggedOut ← ann.submit (← ann.get []) ["logout"]
  let afterLogOut ← kept.get ["timeline"]
  stop server
  -- Killed, and started again at another cost: everything is in the database.
  let firstHash ← storedHash pg "ann"
  let some (again, port, _) ← start dir pg (mem_kib := 2000)
    | return [("live: rookery starts again", false)]
  let bobAgain ← get (bob.at port) "/timeline"
  let annAgain ← logIn (ann.at port) "ann" "ann password"
  let secondHash ← storedHash pg "ann"
  let annStillOut ← (kept.at port).get ["timeline"]
  let taken ← (← browser port).post ["signup"] [("name", "ann"), ("password", "another one")]
  let retriedAgain ← api port .post "/api/post" token "{\"text\": \"beep\", \"seq\": 1}"
  stop again
  -- A lock of two seconds: five wrong passwords close it, the right one is refused, time lifts it.
  let some (locking, port, _) ← start dir pg (mem_kib := 2000) (lockout_s := 2)
    | return [("live: rookery starts with a short lock", false)]
  let guess ← browser port
  for _ in [0:5] do discard <| guess.post ["login"] [("name", "ann"), ("password", "wrong guess")]
  let whileLocked ← guess.post ["login"] [("name", "ann"), ("password", "ann password")]
  Async.sleep 2100
  let afterLock ← logIn guess "ann" "ann password"
  stop locking
  return [
    ("live: rookery, its timeline's live route among it, is served on loops",
      served.startsWith "lanes: serving on " && served.trimAscii.toString.endsWith " loops"),
    ("live: ann posts twice, each under an id of its own", 0 < a && 0 < b && a != b),
    ("live: bob follows ann and sees her posts, newest first",
      contains follows "Following" && ids bobTimeline == [b, a]),
    ("live: a post's text is escaped", contains bobTimeline "&lt;b&gt;escaped&lt;/b&gt;"),
    ("live: bob, a bot, posts through the API with a token", beep.status == 201),
    ("live: bob's timeline on its live route shows it; once bob posts, its stream says it changed, and it shows his post",
      ids (body before) == [b, a] && events.any (·.event == some "changed") && ids (body after) == [c, b, a]),
    ("live: another client without bob's session cannot open bob's watch stream",
      stolen.any (·.event == some "denied")),
    ("live: a post retried with the same seq is posted once, with the same id",
      retried.status == 201 && body retried == body beep && 0 < c && ![a, b].contains c),
    ("live: ann follows bob and sees his post with hers", ids annTimeline == [c, b, a]),
    ("live: ann deletes her first post", contains deleted "Deleted"),
    ("live: the deleted post is in no timeline and no read",
      ids bobAfterDelete == [c, b] && !contains (body annProfile) s!"\"id\":{a},"),
    ("live: bob cannot delete ann's post", notHers.status == 404 && ids annStill == [c, b]),
    ("live: the rate limit holds: two posts a window, the third refused",
      more.status == 201 && limited.status == 429),
    ("live: a seq used for another post is refused", reused.status == 422),
    ("live: an older seq is stale", stale.status == 409),
    ("live: a token that does not verify is refused", forged.status == 401),
    ("live: a form without its token is refused", status noToken == 403),
    ("live: bob's timeline has the posts left, newest first", ids beforeKill == [d, c, b]),
    ("live: after logging out the cookie opens nothing",
      status loggedOut == 303 && hxRedirect afterLogOut == some "/login"),
    ("live: after SIGKILL and a restart, the posts, follows and sessions are as they were",
      ids bobAgain == [d, c, b] && annAgain && shows taken "That name is taken"),
    ("live: a session closed before the restart stays closed",
      hxRedirect annStillOut == some "/login"),
    ("live: a post retried with its seq after the restart is not posted again",
      retriedAgain.status == 409 || body retriedAgain == body beep),
    ("live: the password is checked against its stored hash, and stored again at a new cost",
      firstHash.any (contains · "m=1000,") && secondHash.any (contains · "m=2000,")),
    ("live: five wrong passwords lock the account, the right one is refused while it is locked",
      status whileLocked == 429),
    ("live: the lock lifts after its time", afterLock) ]

end Rookery.Live
