import Rookery.Migrations
import Rookery.Serve
import Lanes.Services.Postgres
import Lanes.Services.Postgres.Testing
import Lanes.Testing
import Tests.Fixtures

/-!
Live HTTP tests for rookery on `Site.serve`:
- `runEmbedded`: always runs in `lake test` (Memory in-process + SQLite subprocess with `SIGKILL`
  restart persistence).
- `run`: runs against live PostgreSQL 16 when `LANES_POSTGRES` is set — exercises pinned
  `Migration.ofSchema` DDL, PRG + `Flash` forms, HTML escaping, SQL-ordered timelines & keyset
  pagination, bot API Bearer tokens + `IdempotencyKeys.once` idempotency (`201`, `422`, `409`, `429`), v0.1
  `/_lanes/live` SSE invalidation + cross-session denial, CSRF/auth rejections, `SIGKILL` restart
  persistence, Argon2id cost-change rehash via the store's `query`, and 5-failure lockout + expiry.
-/

open Lanes Lanes.Http Lanes.Testing Std Std.Async
open Rookery.Check (jsonOf postBody seqOf)

namespace Rookery.Live

/-- The origin the servers are told they are served from (`LANES_ORIGIN`). -/
def origin : String := "http://rookery.test"

/-- The session cookie's name over `http:`. -/
def sessionCookie : String := hostCookie "rookery_session" false

/-- The path of a route of no captures. -/
def at_ (r : Route Unit β) : List String := r.path.print ()

/-- A bot's call of `route` under `/api` with `token` and the JSON body `body`. -/
def api {α β : Type} (port : UInt16) (route : Route α β) (a : α) (b : β) (token : String)
    (body : Option Json := none) : IO Http.Response :=
  Http.Client.fetch port
    (route.under ["api"] |>.request a b (("authorization", s!"Bearer {token}") ::
      (body.map fun _ => ("content-type", "application/json")).toList)
      ((body.map (·.compress)).getD "").toUTF8)

/-- A bot's delete of post `id`, numbered `seq`, when `id` is a post's number. -/
def deleteBody (seq : Seq) (id : Nat) : Option Json :=
  if h : 0 ≤ Int64.ofNat id then some (toJson ({ seq, id := ⟨_, h⟩ } : Web.DeleteBody)) else none

/-- The number of the post an API call made. -/
def postedId (r : Http.Response) : Option Nat :=
  match (jsonOf r : Option ActReply) with
  | some (.posted id) => some id.toInt.toNat
  | _ => none

/-- The posts of a page the API answered. -/
def postsOf (r : Http.Response) : List Post :=
  ((jsonOf r : Option Web.FeedPage).map (·.posts)).getD []

/-- The posts of `rows` that `want` names, newest first as rookery orders them: by time, then by
number. -/
def newestFirst (rows : List Post) (want : List Nat) : List Nat :=
  ((rows.filter fun p => want.contains p.id.toInt.toNat).mergeSort fun p q =>
    older (q.posted_s, q.id) (p.posted_s, p.id)).map (·.id.toInt.toNat)

def body (r : Http.Response) : String := text (some r)

def browser (port : UInt16) : IO Browser := do
  return { ← Browser.new port origin with redirects := 4 }

def logIn (b : Browser) (name password : String) : Async Bool := do
  discard <| b.post (at_ Web.Routes.logIn) [("name", name), ("password", password)]
  return (← b.cookie sessionCookie).isSome

def signUp (b : Browser) (name password : String) (bot := false) : Async Bool := do
  let up ← b.post (at_ Web.Routes.signUp)
    ([("name", name), ("password", password)] ++ if bot then [("bot", "yes")] else [])
  let loggedIn ← logIn b name password
  return shows up "Signed up" && loggedIn

/-- A form of the home page posted to `route`, with the page's form token. -/
def send (b : Browser) (route : Route Unit) (fields : List (String × String)) : Async String := do
  return text (← b.submit (← b.get (at_ Web.Routes.home)) (at_ route) fields)

/-- The home page as `b` sees it. -/
def home (b : Browser) : Async String := do
  return text (← b.get (at_ Web.Routes.home))

/-- The home page, fetched as `live.js` fetches it again. -/
def homePage (b : Browser) : IO Http.Response := do
  let cookie := ((← b.cookie sessionCookie).map fun c => [("cookie", Http.cookieHeader [(sessionCookie, c)])]).getD []
  Http.Client.fetch b.port (Web.Routes.home.request () none cookie)

def postLiveSub (port : UInt16) (req : Http.Live.SubRequest)
    (cookie : List (String × String) := []) : IO Http.Response :=
  Http.Client.fetch port
    { method := .post, path := Http.Live.streamPath
      headers := ("origin", origin) :: ("content-type", "application/json") :: cookie
      body := req.toJson.compress.toUTF8 }

def parseSubResp (r : Http.Response) : Option Http.Live.SubResponse :=
  (String.fromUTF8? r.body).bind fun s =>
    match Json.parse s with
    | .ok j => (Http.Live.SubResponse.ofJson? j).toOption
    | .error _ => none

/-- Open a v0.1 `/_lanes/live` subscription for `watchTok` with `b`'s session cookie, wait for
`watching`, run `watching`, and wait until `changed` arrives. -/
def watchLive (b : Browser) (watchTok : String) (watching : Async Unit)
    (timeout_ms : Nat := 10000) : IO (Bool × List Sse.Event) := do
  let sess := ((← b.cookie sessionCookie).map ((sessionCookie, ·))).toList
  let sessHdr := if sess.isEmpty then [] else [("cookie", Http.cookieHeader sess)]
  let subRes ← postLiveSub b.port (.create [{ id := 0, token := watchTok }]) sessHdr
  let sub := ((subRes.header? "set-cookie").bind Http.readSetCookie).map fun (k, v, _) => (k, v)
  match parseSubResp subRes with
  | some (.subscribed handle _ _ _) =>
    let all := sess ++ sub.toList
    let hdrs := if all.isEmpty then [] else [("cookie", Http.cookieHeader all)]
    let events ← Http.Client.events b.port
      { method := .get, path := Http.Live.streamPath, query := [("sub", handle)], headers := hdrs }
      (fun es => es.any (·.event == some "changed")) timeout_ms
      (onEvent := fun e => if e.event == some "watching" then watching else pure ())
    return (subRes.status == 200 && sub.isSome, events)
  | _ => return (false, [])

abbrev Process := IO.Process.Child { stdin := .null, stdout := .piped, stderr := .piped }

def portOf (line : String) : Option UInt16 :=
  ((line.trimAscii.toString.splitOn ":").getLast?.bind String.toNat?).map (·.toUInt16)

/-- The built binary, and an empty directory of its own to run it in, which holds no `.env`: a
test's server reads its environment from the test alone. -/
def binary : IO (String × System.FilePath) :=
  return ((← IO.FS.realPath ".lake/build/bin/rookery").toString, ← IO.FS.createTempDir)

/-- A test's server: the process, and the directory it runs in, removed when it stops. -/
structure Server where
  child : Process
  dir : System.FilePath

def startProc (args : Array String) (env : Array (String × Option String)) :
    Async (Option (Server × UInt16 × String)) := do
  let (cmd, cwd) ← binary
  let child : Process ← IO.Process.spawn
    { cmd, args, env, cwd
      stdin := .null, stdout := .piped, stderr := .piped }
  let line ← IO.asTask (prio := .dedicated) child.stdout.getLine
  let first ← IO.Promise.new
  discard <| IO.asTask (prio := .dedicated) do
    first.resolve (← child.stderr.getLine)
    -- Drain stderr so the subprocess never blocks on a full pipe.
    repeat
      if (← child.stderr.getLine).isEmpty then break
  let said ← Async.race (some <$> await line) (do Async.sleep 60000; return none)
  match (said.bind (·.toOption)).bind portOf with
  | some port =>
    let how ← Async.race (some <$> await first.result!) (do Async.sleep 5000; return none)
    return some (⟨child, cwd⟩, port, how.getD "")
  | none => child.kill; discard child.wait; IO.FS.removeDirAll cwd; return none

/-- The secrets every start of a test's server has, so that a restart reads the sessions and the
passwords of the start before. -/
def secrets : Array (String × Option String) :=
  #[("ROOKERY_KEY", some "rookery-live-test-key, thirty-two bytes or more"),
    ("ROOKERY_PEPPER", some "rookery-live-test-pepper, thirty-two bytes or more")]

/-- `rookery` on the server `pg` names, as the test reaches it: its address, user, database,
password and TLS mode. -/
def startPg (pg : Postgres.Client.Config) (mem_kib : Nat := 1000)
    (lockout_s : Nat := 300) : Async (Option (Server × UInt16 × String)) :=
  startProc #["0"]
    (secrets ++ #[("DATABASE_URL", none), ("PGHOST", some pg.host), ("PGPORT", some (toString pg.port)),
      ("PGUSER", some pg.conn.user), ("PGDATABASE", some pg.conn.database),
      ("PGSSLMODE", some (match pg.sslmode with
        | .disable => "disable" | .verifyCa => "verify-ca" | .verifyFull => "verify-full")),
      ("PGPASSWORD", pg.conn.password.map (·.reveal)), ("LANES_ORIGIN", some origin),
      ("ROOKERY_ARGON2_MEM_KIB", some (toString mem_kib)), ("ROOKERY_POSTS_PER_WINDOW", some "2"),
      ("ROOKERY_LOCKOUT_S", some (toString lockout_s))])

def startSqlite (dbPath : System.FilePath) (secrets : Array (String × Option String) := secrets) :
    Async (Option (Server × UInt16 × String)) :=
  startProc #["0"]
    (secrets ++ #[("DATABASE_URL", some s!"sqlite:{dbPath}"), ("LANES_ORIGIN", some origin),
      ("ROOKERY_ARGON2_MEM_KIB", some "64"), ("ROOKERY_POSTS_PER_WINDOW", some "5"),
      ("ROOKERY_LOCKOUT_S", some "60")])

/-- What `rookery` says, and the code it ends with, when it does not start. -/
def refusal (args : Array String) (env : Array (String × Option String)) : IO (UInt32 × String) := do
  let (cmd, cwd) ← binary
  let out ← IO.Process.output { cmd, args, env, cwd, stdin := .null }
  IO.FS.removeDirAll cwd
  return (out.exitCode, out.stderr)

def stop (s : Server) : IO Unit := do
  s.child.kill
  discard s.child.wait
  IO.FS.removeDirAll s.dir

/-- The numbers of the posts a page shows, in its order: the `id` attribute of each `article`. -/
def ids (page : String) : List Nat :=
  (tags page).filterMap fun t => do
    guard (t.name == "article")
    ((← t.attr? "id").dropPrefix? "post-").bind (·.toString.toNat?)

def storedHash (pgCfg : Postgres.Client.Config) (name : String) : Async (Option String) := do
  let pg ← Postgres.Database.open { pool := ← Postgres.Pool.new pgCfg }
  let res ← (pg.store _ _).query "query" (← Moment.read) (storedHashQuery name)
  pg.close
  match res with
  | .ok h => return h
  | _ => return none

/-- Fast live `Site.serve` tests on Memory (in-process) and SQLite (subprocess + `SIGKILL`
restart persistence); always runs in `lake test`. -/
def runEmbedded (dir : System.FilePath) : IO (List (String × Bool)) := Lanes.block do
  -- 1. In-process Memory backend via `App.start`
  let counts ← Db.Counts.new
  let mem ← Db.Memory.Database.new (counts := some counts) (migrations := migrations)
  if let .error ps ← mem.declareSchema RookeryDb.schema then
    return [(s!"live (memory): declareSchema failed: {ps}", false)]
  -- The settings `rookery` builds at start, of the variables a test's server is given.
  let .ok s := Environment.read setup ((secrets.toList.filterMap fun (k, v) => v.map (k, ·)) ++
      [("ROOKERY_POSTS_PER_WINDOW", "5")])
    | return [("live (memory): the test's variables are read", false)]
  let some key := s.key | return [("live (memory): the test's key is read", false)]
  let some pepper := s.pepper | return [("live (memory): the test's pepper is read", false)]
  let settings := Serve.settings s ⟨key, pepper⟩ origin
  let srv ← App.start (writes s.config) (Web.router settings)
    (mem.store RookeryDb RookeryError (Serve.appConfig s ⟨key, pepper⟩ []).liveTables)
    { host := "127.0.0.1", port := 0, cores := 1, poll_ms := 20 }
    (Serve.routerOptions settings
      { announcements := some { listen := mem.listen }, metrics := counts.metrics })
  let (memOk, memDiag) ← try
      let b ← browser srv.port
      let up ← signUp b "ann" "ann password"
      let posted ← send b Web.Routes.post [("body", "hello memory")]
      let tl ← home b
      let ok := up && shows posted "Posted #" && shows tl "hello memory"
      pure (ok, s!"up={up} posted={shows posted "Posted #"} tl={shows tl "hello memory"}")
    finally
      srv.stop
  -- 2. Subprocess SQLite backend (`DATABASE_URL=sqlite:...`) with SIGKILL restart persistence
  let dbPath := dir / "rookery.sqlite"
  let some (p1, port1, _) ← startSqlite dbPath
    | return [(if memOk then "live (memory): PRG + flash + timeline over Site.serve"
               else s!"live (memory): {memDiag}", memOk),
              ("live (sqlite): rookery starts on SQLite", false)]
  let b1 ← browser port1
  let s1 ← signUp b1 "ada" "ada password"
  let p1Text ← send b1 Web.Routes.post [("body", "persisted in sqlite")]
  stop p1
  let some (p2, port2, _) ← startSqlite dbPath
    | return [(if memOk then "live (memory): PRG + flash + timeline over Site.serve"
               else s!"live (memory): {memDiag}", memOk),
              ("live (sqlite): rookery restarts on SQLite", false)]
  let tl2 ← home (b1.at port2)
  stop p2
  -- The key and the pepper are the ones given: under another key the session is no session, and
  -- under another pepper the password is wrong.
  let otherKey := #[("ROOKERY_KEY", some "another rookery key, thirty-two bytes or more"), secrets[1]!]
  let otherPepper := #[secrets[0]!, ("ROOKERY_PEPPER", some "another rookery pepper, thirty-two bytes or more")]
  let some (p3, port3, _) ← startSqlite dbPath otherKey
    | return [("live (sqlite): rookery restarts on SQLite under another key", false)]
  let tl3 ← home (b1.at port3)
  let again3 ← logIn (← browser port3) "ada" "ada password"
  stop p3
  let some (p4, port4, _) ← startSqlite dbPath otherPepper
    | return [("live (sqlite): rookery restarts on SQLite under another pepper", false)]
  let again4 ← logIn (← browser port4) "ada" "ada password"
  stop p4
  -- 3. What it reads at start: named variables, each problem reported, no silent default.
  let unset : Array (String × Option String) := #[("ROOKERY_KEY", none), ("ROOKERY_PEPPER", none)]
  let (noKeyCode, noKeySaid) ← refusal #["0"]
    (unset ++ #[("DATABASE_URL", some s!"sqlite:{dbPath}"), ("LANES_ORIGIN", some origin)])
  let (badCode, badSaid) ← refusal #["--memory", "0"]
    (unset ++ #[("LANES_ORIGIN", some origin), ("ROOKERY_ARGON2_MEM_KIB", some "lots"),
      ("ROOKERY_POSTS_PER_WINDOW", some "-1"), ("ROOKERY_LOCKOUT_S", some "soon"),
      ("ROOKERY_KEY", some "hunter2")])
  let warned ← match ← startProc #["--memory", "0"] (unset ++ #[("LANES_ORIGIN", some origin)]) with
    | some (p, _, said) => stop p; pure (shows said "ROOKERY_KEY is not set: using a key made at this start")
    | none => pure false
  let (noStoreCode, noStoreSaid) ← refusal #["0"]
    (unset ++ #[("DATABASE_URL", none), ("PGHOST", none), ("PGDATABASE", none), ("PGUSER", none),
      ("LANES_ORIGIN", some origin)])
  let setupOf (vars : Environment.Vars) := Environment.read setup vars
  let secretsOf (vars : Environment.Vars) (choice : Db.Choice) :=
    match setupOf vars with
    | .ok s => Serve.needs s choice
    | .error ps => .error ps
  let given : Environment.Vars :=
    [("ROOKERY_KEY", "rookery-live-test-key, thirty-two bytes or more"),
     ("ROOKERY_PEPPER", "rookery-live-test-pepper, thirty-two bytes or more")]
  return [
    ("live (sqlite): under another ROOKERY_KEY the session is refused and the password still logs in",
      shows tl2 "persisted in sqlite" && !shows tl3 "persisted in sqlite" && again3),
    ("live (sqlite): under another ROOKERY_PEPPER the password is wrong", !again4),
    ("live (sqlite): without ROOKERY_KEY and ROOKERY_PEPPER it refuses to start, naming both",
      noKeyCode != 0 && shows noKeySaid "ROOKERY_KEY: not set"
        && shows noKeySaid "ROOKERY_PEPPER: not set"),
    ("live: with no store and no secrets it is the store it says is missing",
      noStoreCode != 0 && shows noStoreSaid "no store is given" && !shows noStoreSaid "ROOKERY_KEY"),
    ("live (memory): values that do not parse are each reported, and a short key is not shown",
      badCode != 0 && shows badSaid "ROOKERY_ARGON2_MEM_KIB=\"lots\": not a whole number"
        && shows badSaid "ROOKERY_POSTS_PER_WINDOW=\"-1\": not a whole number"
        && shows badSaid "ROOKERY_LOCKOUT_S=\"soon\": not a whole number"
        && shows badSaid "ROOKERY_KEY: shorter than 32 bytes" && !shows badSaid "hunter2"),
    ("live (memory): without ROOKERY_KEY it starts and says its key ends with the process", warned),
    ("setup: a lockout of 0 seconds and 1 second, and a pepper the same as the key, without showing it",
      (match setupOf (given ++ [("ROOKERY_LOCKOUT_S", "0")]) with
        | .error ps => ps.map (·.render) == ["ROOKERY_LOCKOUT_S=\"0\": not at least 1"]
        | .ok _ => false)
        && (match setupOf (given ++ [("ROOKERY_LOCKOUT_S", "1")]) with
          | .ok s => s.config.lockout_s == 1
          | .error _ => false)
        && (match setupOf [given[0]!, ("ROOKERY_PEPPER", given[0]!.2)] with
          | .error ps => ps.map (·.render) == ["ROOKERY_PEPPER: the same as ROOKERY_KEY: they must differ"]
          | .ok _ => false)),
    ("setup: the store in memory needs no secret, one that keeps what it holds needs both, and the defaults are the documented ones",
      (match setupOf [] with
        | .ok s => s.cost.mem_kib == 19456 && s.config.maxPerWindow == 10 && s.config.lockout_s == 300
        | .error _ => false)
        && (secretsOf [] .memory matches .ok (.lost none none))
        && (secretsOf given .memory matches .ok (.lost (some _) (some _)))
        && (secretsOf given (.sqlite "x.db") matches .ok (.kept _))
        && (secretsOf given .postgres matches .ok (.kept _))
        && (match secretsOf [] .postgres with
          | .error ps => ps.map (·.name) == ["ROOKERY_KEY", "ROOKERY_PEPPER"]
          | .ok _ => false)
        && (match secretsOf [given[0]!] (.sqlite "x.db") with
          | .error ps => ps.map (·.name) == ["ROOKERY_PEPPER"]
          | .ok _ => false)
        && (match setupOf (given ++ [("ROOKERY_ARGON2_MEM_KIB", "64"),
              ("ROOKERY_POSTS_PER_WINDOW", "5"), ("ROOKERY_LOCKOUT_S", "60"),
              ("LANES_ORIGIN", "http://lanes")]) with
          | .ok s => s.cost.mem_kib == 64 && s.config.maxPerWindow == 5 && s.config.lockout_s == 60
              && s.env.origin == some "http://lanes"
          | .error _ => false)
        && (setupOf (given ++ [("ROOKERY_ARGON2_MEM_KIB", "7")])).toOption.isNone
        && (setupOf (given ++ [("ROOKERY_ARGON2_MEM_KIB", "4294967304")])).toOption.isNone),
    (if memOk then "live (memory): PRG + flash + timeline over Site.serve"
     else s!"live (memory): {memDiag}", memOk),
    ("live (sqlite): signup, PRG post, SIGKILL restart preserves data and session",
      s1 && shows p1Text "Posted #" && shows tl2 "persisted in sqlite") ]

/-- Full live HTTP + PostgreSQL 16 test suite on `Site.serve`. -/
def run (pg : Postgres.Client.Config) : IO (List (String × Bool)) := Lanes.block do
  let migNames := (Db.Migration.postgresFiles migrations).map (·.1)
  let errors ← Postgres.Database.once pg (Postgres.reset RookeryDb.schema migNames [{}])
  unless errors.isEmpty do return [(s!"live: the tables are dropped: {errors}", false)]
  let some (server, port, served) ← startPg pg | return [("live: rookery starts", false)]
  let ann ← browser port
  let bob ← browser port
  unless ← signUp ann "ann" "ann password" do stop server; return [("live: ann signs up", false)]
  unless ← signUp bob "bob" "bob password" (bot := true) do
    stop server; return [("live: bob signs up", false)]
  let first ← send ann Web.Routes.post [("body", "hello, rookery")]
  let second ← send ann Web.Routes.post [("body", "a second post <b>escaped</b>")]
  let follows ← send bob Web.Routes.follow [("name", "ann")]
  let bobTimeline ← home bob
  let issued ← bob.submit (← bob.get (at_ Web.Routes.home)) (at_ Web.Routes.token) []
  let some token := between issued "Authorization: Bearer " "<"
    | stop server; return [("live: bob gets a token", false)]
  let rows₁ := postsOf (← api port Web.Routes.timeline () none token)
  let idOf (text : String) : Nat :=
    ((rows₁.find? (·.body == text)).map (·.id.toInt.toNat)).getD 0
  let (a, b) := (idOf "hello, rookery", idOf "a second post <b>escaped</b>")
  -- Live timeline via v0.1 `/_lanes/live`: stolen watch token without Bob's session is denied;
  -- Bob's own session receives `watching`, posts + retries, and receives `changed`.
  let posted ← IO.mkRef (none : Option (Http.Response × Http.Response))
  let before ← homePage bob
  let watchToken := (before.header? Http.Live.tokenHeader).getD ""
  let stolenSub ← postLiveSub port (.create [{ id := 0, token := watchToken }])
  let stolenDenied := match parseSubResp stolenSub with
    | some (.subscribed _ 0 refused _) => refused.contains 0
    | some (.err ..) => true
    | _ => stolenSub.status == 403 || stolenSub.status == 401
  let (subOk, events) ← watchLive bob watchToken do
    if (← posted.get).isNone then
      let beep ← api port Web.Routes.post () () token (postBody (seqOf 1) ⟨"beep", rfl⟩)
      let retried ← api port Web.Routes.post () () token (postBody (seqOf 1) ⟨"beep", rfl⟩)
      posted.set (some (beep, retried))
  let some (beep, retried) ← posted.get | stop server; return [("live: bob posts", false)]
  let c := (postedId beep).getD 0
  let after ← homePage bob
  let rows₂ := postsOf (← api port Web.Routes.timeline () none token)
  discard <| send ann Web.Routes.follow [("name", "bob")]
  let annTimeline ← home ann
  let deleted ← send ann Web.Routes.delete [("id", toString a)]
  let bobAfterDelete ← home bob
  let annProfile ← api port Web.Routes.profile ⟨"ann", by decide⟩ none token
  let notHers ← api port Web.Routes.delete () () token (deleteBody (seqOf 2) b)
  let annStill ← home bob
  let more ← api port Web.Routes.post () () token (postBody (seqOf 3) ⟨"boop", rfl⟩)
  let d := (postedId more).getD 0
  let rows₃ := postsOf (← api port Web.Routes.timeline () none token)
  -- Every post the test made, with the time it was stamped, to order them as the query does.
  let known := rows₂ ++ rows₃.filter (!rows₂.contains ·)
  let limited ← api port Web.Routes.post () () token (postBody (seqOf 4) ⟨"one too many", rfl⟩)
  let reused ← api port Web.Routes.post () () token (postBody (seqOf 4) ⟨"another", rfl⟩)
  let stale ← api port Web.Routes.post () () token (postBody (seqOf 2) ⟨"old", rfl⟩)
  let forged ← api port Web.Routes.timeline () none (String.ofList (token.toList.set 0
    (if token.front == 'f' then 'e' else 'f')))
  let noToken ← ann.post (at_ Web.Routes.post) [("body", "no form token")]
  let beforeKill ← home bob
  -- A browser that kept ann's cookie after she logged out.
  let kept ← browser port
  if let some c ← ann.cookie sessionCookie then kept.keep { name := sessionCookie, value := c }
  let annHome ← ann.get (at_ Web.Routes.home)
  let annCsrf := (field annHome "csrf").getD ""
  let profileIn ← kept.once .get (Web.Routes.profile.path.print ⟨"bob", by decide⟩) [] [] []
  let keptHdr := ((← kept.cookie sessionCookie).map fun c =>
    [("cookie", Http.cookieHeader [(sessionCookie, c)])]).getD []
  let liveIn ← postLiveSub port (.create []) keptHdr
  let loggedOut ← ann.once .post (at_ Web.Routes.logOut) [("csrf", annCsrf)] [] []
  let afterLogOut ← kept.once .get (at_ Web.Routes.home) [] [] []
  let profileOut ← kept.once .get (Web.Routes.profile.path.print ⟨"bob", by decide⟩) [] [] []
  let liveOut ← postLiveSub port (.create []) keptHdr
  stop server
  -- Killed with SIGKILL, restarted at a higher Argon2id cost: everything persists in PostgreSQL.
  let firstHash ← storedHash pg "ann"
  let some (again, port, _) ← startPg pg (mem_kib := 2000)
    | return [("live: rookery starts again", false)]
  let bobAgain ← home (bob.at port)
  let annAgain ← logIn (ann.at port) "ann" "ann password"
  let secondHash ← storedHash pg "ann"
  let annStillOut ← (kept.at port).once .get (at_ Web.Routes.home) [] [] []
  let taken ← (← browser port).post (at_ Web.Routes.signUp) [("name", "ann"), ("password", "another one")]
  let retriedAgain ← api port Web.Routes.post () () token (postBody (seqOf 1) ⟨"beep", rfl⟩)
  stop again
  -- Lockout of 2 seconds: 5 wrong passwords lock, right password refused (429), then lifts.
  let some (locking, port, _) ← startPg pg (mem_kib := 2000) (lockout_s := 2)
    | return [("live: rookery starts with a short lock", false)]
  let guess ← browser port
  for _ in [0:5] do discard <| guess.post (at_ Web.Routes.logIn) [("name", "ann"), ("password", "wrong guess")]
  -- The lock is stamped in whole seconds: from the fifth failure at T it holds past T + 1 s and
  -- lifts by T + 2 s, so it is asked again at 0.9 s and must lift within 3 s (latency included).
  let lockedAt ← IO.monoMsNow
  let whileLocked ← guess.post (at_ Web.Routes.logIn) [("name", "ann"), ("password", "ann password")]
  Async.sleep (.ofNat (900 - min 900 ((← IO.monoMsNow) - lockedAt)))
  let stillLocked ← guess.post (at_ Web.Routes.logIn) [("name", "ann"), ("password", "ann password")]
  let lifted ← waitFor 2100 (logIn guess "ann" "ann password") (every_ms := 100)
  let liftedAt ← IO.monoMsNow
  let afterLock := lifted && liftedAt - lockedAt ≤ 3000
  stop locking
  return [
    ("live: rookery is served on per-core loops via Site.serve",
      served.startsWith "lanes: serving on " && served.trimAscii.toString.endsWith " loops"),
    ("live: ann posts twice via PRG + flash, each under its own id",
      shows first "Posted #" && shows second "Posted #" && 0 < a && 0 < b && a != b),
    ("live: bob follows ann and sees her posts, newest first, in the page and through the API",
      shows follows "Following" && ids bobTimeline == newestFirst rows₁ [a, b]
        && rows₁.map (·.id.toInt.toNat) == newestFirst rows₁ [a, b]),
    ("live: a post's text is escaped", shows bobTimeline "&lt;b&gt;escaped&lt;/b&gt;"),
    ("live: bob, a bot, posts through the API with a token", beep.status == 201),
    ("live: bob's live timeline updates over /_lanes/live SSE when bob posts",
      subOk && ids (body before) == newestFirst rows₁ [a, b]
        && events.any (·.event == some "changed") && ids (body after) == newestFirst rows₂ [a, b, c]),
    ("live: another client without bob's session cannot subscribe to bob's watch token",
      stolenDenied),
    ("live: a post retried with the same seq is posted once, with the same id",
      retried.status == 201 && body retried == body beep && 0 < c && ![a, b].contains c),
    ("live: ann follows bob and sees his post with hers", ids annTimeline == newestFirst known [a, b, c]),
    ("live: ann deletes her first post", shows deleted "Deleted"),
    ("live: the deleted post is in no timeline and no read",
      ids bobAfterDelete == newestFirst known [b, c]
        && annProfile.status == 200 && !(postsOf annProfile).any (·.id.toInt.toNat == a)),
    ("live: bob cannot delete ann's post", notHers.status == 404 && ids annStill == newestFirst known [b, c]),
    ("live: the rate limit holds: two posts a window, the third refused",
      more.status == 201 && limited.status == 429),
    ("live: a seq used for another post is refused (422)", reused.status == 422),
    ("live: an older seq is stale (409)", stale.status == 409),
    ("live: a token that does not verify is refused (401)", forged.status == 401),
    ("live: a form without its CSRF token is refused (403)", status noToken == 403),
    ("live: bob's timeline has the posts left, newest first", ids beforeKill == newestFirst known [b, c, d]),
    ("live: after logging out the cookie opens nothing",
      status loggedOut == 303 && status afterLogOut == 200 && !shows afterLogOut "id=\"timeline\""
        && shows afterLogOut "action=\"/login\""),
    ("live: a session logged out is logged out on every route: the profile a kept cookie asks for is the one anyone sees",
      (field profileIn "csrf").isSome && status profileOut == 200 && (field profileOut "csrf").isNone
        && !shows (text profileOut) "Log out"),
    ("live: a session logged out is refused a live subscription (401), as it was not before",
      liveIn.status == 200 && (parseSubResp liveIn matches some (.subscribed ..))
        && liveOut.status == 401),
    ("live: after SIGKILL and a restart, posts, follows and sessions persist",
      ids bobAgain == newestFirst known [b, c, d] && annAgain && shows taken "That name is taken"),
    ("live: a session closed before the restart stays closed",
      status annStillOut == 200 && !shows annStillOut "id=\"timeline\""),
    ("live: a post retried with its seq after restart is not posted again",
      retriedAgain.status == 409),
    ("live: password is checked against stored hash and rehashed at new Argon2id cost",
      firstHash.any (shows · "m=1000,") && secondHash.any (shows · "m=2000,")),
    ("live: five wrong passwords lock the account (429), right password refused while locked",
      status whileLocked == 429 && status stillLocked == 429),
    ("live: the lock holds to its time and lifts within a second of it", afterLock) ]

end Rookery.Live
