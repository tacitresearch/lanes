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
- `run`: runs against live PostgreSQL 16 when `LANES_POSTGRES` is set — exercises the pinned
  `Migration.ofOps` DDL, PRG + `Flash` forms, HTML escaping, SQL-ordered timelines & keyset
  pagination, bot API Bearer tokens + `IdempotencyKeys.once` idempotency (`201`, `422`, `409`, `429`), v0.1
  `/_lanes/live` SSE invalidation + cross-session denial, CSRF/auth rejections, `SIGKILL` restart
  persistence, Argon2id cost-change rehash via the store's `query`, and the lockout after five
  failed log-ins (its timing is checked in `Loopback`, `RouterTests.lockout`).

Each server is stopped, and its directory removed, by the `finally` of the `withServer` it runs in.
-/

open Lanes Lanes.Http Lanes.Testing Std Std.Async
open Rookery.Check (jsonOf postBody seqOf apiCall)

namespace Rookery.Live

/-- The origin the servers are told they are served from (`LANES_ORIGIN`). -/
def origin : String := "http://rookery.test"

/-- The session cookie's name, as the servers at `origin` name it. -/
def sessionCookie : String := ({ Check.settings with origin } : Web.Settings).sessionCookie

/-- A bot's call of `route` under `/api` with `token` and the JSON body `body`. -/
def api {α β : Type} (port : UInt16) (route : Route α β) (a : α) (b : β) (token : String)
    (body : Option Json := none) : IO Http.Response :=
  Http.Client.fetch port (apiCall route a b token body)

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
    q.posted_s.toInt < p.posted_s.toInt || (q.posted_s == p.posted_s && q.id.toInt ≤ p.id.toInt)).map
    (·.id.toInt.toNat)

/-- A response's body as text. -/
def body (r : Http.Response) : String := text (some r)

/-- A browser of the site at `origin`, served on `port`, that follows redirects. -/
def browser (port : UInt16) : IO Browser := do
  return { ← Browser.new port origin with redirects := 4 }

/-- Logs `b` in as `name`: whether it holds a session cookie after. -/
def logIn (b : Browser) (name password : String) : Async Bool := do
  discard <| b.send Web.Routes.logIn () () [("name", name), ("password", password)]
  return (← b.cookie sessionCookie).isSome

/-- Signs `b` up as `name`, a bot's account when `bot`, and logs it in. -/
def signUp (b : Browser) (name password : String) (bot := false) : Async Bool := do
  let up ← b.send Web.Routes.signUp () ()
    ([("name", name), ("password", password)] ++ if bot then [("bot", "yes")] else [])
  let loggedIn ← logIn b name password
  return shows up "Signed up" && loggedIn

/-- The home page as `b` sees it. -/
def home (b : Browser) : Async String := do
  return text (← b.send Web.Routes.home () none)

/-- A form of the home page posted to `route`, with the form token that page's form carries. -/
def send (b : Browser) (route : Route Unit) (fields : List (String × String)) : Async String := do
  let page := Html.parse (← home b)
  let csrf := (page.bind fun p => (p.formFor? route ()).bind (Rookery.Check.fieldIn · "csrf")).getD ""
  return text (← b.send route () () (("csrf", csrf) :: fields))

/-- The home page, fetched as `live.js` fetches it again. -/
def homePage (b : Browser) : IO Http.Response := do
  let cookie := ((← b.cookie sessionCookie).map fun c => [("cookie", Http.cookieHeader [(sessionCookie, c)])]).getD []
  Http.Client.fetch b.port (Web.Routes.home.request () none cookie)

/-- A page as `b` asks for it, its redirects not followed. -/
def once {α β : Type} (b : Browser) (route : Route α β) (a : α) (q : β) : Async (Option Http.Response) :=
  { b with redirects := 0 }.send route a q

/-- `b`'s session cookie, as a live subscription's requests carry it. -/
def sessionOf (b : Browser) : IO (List (String × String)) := do
  return ((← b.cookie sessionCookie).map ((sessionCookie, ·))).toList

/-- A server's process. -/
abbrev Process := IO.Process.Child { stdin := .null, stdout := .piped, stderr := .piped }

/-- The port a server's first line says it serves on. -/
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

/-- `rookery` started with `args` and `env`: the server, its port, and the first line it says on
stderr; `none` when it says no port within a minute. -/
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
  let said ← Lanes.Async.within 60000 (await line)
  match (said.bind (·.toOption)).bind portOf with
  | some port =>
    let how ← Lanes.Async.within 5000 (await first.result!)
    return some (⟨child, cwd⟩, port, how.getD "")
  | none => child.kill; discard child.wait; IO.FS.removeDirAll cwd; return none

/-- The secrets every start of a test's server has, so that a restart reads the sessions and the
passwords of the start before. -/
def secrets : Array (String × Option String) :=
  #[("ROOKERY_KEY", some "rookery-live-test-key, thirty-two bytes or more"),
    ("ROOKERY_PEPPER", some "rookery-live-test-pepper, thirty-two bytes or more")]

/-- `rookery` on the server `pg` names, as the test reaches it: its address, user, database,
password and TLS mode. -/
def startPg (pg : Postgres.Client.Config) (mem_kib : Nat := 1000) :
    Async (Option (Server × UInt16 × String)) :=
  startProc #["0"]
    (secrets ++ #[("DATABASE_URL", none), ("PGHOST", some pg.host), ("PGPORT", some (toString pg.port)),
      ("PGUSER", some pg.conn.user), ("PGDATABASE", some pg.conn.database),
      ("PGSSLMODE", some (match pg.sslmode with
        | .disable => "disable" | .verifyCa => "verify-ca" | .verifyFull => "verify-full")),
      ("PGPASSWORD", pg.conn.password.map (·.reveal)), ("LANES_ORIGIN", some origin),
      ("ROOKERY_ARGON2_MEM_KIB", some (toString mem_kib)), ("ROOKERY_POSTS_PER_WINDOW", some "2")])

/-- `rookery` on the SQLite file `dbPath`, under `secrets`. -/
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

/-- Kills the server (`SIGKILL`), and removes its directory. -/
def stop (s : Server) : IO Unit := do
  s.child.kill
  discard s.child.wait
  IO.FS.removeDirAll s.dir

/-- `body` of the port of the server `start` makes and the first line it said, the server stopped
however `body` ends; `none` when it does not start. -/
def withServer {α : Type} (start : Async (Option (Server × UInt16 × String)))
    (body : UInt16 → String → Async α) : Async (Option α) := do
  let some (server, port, said) ← start | return none
  try return some (← body port said)
  finally stop server

/-- The numbers of the posts a page shows, in its order: the `id` attribute of each `article`. -/
def ids (page : String) : List Nat :=
  ((Html.parse page).map fun p => (p.elements "article").filterMap fun a => do
    ((← a.attr? "id").dropPrefix? "post-").bind (·.toString.toNat?)).getD []

/-- The hash stored for `name`, read through the store's own query. -/
def storedHash (pgCfg : Postgres.Client.Config) (name : Name) : Async (Option PasswordHash) := do
  let pg ← Postgres.Database.open { pool := ← Postgres.Pool.new pgCfg }
  let res ← try (pg.store _ _).query "query" (← Moment.read) (storedHashQuery name)
    finally pg.close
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
    (mem.store RookeryDb RookeryError (Serve.app s ⟨key, pepper⟩).liveTables)
    { host := "127.0.0.1", port := 0, cores := 1, poll_ms := 20 }
    (Serve.routerOptions settings
      { announcements := some { listen := mem.listen }, metrics := counts.metrics })
  let (memUp, memPosted, memTimeline) ← try
      let b ← browser srv.port
      pure (← signUp b "ann" "ann password", ← send b Web.Routes.post [("body", "hello memory")],
        ← home b)
    finally
      srv.stop
  -- 2. Subprocess SQLite backend (`DATABASE_URL=sqlite:...`) with SIGKILL restart persistence
  let dbPath := dir / "rookery.sqlite"
  let ada ← browser 0
  let first ← withServer (startSqlite dbPath) fun port _ => do
    let b := ada.at port
    return (← signUp b "ada" "ada password", ← send b Web.Routes.post [("body", "persisted in sqlite")])
  let kept ← withServer (startSqlite dbPath) fun port _ => home (ada.at port)
  -- The key and the pepper are the ones given: under another key the session is no session, and
  -- under another pepper the password is wrong.
  let otherKey := #[("ROOKERY_KEY", some "another rookery key, thirty-two bytes or more"), secrets[1]!]
  let otherPepper := #[secrets[0]!, ("ROOKERY_PEPPER", some "another rookery pepper, thirty-two bytes or more")]
  let underOtherKey ← withServer (startSqlite dbPath otherKey) fun port _ => do
    return (← home (ada.at port), ← logIn (← browser port) "ada" "ada password")
  let underOtherPepper ← withServer (startSqlite dbPath otherPepper) fun port _ => do
    logIn (← browser port) "ada" "ada password"
  -- 3. What it reads at start: named variables, each problem reported, no silent default.
  let unset : Array (String × Option String) := #[("ROOKERY_KEY", none), ("ROOKERY_PEPPER", none)]
  let (noKeyCode, noKeySaid) ← refusal #["0"]
    (unset ++ #[("DATABASE_URL", some s!"sqlite:{dbPath}"), ("LANES_ORIGIN", some origin)])
  let (badCode, badSaid) ← refusal #["--memory", "0"]
    (unset ++ #[("LANES_ORIGIN", some origin), ("ROOKERY_ARGON2_MEM_KIB", some "lots"),
      ("ROOKERY_POSTS_PER_WINDOW", some "-1"), ("ROOKERY_LOCKOUT_S", some "soon"),
      ("ROOKERY_KEY", some "hunter2")])
  let warned ← withServer (startProc #["--memory", "0"] (unset ++ #[("LANES_ORIGIN", some origin)]))
    fun _ said => return shows said "ROOKERY_KEY is not set: using a key made at this start"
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
    ("live (memory): PRG + flash + timeline over Site.serve",
      memUp && shows memPosted "Posted #" && shows memTimeline "hello memory"),
    ("live (sqlite): signup and a PRG post", first.any fun (up, posted) => up && shows posted "Posted #"),
    ("live (sqlite): a SIGKILL restart keeps the post and the session",
      kept.any (shows · "persisted in sqlite")),
    ("live (sqlite): under another ROOKERY_KEY the session is refused and the password still logs in",
      underOtherKey.any fun (tl, again) => !shows tl "persisted in sqlite" && again),
    ("live (sqlite): under another ROOKERY_PEPPER the password is wrong", underOtherPepper == some false),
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
    ("live (memory): without ROOKERY_KEY it starts and says its key ends with the process",
      warned == some true),
    ("setup: a lockout of 0 seconds is refused",
      match setupOf (given ++ [("ROOKERY_LOCKOUT_S", "0")]) with
      | .error ps => ps.map (·.render) == ["ROOKERY_LOCKOUT_S=\"0\": not at least 1"]
      | .ok _ => false),
    ("setup: a lockout of 1 second is read",
      match setupOf (given ++ [("ROOKERY_LOCKOUT_S", "1")]) with
      | .ok s => s.config.lockout_s == 1
      | .error _ => false),
    ("setup: a pepper the same as the key is refused, without showing either",
      match setupOf [given[0]!, ("ROOKERY_PEPPER", given[0]!.2)] with
      | .error ps => ps.map (·.render) == ["ROOKERY_PEPPER: the same as ROOKERY_KEY: they must differ"]
      | .ok _ => false),
    ("setup: the defaults are the documented ones",
      match setupOf [] with
      | .ok s => s.cost.mem_kib == 19456 && s.config.maxPerWindow == 10 && s.config.lockout_s == 300
      | .error _ => false),
    ("setup: the values given are read",
      match setupOf (given ++ [("ROOKERY_ARGON2_MEM_KIB", "64"), ("ROOKERY_POSTS_PER_WINDOW", "5"),
          ("ROOKERY_LOCKOUT_S", "60"), ("LANES_ORIGIN", "http://lanes")]) with
      | .ok s => s.cost.mem_kib == 64 && s.config.maxPerWindow == 5 && s.config.lockout_s == 60
          && s.env.origin == some "http://lanes"
      | .error _ => false),
    ("setup: an Argon2id memory of 7 KiB, and one of 2^32 + 8 KiB, are refused",
      (setupOf (given ++ [("ROOKERY_ARGON2_MEM_KIB", "7")])).toOption.isNone
        && (setupOf (given ++ [("ROOKERY_ARGON2_MEM_KIB", "4294967304")])).toOption.isNone),
    ("needs: the store in memory needs no secret, and takes those given",
      (secretsOf [] .memory matches .ok (.lost none none))
        && (secretsOf given .memory matches .ok (.lost (some _) (some _)))),
    ("needs: SQLite and PostgreSQL keep both secrets given",
      (secretsOf given (.sqlite "x.db") matches .ok (.kept _))
        && (secretsOf given .postgres matches .ok (.kept _))),
    ("needs: a store that keeps what it holds names each secret it lacks",
      (match secretsOf [] .postgres with
        | .error ps => ps.map (·.name) == ["ROOKERY_KEY", "ROOKERY_PEPPER"]
        | .ok _ => false)
        && (match secretsOf [given[0]!] (.sqlite "x.db") with
          | .error ps => ps.map (·.name) == ["ROOKERY_PEPPER"]
          | .ok _ => false)) ]

/-- What the first server on PostgreSQL found, and what the later ones need of it: bob's token,
the posts made, and the numbers of the three still there. -/
structure FirstRun where
  results : List (String × Bool)
  token : String
  known : List Post
  b : Nat
  c : Nat
  d : Nat

/-- The first server on PostgreSQL: posts, follows, the API, the live timeline, log-out. -/
def firstRun (port : UInt16) (served : String) (ann bob kept : Browser) :
    Async (Except (List (String × Bool)) FirstRun) := do
  let ann := ann.at port
  let bob := bob.at port
  let kept := kept.at port
  unless ← signUp ann "ann" "ann password" do return .error [("live: ann signs up", false)]
  unless ← signUp bob "bob" "bob password" (bot := true) do return .error [("live: bob signs up", false)]
  let first ← send ann Web.Routes.post [("body", "hello, rookery")]
  let second ← send ann Web.Routes.post [("body", "a second post <b>escaped</b>")]
  let follows ← send bob Web.Routes.follow [("name", "ann")]
  let bobTimeline ← home bob
  let issued ← send bob Web.Routes.token []
  let some token := ((Html.parse issued).bind (·.byId Web.noticeId)).bind fun n =>
      (n.text.dropPrefix? "Authorization: Bearer ").map (·.toString)
    | return .error [("live: bob gets a token", false)]
  let rows₁ := postsOf (← api port Web.Routes.timeline () none token)
  let idOf (text : String) : Option Nat := (rows₁.find? (·.body.val == text)).map (·.id.toInt.toNat)
  let (some a, some b) := (idOf "hello, rookery", idOf "a second post <b>escaped</b>")
    | return .error [("live: ann's posts are on bob's timeline", false)]
  -- Live timeline via v0.1 `/_lanes/live`: stolen watch token without Bob's session is denied;
  -- Bob's own session receives `watching`, posts + retries, and receives `changed`.
  let posted ← IO.mkRef (none : Option (Http.Response × Http.Response))
  let before ← homePage bob
  let watchToken := (before.header? Http.Live.tokenHeader).getD ""
  let stolenSub ← Testing.Live.post port origin (.create (Testing.Live.watches [watchToken]))
  let sub? ← Testing.Live.subscribe port origin [watchToken] (← sessionOf bob)
  let events ← match sub? with
    | some sub => sub.watch port (timeout_ms := 10000) do
      let beep ← api port Web.Routes.post () () token (postBody (seqOf 1) ⟨"beep", rfl⟩)
      let retried ← api port Web.Routes.post () () token (postBody (seqOf 1) ⟨"beep", rfl⟩)
      posted.set (some (beep, retried))
    | none => pure []
  let some (beep, retried) ← posted.get | return .error [("live: bob posts", false)]
  let some c := postedId beep | return .error [("live: bob's post has an id", false)]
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
  let some d := postedId more | return .error [("live: bob's second post has an id", false)]
  let rows₃ := postsOf (← api port Web.Routes.timeline () none token)
  -- Every post the test made, with the time it was stamped, to order them as the query does.
  let known := rows₂ ++ rows₃.filter (!rows₂.contains ·)
  let limited ← api port Web.Routes.post () () token (postBody (seqOf 4) ⟨"one too many", rfl⟩)
  let reused ← api port Web.Routes.post () () token (postBody (seqOf 4) ⟨"another", rfl⟩)
  let stale ← api port Web.Routes.post () () token (postBody (seqOf 2) ⟨"old", rfl⟩)
  let forged ← api port Web.Routes.timeline () none (String.ofList (token.toList.set 0
    (if token.front == 'f' then 'e' else 'f')))
  let noToken ← ann.send Web.Routes.post () () [("body", "no form token")]
  let beforeKill ← home bob
  -- A browser that kept ann's cookie after she logged out.
  if let some c ← ann.cookie sessionCookie then kept.keep { name := sessionCookie, value := c }
  let bobName : Name := ⟨"bob", rfl⟩
  let profileIn ← once kept Web.Routes.profile bobName none
  let keptCookies ← sessionOf kept
  let liveIn ← Testing.Live.subscribe port origin [] keptCookies
  let loggedOut ← send ann Web.Routes.logOut []
  let afterLogOut ← once kept Web.Routes.home () none
  let profileOut ← once kept Web.Routes.profile bobName none
  let liveOut ← Testing.Live.post port origin (.create []) keptCookies
  return .ok { token, known, b, c, d, results := [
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
      sub?.isSome && ids (body before) == newestFirst rows₁ [a, b]
        && events.any (·.event == some "changed") && ids (body after) == newestFirst rows₂ [a, b, c]),
    ("live: another client without bob's session is refused bob's watch token (403, denied)",
      stolenSub.status == 403 && Testing.Live.answer? stolenSub matches some (.err "denied" _)),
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
    ("live: after logging out the kept cookie's home is the log-in page",
      shows loggedOut "Logged out." && status afterLogOut == 200
        && page afterLogOut fun p => (p.byId Web.timelineId).isNone && (p.formFor? Web.Routes.logIn ()).isSome),
    ("live: a session logged out is logged out on every route: the profile a kept cookie asks for is the one anyone sees",
      (page profileIn fun p => (p.formFor? Web.Routes.unfollow ()).isSome) && status profileOut == 200
        && page profileOut fun p => (p.formFor? Web.Routes.follow ()).isNone
          && (p.formFor? Web.Routes.unfollow ()).isNone && (p.formFor? Web.Routes.logOut ()).isNone),
    ("live: a session logged out is refused a live subscription (401), as it was not before",
      liveIn.isSome && liveOut.status == 401) ] }

/-- Full live HTTP + PostgreSQL 16 test suite on `Site.serve`. -/
def run (pg : Postgres.Client.Config) : IO (List (String × Bool)) := Lanes.block do
  let migNames := (Db.Migration.postgresFiles migrations).map (·.1)
  let errors ← Postgres.Database.once pg (Postgres.reset RookeryDb.schema migNames [{}])
  unless errors.isEmpty do return [(s!"live: the tables are dropped: {errors}", false)]
  let ann ← browser 0
  let bob ← browser 0
  let kept ← browser 0
  let some outcome ← withServer (startPg pg) fun port served => firstRun port served ann bob kept
    | return [("live: rookery starts", false)]
  let r ← match outcome with
    | .ok r => pure r
    | .error results => return results
  -- Killed with SIGKILL, restarted at a higher Argon2id cost: everything persists in PostgreSQL.
  let annName : Name := ⟨"ann", rfl⟩
  let firstHash ← storedHash pg annName
  let restarted ← withServer (startPg pg (mem_kib := 2000)) fun port _ => do
    let bobAgain ← home (bob.at port)
    let annAgain ← logIn (ann.at port) "ann" "ann password"
    let secondHash ← storedHash pg annName
    let annStillOut ← once (kept.at port) Web.Routes.home () none
    let taken ← (← browser port).send Web.Routes.signUp () () [("name", "ann"), ("password", "another one")]
    let retriedAgain ← api port Web.Routes.post () () r.token (postBody (seqOf 1) ⟨"beep", rfl⟩)
    return [
      ("live: after SIGKILL and a restart, posts, follows and sessions persist",
        ids bobAgain == newestFirst r.known [r.b, r.c, r.d] && annAgain && shows taken "That name is taken"),
      ("live: a session closed before the restart stays closed",
        status annStillOut == 200 && page annStillOut fun p => (p.byId Web.timelineId).isNone),
      ("live: a post retried with its seq after restart is not posted again",
        retriedAgain.status == 409),
      ("live: password is checked against stored hash and rehashed at new Argon2id cost",
        firstHash.any (shows ·.val "m=1000,") && secondHash.any (shows ·.val "m=2000,")) ]
  -- Five wrong passwords lock this visitor out, its right password refused (429).
  let locking ← withServer (startPg pg (mem_kib := 2000)) fun port _ => do
    let guess ← browser port
    for _ in [0:5] do
      discard <| guess.send Web.Routes.logIn () () [("name", "ann"), ("password", "wrong guess")]
    return status (← guess.send Web.Routes.logIn () () [("name", "ann"), ("password", "ann password")])
  return r.results ++ restarted.getD [("live: rookery starts again", false)] ++
    [("live: five wrong passwords lock the visitor out (429), its right password refused",
      locking == some 429)]

end Rookery.Live
