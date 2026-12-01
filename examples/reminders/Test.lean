import Reminders.Check
import Reminders.Serve
import Lanes.Services.Postgres
import Lanes.Services.Postgres.Testing
import Lanes.Testing

/-!
`lake test`: the model checks of `Reminders.Check`, then, when `LANES_POSTGRES=host:port` names
a PostgreSQL (`scripts/postgres-test-server`), the application over HTTP on it, driven by the
test kit's browser, with the kit's identity provider. A member signs in; one who is not, and a
form without the member's token, are refused. A local notification service answers `503` to
the first two deliveries of a reminder and takes the third; the reminder is sent with the same
`Idempotency-Key` each time. A reminder due in an hour waits, and is cancelled. Then the server
is stopped and started again on the same database and key: the session still lets its member
in, what was sent stays sent, nothing is delivered again, and the cancelled reminder stays
cancelled.
-/

open Std Std.Async Lanes Lanes.Http Reminders

/-- A service that answers `503` to the first two deliveries under a key and takes the third,
and tells how many deliveries a key had (`GET /count?key=`). -/
abbrev notifySig := Server.sig (ReqId × Request) (ReqId × Response)

def notify : Service (ReqId × Request) (ReqId × Response) (List (String × Nat)) where
  init := []
  step := fun seen (id, request) =>
    match request.method with
    | .get =>
      let key := (request.query.lookup "key").getD ""
      (seen, [(id, .text s!"{(seen.lookup key).getD 0}")])
    | _ =>
      let key := (request.header? "idempotency-key").getD ""
      let n := (seen.lookup key).getD 0 + 1
      ((key, n) :: seen.filter (·.1 != key), [(id, if n ≤ 2 then .text "busy" 503 else .text "taken")])

def notifyBridge : Bridge notifySig where
  decode id request := .ok (id, request)
  encode := some

def deliveries (port : UInt16) (key : String) : Async Nat := do
  let r ← Client.exchange
    { host := "127.0.0.1", port, request := { method := .get, path := ["count"], query := [("key", key)] } } {}
  return ((Testing.text r).toNat?).getD 0

def origin : String := "http://reminders.test"

def ada : Testing.OAuth.User := { subject := "ada" }
def eve : Testing.OAuth.User := { subject := "eve" }

/-- The id the page shows for the reminder that says `work`: the store gave it, so the test
reads it. -/
def idOf (page : Option Http.Response) (work : String) : String :=
  let before := ((Testing.text page).splitOn s!" ms: {work} (").headD ""
  ((before.splitOn "#").getLast?.map fun rest => String.ofList (rest.toList.takeWhile Char.isDigit)).getD ""

/-- Whether the browser's page shows `text` within eight seconds. -/
def shown (b : Testing.Browser) (text : String) : Async Bool :=
  Testing.waitFor 8000 (every_ms := 50) do return Testing.shows (← b.get []) text

/-- Adding `runs` (`Reminders.runs_keeps`), checked on every database of three reminders made
before it. -/
def runsSearch : Find.Migration.Problem :=
  .of runs [{ name := "no two reminders have one id", holds := fun db => Distinct (queue.jobsBeforeRuns db) }]
    [{ name := "no two reminders have one id, with runs", holds := fun db => Distinct (Check.jobsOf db) }]
    [queue.tableBeforeRuns]
    (reaches := [{ name := "a reminder that has not run", holds := fun db => (Check.jobsOf db).any (·.runs == 0) }])
    (only := [(queue.name, [("work", [.text "w"]), ("due_ms", [.int 5]), ("status", [.int 0, .int 2]),
      ("attempts", [.int 1]), ("lease", [.int 0]), ("every_ms", [.int 0]), ("note", [.text ""])])])

/-- The migrations make the declared tables: those `first` makes, then `runs`'s in place. -/
def migrationsDeclared : Bool :=
  let made := migrations.foldl (fun tables m => m.schema tables) []
  made.length == schema.length && schema.all made.contains

/-- `migrations/0001_reminders.sql` against `first`, on PostgreSQL, from the database without tables: what
differs. -/
def firstCompared (pg : Postgres.Client.Config) : IO (List String) := do
  let sql ← IO.FS.readFile "migrations/0001_reminders.sql"
  let .ok s ← (Postgres.connect pg).block | return ["connects"]
  let result ← (Postgres.Typed.runMigration s [] {} sql (first.schema [])).block
  (s.close).block
  return match result with
    | .ok (catalog, got) => catalog ++ Postgres.Migration.differs first {} got
    | .error e => [e]

/-- `migrations/0002_runs.sql` against `runs`, on PostgreSQL, from each database the search tries:
what differs. -/
def runsCompared (pg : Postgres.Client.Config) : IO (List String) := do
  let sql ← IO.FS.readFile "migrations/0002_runs.sql"
  let .ok s ← (Postgres.connect pg).block | return ["connects"]
  let p := runsSearch
  let mut wrong := []
  for sel in (Find.Migration.selections p.candidates p.rows_max).filter p.keyedSel do
    let db := p.dbOf sel
    match ← (Postgres.Typed.runMigration s [queue.tableBeforeRuns] db sql (runs.schema [queue.tableBeforeRuns])).block with
    | .ok (catalog, got) => wrong := wrong ++ catalog ++ Postgres.Migration.differs runs db got
    | .error e => wrong := wrong ++ [e]
  (s.close).block
  return wrong

/-- The sequence the reminders' ids are drawn from, which a migration creates. -/
def ids : Postgres.Sql.Sequence := {}

/-- The store a process of the site starts on. -/
def database (pg : Postgres.Client.Config) (migrations : List (String × String)) :
    IO Postgres.Database := do
  return { pool := ← Postgres.Pool.new pg, migrations, source := some (← Postgres.Typed.Source.new ids) }

def deployment (notifyPort : UInt16) (provider : Testing.OAuth.Fake) : Serve.Deployment :=
  { config := { jobs := { attempts_max := 4, lease_ms := 3000, backoff_ms := 50, backoff_max_ms := 200 } }
    settings := { keys := .of (.of "the key of the test".toUTF8), origin, members := ["ada@example.com"]
                  providers := ["id"] }
    signIn := { providers := [(provider.oidc "id", provider.client origin "id")], secure := false
                http := { timeout_ms := 5000 } }
    server := { port := 0 }
    notify := { host := "127.0.0.1", port := notifyPort, request := { method := .post, path := ["notify"] } }
    attempt_ms := 1000, poll_ms := 50 }

def live : IO (List (String × Bool)) := do
  let some spec ← IO.getEnv "LANES_POSTGRES"
    | return ← Lanes.Testing.skip "reminders on postgres" .postgres
  unless ← Testing.OAuth.hasOpenssl do
    return ← Lanes.Testing.skip "reminders on postgres" .openssl
  let [host, portText] := spec.splitOn ":" | return [("LANES_POSTGRES is host:port", false)]
  let pg : Postgres.Client.Config :=
    { host, port := portText.toNat!.toUInt16, sslmode := .disable,
      conn := { user := "lanes_trust", database := "lanes_test" } }
  let migrations ← Postgres.Typed.readMigrations "migrations"
  let errors ← (Postgres.Typed.reset pg schema (migrations.map (·.1)) [ids]).block
  unless errors.isEmpty do return [(s!"reminders on postgres: the table is dropped: {errors}", false)]
  let differs := (← firstCompared pg) ++ (← runsCompared pg)
  for d in differs.take 3 do IO.println s!"  {d}"
  let compared := ("reminders: on PostgreSQL, migrations/0001_reminders.sql makes what `first` gives, and \
    migrations/0002_runs.sql leaves what `runs` gives", differs.isEmpty)
  Lanes.block do
    let provider ← Testing.OAuth.Fake.start
    return compared :: (← try flow pg migrations provider finally provider.stop)

where
  flow (pg : Postgres.Client.Config) (migrations : List (String × String))
      (provider : Testing.OAuth.Fake) : Async (List (String × Bool)) := do
    let service ← Testing.served (.actors (Server.system notify) notifyBridge) { port := 0 }
    let some notifyPort := service.port | return [("the notification service reports its port", false)]
    let d := deployment notifyPort provider
    let first ← Serve.start (← database pg migrations) d
    let some port := first.server.port | return [("the server reports its port", false)]
    let b ← Testing.Browser.new port origin
    let signedOut ← b.get []
    let anonymous ← b.post ["remind"] [("text", "tea"), ("in", "0")]
    let outsider ← Testing.Browser.new port origin
    let refused ← Testing.OAuth.signIn outsider provider "id" eve
    let signedIn ← Testing.OAuth.signIn b provider "id" ada
    let page ← b.get []
    let forged ← b.post ["remind"] [("text", "forged"), ("in", "0")]
    discard <| b.submit page ["remind"] [("text", "tea"), ("in", "0")]
    let sent ← shown b "tea (sent)"
    discard <| b.submit page ["remind"] [("text", "later"), ("in", "3600")]
    let waiting ← shown b "later (waiting)"
    let listed ← b.get []
    discard <| b.submit listed ["cancel", idOf listed "later"]
    let cancelled ← shown b "later (cancelled)"
    first.stop
    let again ← Serve.start (← database pg migrations) d
    let some port := again.server.port | return [("the server reports its port again", false)]
    let restarted ← (b.at port).get []
    -- Time for a delivery that must not happen.
    Async.sleep 300
    again.stop
    let tries ← deliveries notifyPort s!"reminder:{idOf listed "tea"}:0"
    service.stop
    return [
      ("reminders: signed out, the site offers the sign-in and takes no reminder",
        Testing.shows signedOut "Sign in with id" && Testing.status anonymous == 303),
      ("reminders: a member signs in; one the site does not list is refused",
        Testing.status signedIn == 303 && Testing.status refused == 403),
      ("reminders: a form without the member's token is refused", Testing.status forged == 403),
      ("reminders: a reminder the service refuses twice is sent on its third attempt, under one key",
        sent && tries == 3),
      ("reminders: a reminder due later waits", waiting),
      ("reminders: a reminder that waits is cancelled", cancelled),
      ("reminders: after a restart the session lets its member in, the reminders are as they were, and none is delivered again",
        Testing.shows restarted "tea (sent)" && Testing.shows restarted "later (cancelled)"
          && !Testing.shows restarted "forged" && tries == 3) ]

def main (args : List String) : IO UInt32 := do
  let delivered := Check.delivered
  let cancelled := Check.cancelled
  let checks := [
    Lanes.Testing.Result.check
      "reminders: checked beside the store's model and a service that refuses, answers unknown or never"
      delivered delivered.renderSystem,
    Lanes.Testing.Result.check "reminders: a reminder cancelled, and the bound on those that wait"
      cancelled cancelled.renderSystem,
    (runsSearch.toSearch "reminders: adding runs keeps no two reminders under one id").result,
    .ofBool .test "reminders: the migrations make the declared tables" migrationsDeclared ]
  Lanes.Testing.report args (checks ++ Lanes.Testing.Result.tests (← live))
