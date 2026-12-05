import Lanes
import Lanes.Check
import Lanes.Db.Check
import Lanes.Testing
import Counter.Web
import Lanes.Services.Postgres
import Lanes.Services.Postgres.Testing

/-!
`lake test`: the model check, the search for a counterexample to the invariant, pure HTTP loopback
tests, the proofs, the application on the store in memory, and, when `LANES_POSTGRES=host:port`
names a PostgreSQL, the application on it.

The model check runs the relay beside the store's model (`Lanes/Db/Model.lean`), on a small
instance: a limit of 2 and three increments in any order, the process restarting once. Every
invariant has a `sometimes` property next to it that shows the interesting states are reached.

It then builds the proofs and their axiom gate, which this file does not import, so that a
broken proof does not stop the checks. It exits 0 when every check explored its whole instance
and the proofs build, 1 when something failed, and 2 when a check passed but hit a bound.
`lake test -- --json` prints the results as JSON instead, each with its kind: check, proof or
test.
-/

open Lanes Counter Std.Async

def config : Config := { limit := 2 }

def requests : List (Nat × Request) := [(1, .increment), (2, .increment), (3, .increment)]

def check :=
  Db.checkModel (handler config) (Db.Db.empty schema) requests
    [ .always "every count stays between 0 and its limit, in any database the store may hold" fun w =>
        w.dbs.all fun db => decide (Within config db),
      .sometimes "the count reaches its limit" fun w =>
        w.dbs.any fun db => (counts.rowsOf db).any (·.value.toInt == config.limit),
      .sometimes "an increment is refused" fun w => w.clients.answered.any (!·.2.applied) ]

/-- The invariant, tried from every small database that satisfies it, reachable or not: what a
proof that `preserves` leaves unproved is looked for here first. `lake exe check find`
runs these alone, and `--rows`, `--work` and a name choose bounds and searches (`Find.command`). -/
def searches : List Find.Search :=
  [(Find.Problem.of (handler config) [{ name := "every count is within the limit", holds := Within config }]
    schema (isQuery := fun q => (queries config q).isSome)).toSearch
      "every transaction keeps every count within the limit",
    (Find.Migration.Problem.of first [{ name := "no count", holds := fun db => db.rows counts.table.name = [] }]
      [{ name := "every count is within the limit", holds := Within config }] []).toSearch
      "the first migration keeps every count within the limit"]

/-- `migrations/0001_counts.sql` against `first`, on PostgreSQL, from the database without
tables: what differs. -/
def firstCompared (pg : Postgres.Client.Config) : Async (List String) := do
  let sql ← IO.FS.readFile "migrations/0001_counts.sql"
  let .ok s ← Postgres.connect pg | return ["connects"]
  let result ← Postgres.Typed.runMigration s [] {} sql (first.schema [])
  s.close
  return match result with
    | .ok (catalog, got) => catalog ++ Postgres.Migration.differs first {} got
    | .error e => [e]

def text (r : Http.Response) : String := (String.fromUTF8? r.body).getD ""

def shows (page needle : String) : Bool := (page.splitOn needle).length > 1

def fetch (port : UInt16) (method : Http.Method) (path : List String)
    (headers : List (String × String) := []) : IO String := do
  return text (← Http.Client.fetch port { method, path, headers })

/-- Pure front-end tests through `Http.RouterLoopback`, with no socket: server-rendered home page,
default security headers, same-origin CSRF enforcement, incrementing to the limit, htmx fragments,
and 404s. -/
def loopback : List (String × Bool) :=
  let origin := "http://127.0.0.1:8080"
  let lb0 := Http.RouterLoopback.start (Web.router origin) (handler config) (Db.Db.empty schema)
  let (lb1, home) := lb0.get Web.Routes.home ()
  let (lb2, r1) := lb1.postForm Web.Routes.increment () []
    [("hx-request", "true"), ("origin", origin)]
  let (lb3, crossOrigin) := lb2.postForm Web.Routes.increment () []
    [("origin", "https://evil.example")]
  let (lb4, crossSite) := lb3.postForm Web.Routes.increment () []
    [("sec-fetch-site", "cross-site")]
  let (lb4b, noOrigin) := lb4.postForm Web.Routes.increment () []
  let (lb5, r2) := lb4b.postForm Web.Routes.increment () [] [("origin", origin)]
  let (lb6, r3) := lb5.postForm Web.Routes.increment () [] [("origin", origin)]
  let (lb7, frag) := lb6.get Web.Routes.count ()
  let (_, missing) := lb7.send { method := .get, path := ["missing"] }
  [ ("counter: GET / server-renders Count: 0 with default security headers",
      home.status == 200 && shows (text home) "Count: 0"
        && home.header? "x-content-type-options" == some "nosniff"
        && home.header? "content-security-policy" == some "frame-ancestors 'none'"),
    ("counter: cross-site or originless POST /increment is refused with 403",
      crossOrigin.status == 403 && crossSite.status == 403 && noOrigin.status == 403),
    ("counter: POST /increment renders an htmx fragment and a full page for form posts",
      r1.status == 200 && shows (text r1) "Count: 1" && !shows (text r1) "<!DOCTYPE html>"
        && r2.status == 200 && shows (text r2) "Count: 2" && shows (text r2) "<!DOCTYPE html>"),
    ("counter: a third increment reports the limit and GET /count stays at 2",
      r3.status == 200 && shows (text r3) "at its limit"
        && frag.status == 200 && shows (text frag) "Count: 2"),
    ("counter: an unknown route returns 404", missing.status == 404) ]

/-- The store a process of the application starts on: the database, counting its calls. -/
def database (pg : Postgres.Client.Config) (migrations : List (String × String)) :
    IO Postgres.Database := do
  return { pool := ← Postgres.Pool.new pg, migrations, counts := some (← Db.Counts.new) }

/-- Read the test PostgreSQL connection from `LANES_POSTGRES` (`host:port`, `postgresql://` URI, or
libpq `keyword=value` pairs) and `Postgres.Client.fromEnv` (`DATABASE_URL`, `PGUSER`, `PGDATABASE`,
`PGPASSWORD`, …). -/
def postgresConfig (spec : String) : IO (Except String Postgres.Client.Config) := do
  let conninfo ←
    if (spec.splitOn "://").length > 1 || (spec.splitOn "=").length > 1 then
      pure spec
    else match spec.splitOn ":" with
      | [host, portText] => pure s!"host={host} port={portText}"
      | _ =>
        match ← IO.getEnv "DATABASE_URL" with
        | some url =>
          if !url.isEmpty then pure url
          else return .error "LANES_POSTGRES is host:port, a postgresql:// URI, or libpq keyword=value pairs"
        | none => return .error "LANES_POSTGRES is host:port, a postgresql:// URI, or libpq keyword=value pairs"
  try
    return .ok (← Postgres.Client.fromEnv conninfo)
  catch e =>
    return .error (toString e)

def testOrigin : String := "http://127.0.0.1"

/-- The application on PostgreSQL, from tables that hold nothing: it counts, its metrics page
shows the store's calls, it refuses to start on a table that differs from the declared one, and a
restart keeps the count. -/
def live : IO (List (String × Bool)) := do
  let some spec ← IO.getEnv "LANES_POSTGRES"
    | return ← Lanes.Testing.skip "counter on PostgreSQL" .postgres
  if spec.isEmpty then return ← Lanes.Testing.skip "counter on PostgreSQL" .postgres
  let .ok pg ← postgresConfig spec | return [("LANES_POSTGRES is host:port, URI, or conninfo", false)]
  let migrations ← Postgres.Typed.readMigrations "migrations"
  let errors ← (Postgres.Typed.reset pg schema (migrations.map (·.1))).block
  unless errors.isEmpty do return [(s!"counter: the tables are dropped: {errors}", false)]
  let compared ← (firstCompared pg).block
  let starts ← [0, 1].mapM fun _ => IO.asTask (Postgres.Typed.prepare pg schema migrations).block
  let prepared ← starts.mapM fun t => (IO.wait t : IO _)
  let server : Http.ServerConfig := { port := 0, ops := { metricsPath := some "/metrics" } }
  let db1 ← database pg migrations
  let .ok first ← (Web.start db1 server config (origin := some testOrigin)).block
    | do Lanes.block db1.close; return [("counter: the migrations make the declared tables", false)]
  let port := first.port
  for _ in [0:3] do discard <| fetch port .post ["increment"] [("origin", testOrigin)]
  let counted ← fetch port .get ["count"]
  let metrics ← fetch port .get ["metrics"]
  Lanes.block first.stop
  Lanes.block db1.close
  let other := { counts.table with columns := counts.table.columns ++ [{ name := "extra", ty := .int }] }
  let db2 ← database pg migrations
  let refused ← match ← (Db.Store.start db2 { program config with schema := [other] }).block with
    | .ok _ => pure false
    | .error problems => pure !problems.isEmpty
  Lanes.block db2.close
  let db3 ← database pg migrations
  let .ok again ← (Web.start db3 server config (origin := some testOrigin)).block
    | do Lanes.block db3.close; return [("counter: it starts again on the same tables", false)]
  let port := again.port
  let kept ← fetch port .get ["count"]
  Lanes.block again.stop
  Lanes.block db3.close
  return [
    ("counter: on PostgreSQL, migrations/0001_counts.sql makes what `first` gives", compared.isEmpty),
    ("counter: two instances started at once run the migrations once, and both may start",
      prepared.all fun | Except.ok [] => true | _ => false),
    ("counter: on PostgreSQL, three increments with a limit of 2 count to 2", shows counted "Count: 2"),
    ("counter: the metrics page counts the store's calls by kind",
      shows metrics "lanes_store_calls_ended_total{kind=\"increment\",outcome=\"committed\"} 3\n"
        && shows metrics "lanes_store_calls_total{kind=\"read\"} 1\n"),
    ("counter: it refuses to start on a table that differs from the declared one", refused),
    ("counter: a restart keeps the count", shows kept "Count: 2") ]

/-- The application on the store in memory, which needs no database: it counts, its metrics page
shows the store's calls, it refuses a table that differs from the one the store holds, and a new
store holds no count. -/
def inMemory : IO (List (String × Bool)) := do
  let store ← Db.Memory.Database.new (counts := some (← Db.Counts.new)) (migrations := migrations)
  let server : Http.ServerConfig := { port := 0, ops := { metricsPath := some "/metrics" } }
  let missingOrigin ← (Web.start store server config).block
  let badPg ← postgresConfig "port=notanumber"
  let .ok running ← (Web.start store server config (origin := some testOrigin)).block
    | return [("counter: it starts on the store in memory", false)]
  let port := running.port
  for _ in [0:3] do discard <| fetch port .post ["increment"] [("origin", testOrigin)]
  let counted ← fetch port .get ["count"]
  let metrics ← fetch port .get ["metrics"]
  Lanes.block running.stop
  let other := { counts.table with columns := counts.table.columns ++ [{ name := "extra", ty := .int }] }
  let refused ← match ← (Db.Store.start store { program config with schema := [other] }).block with
    | .ok _ => pure false
    | .error problems => pure !problems.isEmpty
  let .ok fresh ← (Web.start (← Db.Memory.Database.new) server config (origin := some testOrigin)).block
    | return [("counter: it starts on a new store in memory", false)]
  let port := fresh.port
  let lost ← fetch port .get ["count"]
  Lanes.block fresh.stop
  return [
    ("counter: Web.start refuses ephemeral port 0 without an explicit origin",
      missingOrigin matches .error _
        && (Web.defaultOrigin { host := "127.0.0.1", port := 8080 } none matches .ok "http://127.0.0.1:8080")),
    ("counter: postgresConfig returns .error on malformed conninfo instead of throwing",
      badPg matches .error _),
    ("counter: in memory, three increments with a limit of 2 count to 2", shows counted "Count: 2"),
    ("counter: in memory, the metrics page counts the store's calls by kind",
      shows metrics "lanes_store_calls_ended_total{kind=\"increment\",outcome=\"committed\"} 3\n"),
    ("counter: in memory, a table that differs from the one the store holds is refused", refused),
    ("counter: a new store in memory holds no count", shows lost "Count: 0") ]

def main (args : List String) : IO UInt32 := do
  if let some find := Find.command args searches then return ← find
  let report := check
  Testing.report args
    ([.check "the counter beside the store's model, with a limit of 2 and three increments" report
        (report.renderModel (fun _ => "") reprStr)]
    ++ searches.map (·.result)
    ++ [← Testing.build "the proofs and their axiom gate" ["Proofs.Axioms"]]
    ++ Testing.Result.tests (loopback ++ (← inMemory) ++ (← live)))
