import Lanes
import Lanes.Testing
import Counter.Web
import Lanes.Services.Postgres
import Lanes.Services.Postgres.Testing

/-!
`lake test`: the model check, the search for a counterexample to the invariant, the proofs, the
application on the store in memory, and, when `LANES_POSTGRES=host:port` names a PostgreSQL, the
application on it.

The model check runs the relay beside the store's model (`Lanes/Db/Model.lean`), on a small
instance: a limit of 2 and three increments in any order, the process restarting once. The store
answers each call with what one run of its transaction gives, fails it, or loses its answer; a
lost `COMMIT` may have taken effect, or may take effect at any later moment, or never, and the
model keeps every database consistent with what the relay has seen. Every invariant has a
`sometimes` property next to it that shows the interesting states are reached (rule 5.3).

It then builds the proofs and their axiom gate, which this file does not import, so that a
broken proof does not stop the checks. It exits 0 when every check explored its whole instance
and the proofs build, 1 when something failed, and 2 when a check passed but hit a bound.
`lake test -- --json` prints the results as JSON instead, each with its kind: check, proof or
test.
-/

open Lanes Counter Std.Async

/-- The browser: the requests still to send, and what the relay answered. -/
structure Browser where
  toSend : List (Nat × Request)
  answered : List (Nat × Response) := []
  deriving DecidableEq, Hashable

instance : BEq Browser := instBEqOfDecidableEq

def browser (requests : List (Nat × Request)) :
    Outside (Db.Relay.sig Request Response) Browser where
  init := { toSend := requests }
  allow d
    | .request n r => if (n, r) ∈ d.toSend then some { d with toSend := d.toSend.erase (n, r) } else none
    | .store _ => none
  observe d
    | .answered n r => { d with answered := d.answered ++ [(n, r)] }
    | _ => d

def config : Config := { limit := 2 }

abbrev D := Browser × Db.State Request Response

def world (requests : List (Nat × Request)) :=
  (browser requests).both
    (Db.outside {} (handler config) (Db.Db.empty schema) (Db.Relay.port Request Response))
    fun x => x matches .request ..

def samples (d : D) : List (Db.Relay.In Request Response) :=
  d.1.toSend.map (fun (n, r) => .request n r)
    ++ Db.samples (handler config) (Db.Relay.port Request Response) true true d.2

def countsOf (db : Db.Db) : List Count := (db.rows counts.table.name).filterMap counts.ofRow

def requests : List (Nat × Request) := [(1, .increment), (2, .increment), (3, .increment)]

def check :=
  Check.system (Db.Relay.system Request Response)
    { env := { mayRestart := true }, driver := (world requests).driver samples, maxRestarts := 1 }
    [ .always "the count never passes its limit, in any database the store may hold" fun w =>
        w.driver.2.worlds.all fun world => (countsOf world.db).all (·.value.toInt ≤ config.limit),
      .sometimes "the count reaches its limit" fun w =>
        w.driver.2.worlds.any fun world => (countsOf world.db).any (·.value.toInt == config.limit),
      .sometimes "an increment is refused" fun w => w.driver.1.answered.any (!·.2.applied) ]
    {}

/-- The invariant, tried from every small database that satisfies it, reachable or not: what a
proof that `preserves` leaves unproved is looked for here first (rule 5.1). `lake exe check find`
runs these alone, and `--rows`, `--work` and a name choose bounds and searches (`Find.command`).
An actor's invariant is searched the same way, with `Find.Actor.Problem.of`. -/
def searches : List Find.Search :=
  [(Find.Problem.of (handler config) [{ name := "every count is within the limit", holds := Within config }]
    schema (isQuery := fun q => (queries config q).isSome)).toSearch
      "every transaction keeps every count within the limit",
    (Find.Migration.Problem.of first [{ name := "no count", holds := fun db => db.rows counts.table.name = [] }]
      [{ name := "every count is within the limit", holds := Within config }] []).toSearch
      "the first migration keeps every count within the limit"]

/-- `migrations/0001_counts.sql` against `first`, on PostgreSQL, from the database without
tables: what differs. A later migration is compared from each database its search tries. -/
def firstCompared (pg : Postgres.Client.Config) : Async (List String) := do
  let sql ← IO.FS.readFile "migrations/0001_counts.sql"
  let .ok s ← Postgres.connect pg | return ["connects"]
  let result ← Postgres.Typed.runMigration s [] {} sql (first.schema [])
  s.close
  return match result with
    | .ok (catalog, got) => catalog ++ Postgres.Migration.differs first {} got
    | .error e => [e]

def fetch (port : UInt16) (method : Http.Method) (path : List String) : Async String := do
  let r ← Http.Client.exchange { host := "127.0.0.1", port, request := { method, path } } {}
  return (r.bind fun r => String.fromUTF8? r.body).getD ""

def shows (page text : String) : Bool := (page.splitOn text).length > 1

/-- The store a process of the application starts on: the database, counting its calls. -/
def database (pg : Postgres.Client.Config) (migrations : List (String × String)) :
    IO Postgres.Database := do
  return { pool := ← Postgres.Pool.new pg, migrations, counts := some (← Db.Counts.new) }

/-- The application on PostgreSQL, from tables that hold nothing: it counts, its metrics page
shows the store's calls, it refuses to start on a table that differs from the declared one, and a
restart keeps the count. -/
def live : IO (List (String × Bool)) := do
  let some spec ← IO.getEnv "LANES_POSTGRES"
    | return ← Lanes.Testing.skip "counter on PostgreSQL" .postgres
  let [host, portText] := spec.splitOn ":" | return [("LANES_POSTGRES is host:port", false)]
  let pg : Postgres.Client.Config :=
    { host, port := (portText.toNat?.getD 5432).toUInt16, sslmode := .disable,
      conn := { user := "lanes_trust", database := "lanes_test" } }
  let migrations ← Postgres.Typed.readMigrations "migrations"
  Lanes.block do
    let errors ← Postgres.Typed.reset pg schema (migrations.map (·.1))
    unless errors.isEmpty do return [(s!"counter: the tables are dropped: {errors}", false)]
    let compared ← firstCompared pg
    let starts ← [0, 1].mapM fun _ => IO.asTask (Postgres.Typed.prepare pg schema migrations).block
    let prepared ← starts.mapM fun t => (IO.wait t : IO _)
    let server : Http.ServerConfig := { port := 0, ops := { metricsPath := some "/metrics" } }
    let .ok first ← Web.start (← database pg migrations) server config
      | return [("counter: the migrations make the declared tables", false)]
    let some port := first.port | return [("counter: the server reports its port", false)]
    for _ in [0:3] do discard <| fetch port .post ["increment"]
    let counted ← fetch port .get ["count"]
    let metrics ← fetch port .get ["metrics"]
    first.stop
    let other := { counts.table with columns := counts.table.columns ++ [{ name := "extra", ty := .int }] }
    let refused ← match ← Db.Store.start (← database pg migrations) { program config with schema := [other] } with
      | .ok _ => pure false
      | .error problems => pure !problems.isEmpty
    let .ok again ← Web.start (← database pg migrations) server config
      | return [("counter: it starts again on the same tables", false)]
    let some port := again.port | return [("counter: the server reports its port again", false)]
    let kept ← fetch port .get ["count"]
    again.stop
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
def inMemory : IO (List (String × Bool)) := Lanes.block do
  let store ← Db.Memory.Database.new (counts := some (← Db.Counts.new)) (migrations := migrations)
  let server : Http.ServerConfig := { port := 0, ops := { metricsPath := some "/metrics" } }
  let .ok running ← Web.start store server config
    | return [("counter: it starts on the store in memory", false)]
  let some port := running.port | return [("counter: the server reports its port", false)]
  for _ in [0:3] do discard <| fetch port .post ["increment"]
  let counted ← fetch port .get ["count"]
  let metrics ← fetch port .get ["metrics"]
  running.stop
  let other := { counts.table with columns := counts.table.columns ++ [{ name := "extra", ty := .int }] }
  let refused ← match ← Db.Store.start store { program config with schema := [other] } with
    | .ok _ => pure false
    | .error problems => pure !problems.isEmpty
  let .ok fresh ← Web.start (← Db.Memory.Database.new) server config
    | return [("counter: it starts on a new store in memory", false)]
  let some port := fresh.port | return [("counter: the server reports its port again", false)]
  let lost ← fetch port .get ["count"]
  fresh.stop
  return [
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
        report.renderSystem]
    ++ searches.map (·.result)
    ++ [← Testing.build "the proofs and their axiom gate" ["Counter.Proofs.Axioms"]]
    ++ Testing.Result.tests ((← inMemory) ++ (← live)))
