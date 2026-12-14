/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lanes.Services.Postgres.IO.Database
import Lanes.Services.Postgres.Testing
import LanesTests.Live
import LanesTests.Oracle.Service.Wire

/-!
The client against a real PostgreSQL server, when one is there: `LANES_POSTGRES=host:port`
names it, set up as `scripts/postgres-test-server` sets one up (a database `lanes_test`, and
users `lanes_trust`, `lanes_md5` with password `md5-pw` stored as MD5, `lanes_scram` with
`scram-pw` stored as SCRAM, `lanes_clear` with `clear-pw` asked in cleartext). Without it the
tests are skipped (`Testing.skip`). `LANES_POSTGRES` may be any form `Postgres.Testing.config`
reads; the checks run on its configuration as given, the fixture's users on its server, database
and TLS, and the checks of the wire, of `localhost` and of libpq's variables at its host and port. `scripts/with-postgres` makes such a server and runs a command
against it; CI runs them so nightly (`.github/workflows/services.yml`).

Authentication by each method, and a wrong password refused; `localhost` by name, and the
settings of libpq's variables and password file, which `psql` reads too; rows, `NULL`, UTF-8 and errors; a
failed transaction's `COMMIT` rolled back; `BEGIN` sent with a statement; and a request's deadline.
What the driver does runs as `Script`s on a `Postgres.Database`; what the connection
(`Postgres.Conn`) holds is read on the oracles' connection (`Oracle.Service.Wire`).
-/

namespace LanesTests.PostgresLive

open Lanes Lanes.Postgres Std.Async

/-- A `DbM` call on `db`'s runner, at the moment read now. -/
def run (db : Database) {eff : Db.Effect} {S E α : Type} [Db.DbState S] (kind : String)
    (t : Db.DbM eff S E α) : Async (Db.Outcome E α) := do
  let moment ← Moment.read
  match eff, t with
  | .read, q => (db.store S E).query kind moment q
  | .write, t => (db.store S E).txn kind moment t

/-- The server `LANES_POSTGRES` names, read as `Postgres.Testing.config` reads it, the whole
configuration kept; `none` when it names none. A value it cannot read throws, which fails the
group: it is not a skip. -/
def server : IO (Option Client.Config) := do
  let spec := (← IO.getEnv "LANES_POSTGRES").getD ""
  if spec.isEmpty then return none
  match ← Postgres.Testing.config spec with
  | .ok c => return some c
  | .error why => throw (IO.userError why)

/-- `base` as `user` with `password`, on the server, database and TLS of `base`. `legacy` lets
the server skip SCRAM and ask for MD5, as `lanes_md5` and `lanes_clear` need. -/
def config (base : Client.Config) (user : String) (password : Option String)
    (allowCleartext : Bool := false) (legacy : Bool := false) : Client.Config :=
  { base with
    conn :=
      { base.conn with
        user := user
        password := password.map Secret.mk
        allowCleartext := allowCleartext
        allowMd5 := legacy
        requireScram := !legacy } }

/-- What `s` answers on a database of one connection opened on `cfg` for it alone, each call
tried once; else why its connection closed, if one did. -/
def onOne {α : Type} (cfg : Client.Config) (s : Script α) : IO (Except (Option Closing) α) := do
  let db ← Database.open { pool := ← Pool.new cfg { max := 1 }, attempts_max := 1 }
  let answered ← (db.script s).block
  let why ← db.lastFailure
  db.close.block
  return match answered with
    | .ok a => .ok a
    | .aborted e => nomatch e
    | .failed _ | .unknown _ => .error why

def opens (cfg : Client.Config) : IO Bool := do
  match ← onOne cfg (Script.statement { sql := "SELECT current_user" }) with
  | .ok reply =>
    return reply == .rows { columns := ["current_user"], rows := [[some cfg.conn.user]], tag := "SELECT 1" }
  | .error _ => return false

/-- A request's deadline, 300 ms here. A statement that sleeps past it is answered `unknown` at
the deadline, and its connection is then closed to requests. One started 200 ms after another,
while the watcher sleeps towards the first one's deadline, still has 300 ms of its own. A
connection idle for longer than the deadline answers its next request. -/
def deadlines (cfg : Client.Config) : IO (List (String × Bool)) := do
  let cfg := { cfg with timeout_ms := 300 }
  let sleeps := Request.statement { sql := "SELECT pg_sleep(3)::text" }
  let quick := Request.statement { sql := "SELECT 1" }
  let db ← Database.open { pool := ← Pool.new cfg { max := 1 }, attempts_max := 1 }
  let first ← (db.script do
    let first ← Script.exec quick
    return first).block
  IO.sleep 200
  let began ← IO.monoMsNow
  let late ← (db.script do
    let late ← Script.exec sleeps
    let after ← Script.exec quick
    return (late, after)).block
  let took := (← IO.monoMsNow) - began
  discard <| (db.script (Script.exec quick)).block
  IO.sleep 700
  let rested ← (db.script (Script.exec quick)).block
  db.close.block
  return [
    ("postgres live: a request past its deadline is answered unknown, at its own deadline",
      (first matches .ok (.rows _)) && (late matches .ok (.unknown, _)) && 280 ≤ took && took < 1500),
    ("postgres live: a connection whose request passed its deadline takes no other",
      late matches .ok (_, .refused .notReady)),
    ("postgres live: a connection idle for longer than the deadline answers its next request",
      rested matches .ok (.rows _)) ]

/-- `BEGIN` sent with a statement, as the server answers it: the statement's rows from inside
the transaction at the isolation asked for, which then commits; and a statement that fails,
which leaves the transaction `BEGIN` opened failed, so that its `COMMIT` rolls back. -/
def batches (host : String) (port : UInt16) : IO (List (String × Bool)) := do
  let s ← Oracle.Service.Wire.connect host port
  let level := Request.beginThen .serializableReadOnly
    { sql := "SELECT current_setting('transaction_isolation'), current_setting('transaction_read_only'), $1::text",
      params := [some "p"] }
  let rows ← s.exec level
  let open? := (← s.conn.get).status == .inTx
  let ended ← s.exec .commit
  let boom ← s.exec (.beginThen .serializable { sql := "SELECT 1 / 0" })
  let failed := (← s.conn.get).status == .failed
  let undone ← s.exec .commit
  let idle := (← s.conn.get).reusable
  s.close
  return [
    ("postgres live: BEGIN sent with a statement: the statement's rows, read in the transaction it opened",
      (match rows with
        | .rows r => r.rows == [[some "serializable", some "on", some "p"]] && r.tag == "SELECT 1"
        | _ => false) && open? && ended == .committed),
    ("postgres live: a statement that fails after its BEGIN leaves the transaction failed, and its COMMIT rolls back",
      (match boom with | .error fields => fields.any (·.value == "22012") | _ => false)
        && failed && undone == .rolledBack && idle) ]

/-- Statements the connection keeps parsed, as the server holds them: one parsed with its
`BEGIN` and bound in a later transaction, one that does not parse, whose name the next text is
given, and one whose `Bind` fails, which the server holds all the same. -/
def prepares (host : String) (port : UInt16) : IO (List (String × Bool)) := do
  let s ← Oracle.Service.Wire.connect host port
  let kept (sql : String) (param : String) : Statement := { sql, params := [some param], prepare := true }
  let answers (r : Reply) (value : String) : Bool :=
    match r with | .rows r => r.rows == [[some value]] | _ => false
  let fails (r : Reply) (code : String) : Bool :=
    match r with | .error fields => fields.any (·.value == code) | _ => false
  let first ← s.exec (.beginThen .serializable (kept "SELECT $1::bigint + 1" "1"))
  let firstEnded ← s.exec .commit
  let heldOne := (← s.conn.get).prepared
  let second ← s.exec (.beginThen .serializable (kept "SELECT $1::bigint + 1" "41"))
  let secondEnded ← s.exec .commit
  let unparsed ← s.exec (.statement (kept "SELECT nothing_here($1)" "1"))
  let text ← s.exec (.statement (kept "SELECT $1::text" "t"))
  let unbound ← s.exec (.statement (kept "SELECT $1::bigint * 2" "x"))
  let bound ← s.exec (.statement (kept "SELECT $1::bigint * 2" "21"))
  let held := (← s.conn.get).prepared
  let server ← s.exec (.statement
    { sql := "SELECT name || '=' || statement FROM pg_prepared_statements ORDER BY name" })
  s.close
  return [
    ("postgres live: a statement parsed under a name with its BEGIN is bound to it in a later transaction",
      answers first "2" && firstEnded == .committed && heldOne.map (·.1) == ["SELECT $1::bigint + 1"]
        && answers second "42" && secondEnded == .committed),
    ("postgres live: a statement that does not parse leaves its name to the next, and one whose Bind fails is held",
      fails unparsed "42883" && answers text "t" && fails unbound "22P02" && answers bound "42"),
    ("postgres live: the server holds the statements the connection says it holds, under their names",
      held.map (·.1) == ["SELECT $1::bigint + 1", "SELECT $1::text", "SELECT $1::bigint * 2"]
        && (match server with
          | .rows r => r.rows.length == held.length
            && held.all fun (sql, name) => name == Conn.statementName sql && r.rows.contains [some s!"{name}={sql}"]
          | _ => false)) ]

/-- A session whose named statements stop being the ones the connection holds: the request that
finds out is answered `stale` with the server's error, which the driver tries again on another
connection, and the connection closes. `run` changes the session after `sql` is held. -/
def staleRun (host : String) (port : UInt16) (sql : String) (before after : List String)
    (code : String) : IO Bool := do
  let s ← Oracle.Service.Wire.connect host port
  let raw (sql : String) : IO Unit := discard <| s.exec (.statement { sql })
  let kept : Statement := { sql, params := [some "1"], prepare := true }
  for q in before do raw q
  let first ← s.exec (.statement kept)
  for q in after do raw q
  let second ← s.exec (.statement kept)
  let closed := (← s.conn.get).phase == .closed
  let next ← s.exec (.statement kept)
  let found := match second with | .stale fields => fields.any (·.value == code) | _ => false
  let was := if before.isEmpty then first matches .rows _ else true
  return was && found && Lanes.Postgres.Sql.classify second == .dropped && closed && next == .refused .notReady

def stales (host : String) (port : UInt16) : IO (List (String × Bool)) := do
  let discarded ← staleRun host port "SELECT $1::bigint + 2" [] ["DISCARD ALL"] "26000"
  let retyped ← staleRun host port "SELECT v FROM lanes_stale WHERE $1::bigint = 1"
    ["CREATE TEMP TABLE lanes_stale (v bigint)"]
    ["ALTER TABLE lanes_stale ALTER COLUMN v TYPE text"] "0A000"
  let other := "SELECT $1::bigint + 3"
  let held ← do
    let s ← Oracle.Service.Wire.connect host port
    discard <| s.exec (.statement
      { sql := s!"PREPARE {Conn.statementName other}(bigint) AS SELECT $1 - 1000" })
    let r ← s.exec (.statement { sql := other, params := [some "1"], prepare := true })
    let closed := (← s.conn.get).phase == .closed
    pure ((match r with | .stale fields => fields.any (·.value == "42P05") | _ => false)
      && Lanes.Postgres.Sql.classify r == .dropped && closed)
  return [
    ("postgres live: after DISCARD ALL a held statement is answered 26000, to try again, and the connection closes",
      discarded),
    ("postgres live: after a column's type changes a held statement is answered 0A000, to try again, and the connection closes",
      retyped),
    ("postgres live: a name the session held before is answered 42P05, never the other statement's rows, and the connection closes",
      held) ]

def hasPsql : IO Bool := do
  try return (← IO.Process.output { cmd := "psql", args := #["--version"] }).exitCode == 0
  catch _ => return false

/-- `localhost` by name, with the defaults for it; and the settings libpq's variables give, with
a password file, which `psql` reads too where there is one. -/
def byName (port : UInt16) : IO (List (String × Bool)) := do
  let named ← opens
    { host := "localhost", port,
      conn := { user := "lanes_scram", database := "lanes_test", password := some ⟨"scram-pw"⟩ } }
  let dir ← LanesTests.Live.scratch "pgpass"
  IO.FS.createDirAll dir
  let passfile := dir / "pgpass"
  IO.FS.writeFile passfile
    s!"# the test's\nlocalhost:*:lanes_test:lanes_md5:wrong\n*:{port}:lanes\\_test:lanes_scram:scram-pw\n"
  IO.setAccessRights passfile { user := { read := true, write := true } }
  let vars := [("PGHOST", "localhost"), ("PGPORT", toString port), ("PGUSER", "lanes_scram"),
    ("PGDATABASE", "lanes_test"), ("PGPASSFILE", passfile.toString)]
  let env : Env IO := { Env.io with var := fun name => pure (vars.lookup name) }
  let settings ← (Settings.read env).run
  let fromEnv ← match settings with
    | .ok s => opens (.ofSettings s)
    | .error _ => pure false
  let libpq ← if ← hasPsql then do
      let env := (vars.map fun (n, v) => (n, some v)).toArray
        ++ #[("PGPASSWORD", none), ("PGSSLMODE", none), ("PGSERVICE", none)]
      let out ← IO.Process.output
        { cmd := "psql", args := #["-w", "-Atc", "SELECT current_user"], env }
      pure [("postgres live: psql reads the same variables and password file",
        out.exitCode == 0 && out.stdout.trimAscii.toString == "lanes_scram")]
    else Lanes.Testing.skip "postgres live: psql reads the same variables and password file" .psql
  IO.FS.removeDirAll dir
  return [
    ("postgres live: localhost by name, without TLS by default", named),
    ("postgres live: libpq's variables and password file",
      fromEnv && settings.toOption.map (·.sslmode) == some .disable) ] ++ libpq

/-- One value the server gives a session opened with `cfg`. -/
def ask (cfg : Client.Config) (sql : String) : IO (Option String) := do
  match ← onOne cfg (Script.statement { sql }) with
  | .ok (.rows { rows := [[v]], .. }) => return v
  | _ => return none

/-- A service file and a connection string with libpq's options, through `Settings.read`; a host
where nothing listens tried before the server; and the kind of server asked for. -/
def options (port : UInt16) : IO (List (String × Bool)) := do
  let dir ← LanesTests.Live.scratch "service"
  IO.FS.createDirAll dir
  let file := dir / "pg_service.conf"
  IO.FS.writeFile file
    s!"[lanes]\nhost=127.0.0.1\nport={port}\nuser=lanes_scram\npassword=scram-pw\ndbname=lanes_test\n"
  let vars := [("PGSERVICEFILE", file.toString), ("USER", "nobody")]
  let env : Env IO := { Env.io with var := fun name => pure (vars.lookup name) }
  let read (conninfo : String) : IO (Option Client.Config) := do
    return ((← (Settings.read env conninfo).run).toOption.map .ofSettings)
  let given ← read "service=lanes application_name=lanes-live options='-c search_path=lanes_x'"
  let appName ← match given with
    | some cfg => ask cfg "SELECT current_setting('application_name')"
    | none => pure none
  let searchPath ← match given with
    | some cfg => ask cfg "SHOW search_path"
    | none => pure none
  let closed := port + 1
  let tried ← read s!"service=lanes host=127.0.0.1,localhost port={closed},{port} connect_timeout=2"
  let second ← match tried with
    | some cfg => ask cfg "SELECT current_user"
    | none => pure none
  let kind (attrs : String) : IO (Option String) := do
    match ← read s!"service=lanes target_session_attrs={attrs}" with
    | some cfg => ask cfg "SELECT 'here'"
    | none => pure none
  let readWrite ← kind "read-write"
  let primary ← kind "primary"
  let standby ← kind "standby"
  let preferStandby ← kind "prefer-standby"
  IO.FS.removeDirAll dir
  return [
    ("postgres live: a service file and a string's application_name and options reach the session",
      appName == some "lanes-live" && searchPath == some "lanes_x"),
    ("postgres live: a host where nothing listens is passed for the next",
      second == some "lanes_scram"),
    ("postgres live: a primary is taken as read-write and primary, refused as standby, taken by prefer-standby",
      readWrite == some "here" && primary == some "here" && standby.isNone
        && preferStandby == some "here") ]

/-- Verify `bytea_output = hex` is pinned on startup and `CancelRequest` actually cancels a timed-out
backend query (`pg_stat_activity` no longer shows the `pg_sleep` query active). -/
def cancelAndByteaLive (cfg : Client.Config) : IO (List (String × Bool)) := do
  let byteaOut ← onOne cfg (Script.statement { sql := "SHOW bytea_output" })
  let byteaHex := match byteaOut with
    | .ok (.rows r) => r.rows == [[some "hex"]]
    | _ => false
  let victim ← onOne { cfg with timeout_ms := 250 } do
    let pid ← Script.statement { sql := "SELECT pg_backend_pid()::text" }
    let reply ← Script.statement { sql := "SELECT pg_sleep(10)::text" }
    return (pid, reply)
  let (victimPid, reply) := match victim with
    | .ok (.rows { rows := [[some pid]], .. }, reply) => (some pid, reply)
    | _ => (none, .rolledBack)
  let mut cancelled := false
  if let some pid := victimPid then
    let obs ← Database.open { pool := ← Pool.new cfg { max := 1 } }
    for _ in [0:20] do
      let check ← (obs.exec {
        sql := "SELECT count(*)::text FROM pg_stat_activity WHERE pid = $1::int AND state = 'active' AND query LIKE '%pg_sleep(10)%'"
        params := [some pid] }).block
      if check == some [[some "0"]] then
        cancelled := true
        break
      IO.sleep 50
    obs.close.block
  return [
    ("postgres live: startup pins bytea_output=hex on every session", byteaHex),
    ("postgres live: a query past its deadline is answered unknown, and its CancelRequest cancels the backend query",
      victimPid.isSome && reply == .unknown && cancelled) ]

def live : IO (List (String × Bool)) := do
  let some base ← server | return ← Lanes.Testing.skip "postgres live" .postgres
  let host := base.host
  let port := base.port
  match ← onOne base (Script.statement { sql := "SELECT 1" }) with
  | .error none => return [(s!"postgres live: a server answers at {host}:{port}", false)]
  | .error (some _) =>
    return [(s!"postgres live: the server at {host}:{port} refused {base.conn.user}", false)]
  | .ok _ => pure ()
  let scram ← opens (config base "lanes_scram" (some "scram-pw"))
  let md5 ← opens (config base "lanes_md5" (some "md5-pw") (legacy := true))
  let md5Refused ← opens (config base "lanes_md5" (some "md5-pw"))
  let clear ← opens (config base "lanes_clear" (some "clear-pw") (allowCleartext := true)
    (legacy := true))
  let clearRefused ← opens (config base "lanes_clear" (some "clear-pw") (legacy := true))
  let wrong ← onOne (config base "lanes_scram" (some "wrong")) (Script.statement { sql := "SELECT 1" })
  let wrongRefused := match wrong with
    | .error (some (.server fields)) => fields.any (·.value == "28P01")
    | _ => false
  let answered ← onOne base do
    let rows ← Script.statement { sql := "SELECT $1::text AS a, NULL::int AS b, 'é' AS c", params := [some "x"] }
    let boom ← Script.statement { sql := "SELECT 1 / 0" }
    discard <| Script.exec (.begin .readCommitted)
    discard <| Script.statement { sql := "SELECT 1 / 0" }
    let failedCommit ← Script.exec .commit
    return (rows, boom, failedCommit)
  let .ok (rows, boom, failedCommit) := answered | return [("postgres live: connects", false)]
  let named ← byName port
  let withOptions ← options port
  let timed ← deadlines base
  let batched ← batches host port
  let prepared ← prepares host port
  let stale ← stales host port
  let cancelBytea ← cancelAndByteaLive base
  let zero := match boom with
    | .error fields => fields.any (·.value == "22012")
    | _ => false
  return [
    ("postgres live: SCRAM-SHA-256, MD5 and an allowed cleartext password authenticate",
      scram && md5 && clear),
    ("postgres live: a cleartext password is not sent unless allowed", !clearRefused),
    ("postgres live: by default a server that asks for MD5 is refused", !md5Refused),
    ("postgres live: a wrong password is refused", wrongRefused),
    ("postgres live: rows with a parameter, NULL and UTF-8; an error with its SQLSTATE",
      rows == .rows { columns := ["a", "b", "c"], rows := [[some "x", none, some "é"]], tag := "SELECT 1" }
        && zero),
    ("postgres live: a failed transaction's COMMIT is rolled back", failedCommit == .rolledBack) ]
    ++ named ++ withOptions ++ timed ++ batched ++ prepared ++ stale ++ cancelBytea

end LanesTests.PostgresLive
