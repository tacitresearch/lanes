# The servers of the benchmark, sourced by run.sh and profile.sh from bench/.
# shellcheck shell=bash

# Every server, in the order run.sh runs them.
ALL_SERVERS=(go1 go tcp tcp-park std std-unlimited lanes
  lanes-io lanes-par lanes-io-par lanes-many lanes-many-par lanes-heavy lanes-heavy-par)

# The servers whose routes run one transaction on PostgreSQL each. run.sh runs them when they are
# named, and starts a PostgreSQL for them. -read is one get, -write a get and an upsert of the
# connection's own row, and -contend the same on one row for every connection. -exec is Go
# parsing each statement at each use, as Lanes' driver does, where pgx's default prepares it
# once per connection; -pipe is -exec with BEGIN sent with the first statement and COMMIT with
# the last. lanes-db-*-runtime is the same application on a runtime, behind the relay as an
# actor (Http.serveStore). POOL connections to PostgreSQL at most.
DB_SERVERS=(go-db-read go-db-write go-db-contend go-db-read-exec go-db-write-exec
  go-db-read-pipe go-db-write-pipe lanes-db-read lanes-db-write lanes-db-contend
  lanes-db-read-runtime lanes-db-write-runtime)
POOL=${POOL:-64}
# The requests a Lanes process keeps waiting for a connection of its pool before it answers 503
# (Pool.Config.waiting_max, 100 by default). pgx's pool has no such bound.
WAITING=${WAITING:-1024}

# <server>-x<N> is N processes of <server>: run.sh gives each a port and an equal share of the
# server's CPUs, and the N share POOL.
server_processes() { case $1 in *-x[0-9]*) echo "${1##*-x}" ;; *) echo 1 ;; esac; }

# The per-core loop experiment (issue #403, PerCore.serve): core-N is hello-world on N threads,
# each on a CPU of its own with a loop and a listening socket of its own, and core-db-read-N and
# core-db-write-N are the database routes on the same, each thread with POOL / N connections to
# PostgreSQL, rounded up. They run when named.
CORE_SERVERS=(core-1 core-2 core-4 core-8 core-16 core-32)

# The threads of the servers that run in parallel: IO_THREADS run connections
# (ServerConfig.ioThreads) and WORKERS run the actors (Runtime.Config.workers); by default
# a quarter of LEAN_NUM_THREADS each, which run.sh sets to the server's CPUs. K actors in
# lanes-many* and lanes-heavy*, and SPIN rounds of hashing in each step of lanes-heavy*.
K=${K:-64}
SPIN=${SPIN:-20000}
quarter_cpus() { local n=$(( ${LEAN_NUM_THREADS:-4} / 4 )); echo $(( n > 0 ? n : 1 )); }

# Sets SERVER to the command that runs one process of server <name> on <port>, with <dir> for its
# scratch files.
# shellcheck disable=SC2034
server_argv() {
  local name=${1%-x[0-9]*} port=$2 dir=$3 bin=.lake/build/bin
  local pool=$(( POOL / $(server_processes "$1") ))
  local io=${IO_THREADS:-$(quarter_cpus)} workers=${WORKERS:-$(quarter_cpus)}
  case $name in
    go1) SERVER=(env GOMAXPROCS=1 .build/hello -port "$port") ;;
    go) SERVER=(.build/hello -port "$port") ;;
    tcp) SERVER=("$bin/benchTcp" "$port") ;;
    tcp-park) SERVER=("$bin/benchTcp" "$port" park) ;;
    std) SERVER=("$bin/benchStd" "$port") ;;
    std-unlimited) SERVER=("$bin/benchStd" "$port" 1000000000) ;;
    lanes) SERVER=("$bin/benchLanes" "$port") ;;
    lanes-io) SERVER=("$bin/benchLanes" "$port" "io=$io") ;;
    lanes-par) SERVER=("$bin/benchLanes" "$port" "workers=$workers") ;;
    lanes-io-par) SERVER=("$bin/benchLanes" "$port" "io=$io" "workers=$workers") ;;
    lanes-many) SERVER=("$bin/benchMany" "$port" "$K" 0) ;;
    lanes-many-par) SERVER=("$bin/benchMany" "$port" "$K" 0 "workers=$workers") ;;
    lanes-heavy) SERVER=("$bin/benchMany" "$port" "$K" "$SPIN") ;;
    lanes-heavy-par) SERVER=("$bin/benchMany" "$port" "$K" "$SPIN" "workers=$workers") ;;
    lanes-db-read|lanes-db-write|lanes-db-contend) SERVER=("$bin/benchDb" "$port" "pool=$pool" "waiting=$WAITING") ;;
    lanes-db-read-runtime|lanes-db-write-runtime)
      SERVER=("$bin/benchDb" "$port" "pool=$pool" "waiting=$WAITING" path=runtime) ;;
    core-db-read-*|core-db-write-*)
      local n=${name##*-}
      SERVER=("$bin/benchCore" "$port" "threads=$n" "pg=$(( (POOL + n - 1) / n ))") ;;
    core-*) SERVER=("$bin/benchCore" "$port" "threads=${name#core-}") ;;
    go-db-read|go-db-write|go-db-contend) SERVER=(.build/db -port "$port" -pool "$pool") ;;
    go-db-read-exec|go-db-write-exec) SERVER=(.build/db -port "$port" -pool "$pool" -mode exec) ;;
    go-db-read-pipe|go-db-write-pipe)
      SERVER=(.build/db -port "$port" -pool "$pool" -mode exec -pipeline) ;;
    *) echo "unknown server $name; the servers are ${ALL_SERVERS[*]} ${DB_SERVERS[*]} ${CORE_SERVERS[*]}, and core-db-read-N and core-db-write-N" >&2; return 2 ;;
  esac
}

uses_db() { case $1 in *-db-*) return 0 ;; *) return 1 ;; esac; }

# The path the load generator asks server <name> for; {conn} is the connection's number.
server_path() {
  case $1 in
    *-db-read*) echo "/read/{conn}" ;;
    *-db-write*) echo "/write/{conn}" ;;
    *-db-contend*) echo /write/0 ;;
    *) echo / ;;
  esac
}

# Starts a PostgreSQL in <dir>, as scripts/postgres-test-server makes it, with
# pg_stat_statements, which counts the statements a run sent. The other arguments are the
# command it runs under: env, or taskset and its CPUs. Sets pgdir, pgport and db_pid,
# PostgreSQL's first process, and exports LANES_POSTGRES for the servers. stop_postgres stops it.
pgdir=
start_postgres() {
  local dir
  for dir in /usr/lib/postgresql/*/bin; do
    if [ -x "$dir/initdb" ]; then PATH="$dir:$PATH"; fi
  done
  pgdir=$1
  shift
  mkdir "$pgdir"
  pgport=$(python3 -c 'import socket; s = socket.socket(); s.bind(("127.0.0.1", 0)); print(s.getsockname()[1])')
  # Without a locale, PostgreSQL does not start on macOS.
  LC_ALL=${LC_ALL:-C} "$@" bash ../scripts/postgres-test-server "$pgdir" "$pgport" > /dev/null
  db_sql "ALTER SYSTEM SET shared_preload_libraries = 'pg_stat_statements'"
  LC_ALL=${LC_ALL:-C} "$@" pg_ctl -D "$pgdir/data" -l "$pgdir/log" -w restart > /dev/null
  db_sql "CREATE EXTENSION pg_stat_statements"
  db_pid=$(head -1 "$pgdir/data/postmaster.pid")
  export LANES_POSTGRES=127.0.0.1:$pgport
}
stop_postgres() {
  [ -z "$pgdir" ] || pg_ctl -D "$pgdir/data" -m immediate stop > /dev/null 2>&1 || true
}
db_sql() { psql -h "$pgdir" -p "$pgport" -U postgres -d lanes_test -v ON_ERROR_STOP=1 -qAt -c "$1"; }

# Waits up to 30 s for something to listen on <port>.
wait_port() {
  for _ in $(seq 1 300); do
    (exec 3<>"/dev/tcp/127.0.0.1/$1") 2>/dev/null && return 0
    sleep 0.1
  done
  return 1
}
