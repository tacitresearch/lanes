# The servers of the benchmark, sourced by run.sh and profile.sh from bench/.
# shellcheck shell=bash

# Every server, in the order run.sh runs them.
ALL_SERVERS=(go1 go tcp tcp-park std std-unlimited lanes lanes-handler
  lanes-par)

# The servers whose routes run one transaction on PostgreSQL each. run.sh runs them when they are
# named, and starts a PostgreSQL for them. -read is one get, -write a get and an upsert of the
# connection's own row, and -contend the same on one row for every connection; -contend-append
# counts on that one counter by appending a row a request, and -contend-sharded by adding to one
# of its 16 rows (issue #1334). pgx's default
# and Lanes' driver prepare a statement once per connection; -exec is Go parsing each statement
# at each use; -pipe is -exec with BEGIN sent with the first statement and COMMIT with the
# last; -begin is the default with BEGIN sent with the first statement, which is what Lanes'
# driver sends. POOL connections to PostgreSQL at most.
DB_SERVERS=(go-db-read go-db-write go-db-contend go-db-read-exec go-db-write-exec
  go-db-read-pipe go-db-write-pipe go-db-read-begin go-db-write-begin lanes-db-read lanes-db-write lanes-db-contend
  lanes-db-contend-append lanes-db-contend-sharded lanes-db-read-live lanes-db-write-live)
# The hot-row servers (issue #533) are hot-<impl>-<workload>: HOT_IMPLS below, each request adding
# one to a key's counter at SERIALIZABLE; the workload says which key (server_load_args): one
# key, eight, Zipf's law of exponent 1.1 over 1,024, or each connection its own.
HOT_IMPLS=(go golane64 goinc goincbatch64)
HOT_WORKLOADS=(one eight zipf apart)
POOL=${POOL:-64}
# The requests a Lanes process keeps waiting for a connection of its pool before it answers 503
# (Pool.Config.waiting_max, 100 by default). pgx's pool has no such bound.
WAITING=${WAITING:-1024}

# <server>-x<N> is N processes of <server>: run.sh gives each a port and an equal share of the
# server's CPUs, and the N share POOL.
server_processes() { case $1 in *-x[0-9]*) echo "${1##*-x}" ;; *) echo 1 ;; esac; }

# CORES is the loops of a server that runs in parallel (lanes-par, lanes-handler, lanes-db-*):
# 0, the default, is as many as the process has CPUs, and for a database server at most as many
# as its pool has connections. lanes runs on one loop.

# Sets SERVER to the command that runs one process of server <name> on <port>, with <dir> for its
# scratch files.
# shellcheck disable=SC2034
server_argv() {
  local name=${1%-x[0-9]*} port=$2 dir=$3 bin=.lake/build/bin
  local pool=$(( POOL / $(server_processes "$1") ))
  local cores=${CORES:-0}
  case $name in
    go1) SERVER=(env GOMAXPROCS=1 .build/hello -port "$port") ;;
    go) SERVER=(.build/hello -port "$port") ;;
    tcp) SERVER=("$bin/benchTcp" "$port") ;;
    tcp-park) SERVER=("$bin/benchTcp" "$port" park) ;;
    std) SERVER=("$bin/benchStd" "$port") ;;
    std-unlimited) SERVER=("$bin/benchStd" "$port" 1000000000) ;;
    lanes) SERVER=("$bin/benchLanes" "$port") ;;
    lanes-par) SERVER=("$bin/benchLanes" "$port" "cores=$cores") ;;
    lanes-handler) SERVER=("$bin/benchDb" "$port" "cores=$cores") ;;
    lanes-db-read|lanes-db-write|lanes-db-contend|lanes-db-contend-append|lanes-db-contend-sharded)
      SERVER=("$bin/benchDb" "$port" "pool=$pool" "waiting=$WAITING" "cores=$cores") ;;
    lanes-db-read-live|lanes-db-write-live)
      SERVER=("$bin/benchDb" "$port" "pool=$pool" "waiting=$WAITING" "cores=$cores" live) ;;
    go-db-read|go-db-write|go-db-contend) SERVER=(.build/db -port "$port" -pool "$pool") ;;
    go-db-read-exec|go-db-write-exec) SERVER=(.build/db -port "$port" -pool "$pool" -mode exec) ;;
    go-db-read-begin|go-db-write-begin) SERVER=(.build/db -port "$port" -pool "$pool" -begin) ;;
    go-db-read-pipe|go-db-write-pipe)
      SERVER=(.build/db -port "$port" -pool "$pool" -mode exec -pipeline) ;;
    hot-*-*) hot_argv "$name" "$port" "$pool" || return 2 ;;
    *) echo "unknown server $name; the servers are ${ALL_SERVERS[*]} ${DB_SERVERS[*]}" >&2; return 2 ;;
  esac
}

hot_argv() {
  local rest=${1#hot-}
  local impl=${rest%-*} workload=${rest##*-}
  case " ${HOT_WORKLOADS[*]} " in *" $workload "*) ;; *) echo "unknown workload $workload" >&2; return 2 ;; esac
  case $impl in
    go) SERVER=(.build/db -port "$2" -pool "$3") ;;
    golane[0-9]*) SERVER=(.build/db -port "$2" -pool "$3" -batch "${impl#golane}") ;;
    goinc) SERVER=(.build/db -port "$2" -pool "$3" -inc) ;;
    goincbatch[0-9]*) SERVER=(.build/db -port "$2" -pool "$3" -inc -batch "${impl#goincbatch}") ;;
    *) echo "unknown hot server $1; the implementations are ${HOT_IMPLS[*]}" >&2; return 2 ;;
  esac
}

# The load generator's arguments for server <name> beyond its path.
server_load_args() {
  case ${1%-x[0-9]*} in
    hot-*-eight) echo -keys 8 ;;
    hot-*-zipf) echo -keys 1024 -zipf 1.1 ;;
  esac
}

uses_db() { case $1 in *-db-*|hot-*) return 0 ;; *) return 1 ;; esac; }

# The path the load generator asks server <name> for; {conn} is the connection's number.
server_path() {
  case ${1%-x[0-9]*} in
    *-db-read*) echo "/read/{conn}" ;;
    *-db-write*) echo "/write/{conn}" ;;
    *-db-contend-append) echo /append/0 ;;
    *-db-contend-sharded) echo /shard/0 ;;
    *-db-contend*) echo /write/0 ;;
    hot-*-one) echo /hot/0 ;;
    hot-*-eight|hot-*-zipf) echo "/hot/{key}" ;;
    hot-*-apart) echo "/hot/{conn}" ;;
    *) echo / ;;
  esac
}

# Starts a PostgreSQL in <dir>, as scripts/postgres-test-server makes it, with
# pg_stat_statements, which counts the statements a run sent. The other arguments are the
# command it runs under: env, or taskset and its CPUs. Sets pgdir, pgport and db_pid,
# PostgreSQL's first process, and exports LANES_POSTGRES for the servers. stop_postgres stops it.
# PostgreSQL refuses root: run as root, it runs as the user postgres, as scripts/with-postgres does.
pgdir=
pgas=(env)
start_postgres() {
  local dir
  for dir in /usr/lib/postgresql/*/bin; do
    if [ -x "$dir/initdb" ]; then PATH="$dir:$PATH"; fi
  done
  pgdir=$1
  shift
  mkdir "$pgdir"
  if [ "$(id -u)" = 0 ]; then
    chmod o+x "$(dirname "$pgdir")"
    chown postgres "$pgdir"
    pgas=(runuser -u postgres -- env)
  fi
  pgport=$(python3 -c 'import socket; s = socket.socket(); s.bind(("127.0.0.1", 0)); print(s.getsockname()[1])')
  # Without a locale, PostgreSQL does not start on macOS.
  "$@" "${pgas[@]}" PATH="$PATH" LC_ALL="${LC_ALL:-C}" bash ../scripts/postgres-test-server "$pgdir" "$pgport" > /dev/null
  db_sql "ALTER SYSTEM SET shared_preload_libraries = 'pg_stat_statements'"
  if [ "${DIAG:-0}" = 1 ]; then
    db_sql "ALTER SYSTEM SET log_autovacuum_min_duration = 0"
    db_sql "ALTER SYSTEM SET log_lock_waits = on"
  fi
  "$@" "${pgas[@]}" PATH="$PATH" LC_ALL="${LC_ALL:-C}" pg_ctl -D "$pgdir/data" -l "$pgdir/log" -w restart > /dev/null
  db_sql "CREATE EXTENSION pg_stat_statements"
  db_pid=$(head -1 "$pgdir/data/postmaster.pid")
  export LANES_POSTGRES=127.0.0.1:$pgport
}
stop_postgres() {
  [ -z "$pgdir" ] || "${pgas[@]}" PATH="$PATH" pg_ctl -D "$pgdir/data" -m immediate stop > /dev/null 2>&1 || true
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
