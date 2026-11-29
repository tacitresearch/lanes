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
# the last. POOL connections to PostgreSQL at most.
DB_SERVERS=(go-db-read go-db-write go-db-contend go-db-read-exec go-db-write-exec
  go-db-read-pipe go-db-write-pipe lanes-db-read lanes-db-write lanes-db-contend)
POOL=${POOL:-64}

# The threads of the servers that run in parallel: IO_THREADS run connections
# (ServerConfig.ioThreads) and WORKERS run the actors (Runtime.Config.workers); by default
# a quarter of LEAN_NUM_THREADS each, which run.sh sets to the server's CPUs. K actors in
# lanes-many* and lanes-heavy*, and SPIN rounds of hashing in each step of lanes-heavy*.
K=${K:-64}
SPIN=${SPIN:-20000}
quarter_cpus() { local n=$(( ${LEAN_NUM_THREADS:-4} / 4 )); echo $(( n > 0 ? n : 1 )); }

# Sets SERVER to the command that runs server <name> on <port>, with <dir> for its scratch files.
# shellcheck disable=SC2034
server_argv() {
  local name=$1 port=$2 dir=$3 bin=.lake/build/bin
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
    lanes-db-read|lanes-db-write|lanes-db-contend) SERVER=("$bin/benchDb" "$port" "pool=$POOL") ;;
    go-db-read|go-db-write|go-db-contend) SERVER=(.build/db -port "$port" -pool "$POOL") ;;
    go-db-read-exec|go-db-write-exec) SERVER=(.build/db -port "$port" -pool "$POOL" -mode exec) ;;
    go-db-read-pipe|go-db-write-pipe)
      SERVER=(.build/db -port "$port" -pool "$POOL" -mode exec -pipeline) ;;
    *) echo "unknown server $name; the servers are ${ALL_SERVERS[*]} ${DB_SERVERS[*]}" >&2; return 2 ;;
  esac
}

uses_db() { case $1 in *-db-*) return 0 ;; *) return 1 ;; esac; }

# The path the load generator asks server <name> for; {conn} is the connection's number.
server_path() {
  case $1 in
    *-db-read*) echo "/read/{conn}" ;;
    *-db-write*) echo "/write/{conn}" ;;
    *-db-contend) echo /write/0 ;;
    *) echo / ;;
  esac
}

# Waits up to 30 s for something to listen on <port>.
wait_port() {
  for _ in $(seq 1 300); do
    (exec 3<>"/dev/tcp/127.0.0.1/$1") 2>/dev/null && return 0
    sleep 0.1
  done
  return 1
}
