#!/usr/bin/env bash
# Runs servers against the load generator, the two pinned to disjoint CPUs, and writes
# results/<date>-<commit>.md (the table), .json (the table, the machine and every run) and
# .jsonl (one line a run). See README.md.
#
#   ./run.sh                                   every hello-world server: 3 runs of 10 s at 1, 16 and 64 connections
#   RUNS=1 SECONDS_EACH=2 ./run.sh go std lanes   a quick look at some servers
#   ./run.sh go lanes go-db-write lanes-db-write  database servers (DB_SERVERS of servers.sh) run when named
#   CONNS="64 256 1024" ./run.sh lanes lanes-x4   <server>-x<N> is N processes of a server
#
# Settings, from the environment:
#   RUNS (3), SECONDS_EACH (10), WARMUP_SECONDS (1), CONNS ("1 16 64")
#   CLOSE=1                  a connection a request: the load generator asks for a close after
#                            each response, and `reconnects` counts the connections
#   SERVER_CPUS, LOAD_CPUS   CPU lists for taskset; by default the first and second half of the
#                            CPUs this process may use
#   DB_CPUS                  PostgreSQL's CPUs; by default the second half of LOAD_CPUS, and the
#                            load generator of a database server keeps the first half
#   POOL (64)                a database server's connections to PostgreSQL, at most
#   WAITING (1024)           the requests a Lanes process keeps waiting for one of them
#   IDLE_CORES (1.0)         CPU, in cores, that other processes may use before a run counts as disturbed
#   IDLE_WAIT_MINUTES (0)    how long to wait at the start for the machine to be idle
#   REQUIRE_IDLE (0)         1: exit 3 if the machine is not idle at the start, 4 if a run was disturbed
#   BUILD (1)                0: use the binaries already built
#   LEAN_NUM_THREADS         Lean's worker threads in each process; by default as many as the
#                            process has CPUs
#   DIAG (0)                 1: for a database server, print PostgreSQL's waits, locks and slowest
#                            statements halfway through each run, then its log's lines and table sizes
set -euo pipefail
cd "$(dirname "$0")"
export PATH="$HOME/.elan/bin:/usr/local/go/bin:$PATH"
. ./servers.sh
OS=$(uname)
ulimit -Sn "$(ulimit -Hn)" 2>/dev/null || true

RUNS=${RUNS:-3}
SECONDS_EACH=${SECONDS_EACH:-10}
WARMUP_SECONDS=${WARMUP_SECONDS:-1}
CONNS=${CONNS:-"1 16 64"}
CLOSE=${CLOSE:-0}
IDLE_CORES=${IDLE_CORES:-1.0}
IDLE_WAIT_MINUTES=${IDLE_WAIT_MINUTES:-0}
REQUIRE_IDLE=${REQUIRE_IDLE:-0}
SERVERS=("$@")
[ ${#SERVERS[@]} -gt 0 ] || SERVERS=("${ALL_SERVERS[@]}")
with_db=
for name in "${SERVERS[@]}"; do
  server_argv "$name" 0 /nonexistent
  if uses_db "$name"; then with_db=1; fi
done

# "0-2,5" -> "0 1 2 5"
expand_cpus() {
  local part c out=()
  IFS=, read -ra parts <<<"$1"
  for part in "${parts[@]}"; do
    for ((c = ${part%-*}; c <= ${part#*-}; c++)); do out+=("$c"); done
  done
  echo "${out[@]}"
}
join() { local IFS=,; echo "$*"; }

# macOS has no CPU affinity and no /proc: there nothing is pinned, the CPU lists only size
# LEAN_NUM_THREADS, and other CPU is the whole machine's.
if [ "$OS" = Darwin ]; then
  allowed_list=0-$(( $(sysctl -n hw.ncpu) - 1 ))
  pin() { PIN=(env); }
  load1() { sysctl -n vm.loadavg | cut -d' ' -f2; }
  cpu_model() { sysctl -n machdep.cpu.brand_string; }
else
  allowed_list=$(awk '/^Cpus_allowed_list/ {print $2}' /proc/self/status)
  pin() { PIN=(taskset -c "$1"); }
  load1() { cut -d' ' -f1 /proc/loadavg; }
  cpu_model() { awk -F': ' '/^model name/ {print $2; exit}' /proc/cpuinfo; }
fi
read -ra allowed <<<"$(expand_cpus "$allowed_list")"
if [ -z "${SERVER_CPUS:-}" ] || [ -z "${LOAD_CPUS:-}" ]; then
  if [ ${#allowed[@]} -lt 2 ]; then
    echo "run.sh: one CPU only; the server and the load generator share it" >&2
    SERVER_CPUS=${allowed[0]} LOAD_CPUS=${allowed[0]}
  else
    half=$(( ${#allowed[@]} / 2 ))
    SERVER_CPUS=$(join "${allowed[@]:0:half}")
    LOAD_CPUS=$(join "${allowed[@]:half}")
  fi
fi
read -ra server_cpus <<<"$(expand_cpus "$SERVER_CPUS")"
read -ra load_cpus <<<"$(expand_cpus "$LOAD_CPUS")"
DB_LOAD_CPUS=$LOAD_CPUS
if [ -z "${DB_CPUS:-}" ]; then
  DB_CPUS=$LOAD_CPUS
  if [ ${#load_cpus[@]} -ge 2 ]; then
    half=$(( ${#load_cpus[@]} / 2 ))
    DB_LOAD_CPUS=$(join "${load_cpus[@]:0:half}")
    DB_CPUS=$(join "${load_cpus[@]:half}")
  fi
fi
for name in "${SERVERS[@]}"; do
  processes=$(server_processes "$name")
  if [ "$processes" -lt 1 ] || [ "$processes" -gt ${#server_cpus[@]} ] || [ "$processes" -gt "$POOL" ]; then
    echo "run.sh: $name: $processes processes on ${#server_cpus[@]} CPUs with a pool of $POOL" >&2
    exit 2
  fi
done
# Lean's runtime sizes its thread pool from the machine's CPUs, not from its affinity mask, as
# Go does; this gives a process as many workers as it has CPUs, unless LEAN_NUM_THREADS is set.
lean_threads_given=${LEAN_NUM_THREADS:-}
export LEAN_NUM_THREADS=${LEAN_NUM_THREADS:-${#server_cpus[@]}}

# Runner.Worker is the process of a GitHub Actions job: one is this job (if any), others are
# jobs that other runners on the machine took.
other_jobs() {
  local p=$$ mine=0 n
  while [ "$p" -gt 1 ]; do
    [ "$(cat "/proc/$p/comm" 2>/dev/null)" = Runner.Worker ] && mine=1
    p=$(sed 's/.*) //' "/proc/$p/stat" 2>/dev/null | cut -d' ' -f2) || break
    [ -n "$p" ] || break
  done
  n=$(grep -lx Runner.Worker /proc/[0-9]*/comm 2>/dev/null | wc -l || true)
  echo $(( n - mine ))
}

busy_ticks() { awk '/^cpu / {print $2 + $3 + $4}' /proc/stat; }

# CPU, in cores, that the machine spends over 5 s while this script only sleeps.
busy_cores() {
  local a b
  if [ "$OS" = Darwin ]; then
    top -l 2 -n 0 -s 5 | awk -v n="${#allowed[@]}" \
      '/^CPU usage/ {idle = $7} END {printf "%.2f", (100 - idle) / 100 * n}'
    return
  fi
  a=$(busy_ticks); sleep 5; b=$(busy_ticks)
  awk -v a="$a" -v b="$b" -v t="$(getconf CLK_TCK)" 'BEGIN {printf "%.2f", (b - a) / t / 5}'
}

idle_now() {
  start_jobs=$(other_jobs)
  start_cores=$(busy_cores)
  echo "run.sh: $start_jobs other jobs, $start_cores cores busy, load $(load1)" >&2
  [ "$start_jobs" -eq 0 ] && awk -v c="$start_cores" -v m="$IDLE_CORES" 'BEGIN {exit !(c <= m)}'
}

# bench/.lake/packages is the repository's (README.md): a dependency pinned at another commit
# here would make Lake check that commit out there.
python3 - <<'EOF'
import json, sys
pins = lambda path: {p["name"]: p.get("rev") for p in json.load(open(path))["packages"]}
root, here = pins("../lake-manifest.json"), pins("lake-manifest.json")
here.pop("lanes", None)
if root != here:
    sys.exit("run.sh: bench/lake-manifest.json does not pin what lake-manifest.json pins: "
             + ", ".join(sorted(k for k in root.keys() | here.keys() if root.get(k) != here.get(k))))
EOF

if [ "${BUILD:-1}" = 1 ]; then
  (cd go && go build -o ../.build/ ./...)
  lake build
fi

deadline=$(( $(date +%s) + IDLE_WAIT_MINUTES * 60 ))
idle=true
until idle_now; do
  if [ "$(date +%s)" -ge "$deadline" ]; then idle=false; break; fi
  sleep 25
done
if [ "$idle" = false ]; then
  echo "run.sh: the machine is not idle" >&2
  [ "$REQUIRE_IDLE" = 1 ] && exit 3
fi

SCRATCH=$(mktemp -d "${TMPDIR:-/tmp}/lanesbench.XXXXXX")
pids=()
finish() {
  [ ${#pids[@]} -eq 0 ] || kill "${pids[@]}" 2>/dev/null
  stop_postgres
  rm -rf "$SCRATCH"
}
trap finish EXIT

db_pid=0
postgres_version=
if [ -n "$with_db" ]; then
  pin "$DB_CPUS"
  start_postgres "$SCRATCH/pg" "${PIN[@]}"
  postgres_version=$(postgres --version)
fi

# The statements PostgreSQL ran for the servers' user since the counts were reset: all of them,
# and those that open, commit and roll back a transaction. A statement that failed is not counted.
db_counts() {
  db_sql "SELECT json_build_object(
      'statements', coalesce(sum(calls), 0),
      'begin', coalesce(sum(calls) FILTER (WHERE query ILIKE 'begin%'), 0),
      'commit', coalesce(sum(calls) FILTER (WHERE query ILIKE 'commit%'), 0),
      'rollback', coalesce(sum(calls) FILTER (WHERE query ILIKE 'rollback%'), 0),
      'xact_commit', (SELECT xact_commit FROM pg_stat_database WHERE datname = current_database()),
      'xact_rollback', (SELECT xact_rollback FROM pg_stat_database WHERE datname = current_database()))
    FROM pg_stat_statements WHERE userid = 'lanes_trust'::regrole"
}
mkdir -p results
commit=$(git rev-parse --short=12 HEAD 2>/dev/null || echo unknown)
[ -z "$(git status --porcelain --untracked-files=no 2>/dev/null)" ] || commit="$commit-dirty"
base=results/$(date -u +%Y-%m-%d)-$commit
[ ! -e "$base.jsonl" ] || base="$base-$(date -u +%H%M%S)"
: > "$base.jsonl"

jstr() { printf '"%s"' "$(printf '%s' "$1" | sed 's/\\/\\\\/g; s/"/\\"/g')"; }
{
  echo "{"
  echo "\"date\": $(jstr "$(date -u +%Y-%m-%dT%H:%M:%SZ)"),"
  echo "\"commit\": $(jstr "$commit"),"
  echo "\"cpu\": $(jstr "$(cpu_model)"),"
  echo "\"cpus\": ${#allowed[@]},"
  echo "\"kernel\": $(jstr "$(uname -r)"),"
  echo "\"go\": $(jstr "$(cd go && go version | cut -d' ' -f3)"),"
  echo "\"lean\": $(jstr "$(cat lean-toolchain)"),"
  echo "\"server_cpus\": $(jstr "$SERVER_CPUS"),"
  echo "\"load_cpus\": $(jstr "$LOAD_CPUS"),"
  if [ "$OS" = Darwin ]; then echo "\"pinned\": false,"; fi
  if [ -n "$with_db" ]; then
    echo "\"postgres\": $(jstr "$postgres_version"),"
    echo "\"db_cpus\": $(jstr "$DB_CPUS"), \"db_load_cpus\": $(jstr "$DB_LOAD_CPUS"), \"pool\": $POOL,"
  fi
  echo "\"lean_num_threads\": $(jstr "${lean_threads_given:-the CPUs of a process}"),"
  echo "\"runs\": $RUNS, \"seconds\": $SECONDS_EACH, \"warmup_seconds\": $WARMUP_SECONDS,"
  echo "\"conns\": $(jstr "$CONNS"),"
  echo "\"idle_at_start\": $idle,"
  echo "\"other_jobs_at_start\": $start_jobs, \"busy_cores_at_start\": $start_cores,"
  echo "\"runner\": $(jstr "${RUNNER_NAME:-local}")"
  echo "}"
} > "$base.machine.json"

port=$((18100 + RANDOM % 1000))
for name in "${SERVERS[@]}"; do
  for conns in $CONNS; do
    for run in $(seq 1 "$RUNS"); do
      rm -f "$SCRATCH"/j*
      processes=$(server_processes "$name")
      cpus_each=$(( ${#server_cpus[@]} / processes ))
      export LEAN_NUM_THREADS=${lean_threads_given:-$cpus_each}
      addrs=()
      for ((i = 0; i < processes; i++)); do
        port=$((port + 1))
        server_argv "$name" "$port" "$SCRATCH"
        pin "$(join "${server_cpus[@]:i*cpus_each:cpus_each}")"
        "${PIN[@]}" "${SERVER[@]}" > "$SCRATCH/server.log" 2>&1 &
        pids+=($!)
        addrs+=("127.0.0.1:$port")
        if ! wait_port "$port"; then
          echo "run.sh: $name did not listen on $port:" >&2
          cat "$SCRATCH/server.log" >&2
          exit 1
        fi
      done
      run_jobs=$(other_jobs)
      run_load1=$(load1)
      cpus=$SERVER_CPUS,$LOAD_CPUS
      pin "$LOAD_CPUS"
      measure_db=0
      if uses_db "$name"; then
        cpus=$cpus,$DB_CPUS
        pin "$DB_LOAD_CPUS"
        measure_db=$db_pid
        db_sql "SELECT pg_stat_statements_reset(), pg_stat_reset()" > /dev/null
      fi
      if [ "${DIAG:-0}" = 1 ] && uses_db "$name"; then
        logstart=$(wc -l < "$pgdir/log")
        ( set +e; sleep $((WARMUP_SECONDS + SECONDS_EACH / 2))
          echo "DIAG $name c=$conns run=$run wait events:"
          db_sql "SELECT coalesce(wait_event_type,'-')||':'||coalesce(wait_event,'-')||' '||coalesce(state,'-')||' '||count(*) FROM pg_stat_activity WHERE usename='lanes_trust' GROUP BY wait_event_type, wait_event, state ORDER BY count(*) DESC" | sed 's/^/DIAG   /'
          echo "DIAG $name c=$conns run=$run locks:"
          db_sql "SELECT l.locktype||' '||l.mode||' '||coalesce(c.relname,'-')||' granted='||l.granted||' '||count(*) FROM pg_locks l LEFT JOIN pg_class c ON c.oid=l.relation GROUP BY l.locktype,l.mode,c.relname,l.granted ORDER BY count(*) DESC LIMIT 25" | sed 's/^/DIAG   /'
          echo "DIAG $name c=$conns run=$run slow statements:"
          db_sql "SELECT round(total_exec_time)::text||' ms '||calls||' calls '||left(regexp_replace(query,'\s+',' ','g'),110) FROM pg_stat_statements ORDER BY total_exec_time DESC LIMIT 8" | sed 's/^/DIAG   /'
        ) &
        diagpid=$!
      fi
      "${PIN[@]}" .build/load -addr "$(join "${addrs[@]}")" -path "$(server_path "$name")" \
        -c "$conns" -d "${SECONDS_EACH}s" -warmup "${WARMUP_SECONDS}s" -pid "$(join "${pids[@]}")" \
        -db-pid "$measure_db" -cpus "$cpus" $(server_load_args "$name") ${CLOSE:+$([ "$CLOSE" = 1 ] && echo -close)} -json \
        > "$SCRATCH/load.json"
      alive=true
      for p in "${pids[@]}"; do kill -0 "$p" 2>/dev/null || alive=false; done
      kill "${pids[@]}" 2>/dev/null || true
      wait "${pids[@]}" 2>/dev/null || true
      pids=()
      db=null
      if uses_db "$name"; then db=$(db_counts); fi
      if [ "${DIAG:-0}" = 1 ] && uses_db "$name"; then
        wait "$diagpid" 2>/dev/null || true
        echo "DIAG $name c=$conns run=$run log:"
        tail -n +"$((logstart + 1))" "$pgdir/log" | sed -E 's/^[0-9-]+ [0-9:.]+ [A-Z]+ \[[0-9]+\] //; s/[0-9]+/N/g' | sort | uniq -c | sort -rn | head -30 | sed 's/^/DIAG   /'
        db_sql "SELECT relname||' live='||n_live_tup||' dead='||n_dead_tup||' autovacuum='||autovacuum_count||' size='||pg_size_pretty(pg_total_relation_size(relid)) FROM pg_stat_user_tables" | sed 's/^/DIAG   /'
      fi
      printf '{"server":"%s","run":%d,"load1":%s,"other_jobs":%d,"alive":%s,"db":%s,"load":%s}\n' \
        "$name" "$run" "$run_load1" "$run_jobs" "$alive" "$db" "$(cat "$SCRATCH/load.json")" \
        | tee -a "$base.jsonl"
    done
  done
done

.build/summary -machine "$base.machine.json" -idle-cores "$IDLE_CORES" \
  -md "$base.md" -json "$base.json" "$base.jsonl"
rm -f "$base.machine.json"
cat "$base.md"
echo "results in $base.md and $base.json"
disturbed=$(grep -o '"disturbed_runs": [0-9]*' "$base.json" | head -1 | grep -o '[0-9]*$')
if [ "$disturbed" -gt 0 ] && [ "$REQUIRE_IDLE" = 1 ]; then exit 4; fi
