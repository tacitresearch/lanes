#!/usr/bin/env bash
# Where a server's time goes, without perf: ./profile.sh <what> <server> [conns] [seconds]
#
#   threads    CPU seconds of each thread of the server during a run, user and system
#   syscalls   system calls per request, from strace -c -f
#   callgrind  instructions per request by function, from valgrind --tool=callgrind
#   perf       context switches per request and where the CPU goes, from perf ($PERF, or perf)
#   waits      what PostgreSQL's backends for the server are doing, looked at 100 times during a
#              run: in which state, and waiting for what (pg_stat_activity)
#   sample     where the CPU goes on macOS, from sample's call stacks (sample_shares.py); the
#              report is left in results/
#
# <server> is a name of run.sh (go, tcp, std, lanes, lanes-io, ...). Build with run.sh first.
# SERVER_PIN and LOAD_PIN are commands the server and the load generator run under, such as
# "taskset -c 0-31"; threads, waits and perf use them. DB_PIN is the same for PostgreSQL.
set -euo pipefail
cd "$(dirname "$0")"
. ./servers.sh
WHAT=$1
NAME=$2
CONNS=${3:-16}
SECONDS_EACH=${4:-5}
PORT=$((18900 + RANDOM % 50))
SCRATCH=$(mktemp -d /tmp/lanesprofile.XXXXXX)
pid=
trap '[ -n "$pid" ] && kill "$pid" 2>/dev/null; stop_postgres; rm -rf "$SCRATCH"' EXIT
server_argv "$NAME" "$PORT" "$SCRATCH"
db_pid=0
# shellcheck disable=SC2086
if uses_db "$NAME"; then start_postgres "$SCRATCH/pg" ${DB_PIN:-env}; fi

load() {
  # shellcheck disable=SC2086
  ${LOAD_PIN:-} .build/load -addr "127.0.0.1:$PORT" -path "$(server_path "$NAME")" -c "$CONNS" \
    -d "${SECONDS_EACH}s" -warmup 1s "$@"
}

# The process's user and system CPU seconds so far, from ps's min:sec.hundredths.
cpu_seconds() {
  ps -o utime= -o stime= -p "$1" | awk '{split($1, u, ":"); split($2, s, ":"); print u[1] * 60 + u[2], s[1] * 60 + s[2]}'
}

thread_ticks() {
  for t in /proc/"$pid"/task/*; do
    echo "$(basename "$t") $(cat "$t/comm" | tr ' ' '_') $(sed 's/.*) //' "$t/stat" | awk '{print $12, $13}')"
  done | sort
}

case $WHAT in
  threads)
    # shellcheck disable=SC2086
    ${SERVER_PIN:-} "${SERVER[@]}" > /dev/null 2>&1 &
    pid=$!
    wait_port "$PORT" || { echo "the server did not start" >&2; exit 1; }
    load > "$SCRATCH/load.txt" &
    lpid=$!
    sleep 1
    thread_ticks > "$SCRATCH/before"
    wait "$lpid"
    thread_ticks > "$SCRATCH/after"
    cat "$SCRATCH/load.txt"
    echo "CPU seconds per thread over the measured window (tid name seconds user system):"
    join "$SCRATCH/before" "$SCRATCH/after" | awk -v t="$(getconf CLK_TCK)" \
      '{u = ($6 - $3) / t; s = ($7 - $4) / t; if (u + s > 0) printf "%s %s %.2f %.2f %.2f\n", $1, $2, u + s, u, s}' \
      | sort -k3 -nr | tee "$SCRATCH/threads.txt"
    awk '{n += 1; all += $3; u += $4; s += $5} END {printf "%d threads, %.2f s: %.2f user, %.2f system\n", n, all, u, s}' \
      "$SCRATCH/threads.txt"
    ;;
  waits)
    # shellcheck disable=SC2086
    ${SERVER_PIN:-} "${SERVER[@]}" > /dev/null 2>&1 &
    pid=$!
    wait_port "$PORT" || { echo "the server did not start" >&2; exit 1; }
    load > "$SCRATCH/load.txt" &
    lpid=$!
    sleep 2
    for _ in $(seq 1 100); do
      db_sql "SELECT state || ', ' || coalesce(wait_event_type || ':' || wait_event, 'running')
              FROM pg_stat_activity WHERE usename = 'lanes_trust'" || true
      sleep 0.03
    done > "$SCRATCH/waits.txt"
    wait "$lpid"
    cat "$SCRATCH/load.txt"
    echo "PostgreSQL's backends for the server over 100 looks (backends on average, state, waiting for):"
    sort "$SCRATCH/waits.txt" | uniq -c | sort -nr | head -12 | awk '{n = $1; $1 = ""; printf "%6.1f %s\n", n / 100, $0}'
    ;;
  syscalls)
    "${SERVER[@]}" > /dev/null 2>&1 &
    pid=$!
    wait_port "$PORT" || { echo "the server did not start" >&2; exit 1; }
    strace -f -c -p "$pid" -o "$SCRATCH/strace.txt" &
    spid=$!
    sleep 0.5
    load -json > "$SCRATCH/load.json"
    kill -INT "$spid"
    wait "$spid" || true
    requests=$(grep -o '"requests":[0-9]*' "$SCRATCH/load.json" | cut -d: -f2)
    echo "$requests requests under strace; calls per request:"
    awk -v n="$requests" '$1 ~ /^[0-9.]+$/ && NF >= 5 {calls = $4; name = $NF; if (calls / n >= 0.01) printf "%-20s %8.2f\n", name, calls / n}' \
      "$SCRATCH/strace.txt" | sort -k2 -nr
    ;;
  callgrind)
    out=${OUT:-callgrind.$NAME.out}
    valgrind --tool=callgrind --callgrind-out-file="$out" --dump-instr=no \
      "${SERVER[@]}" > /dev/null 2> "$SCRATCH/valgrind.txt" &
    pid=$!
    wait_port "$PORT" || { echo "the server did not start" >&2; exit 1; }
    load -warmup 2s > /dev/null
    callgrind_control -z "$pid" > /dev/null
    load -json -warmup 0s > "$SCRATCH/load.json"
    callgrind_control -d "$pid" > /dev/null
    sleep 1
    kill "$pid"
    wait "$pid" || true
    pid=
    requests=$(grep -o '"requests":[0-9]*' "$SCRATCH/load.json" | cut -d: -f2)
    echo "$requests requests measured; the last dump is the measured window:"
    # shellcheck disable=SC2012
    last=$(ls -t "$out"* | head -1)
    callgrind_annotate --inclusive=yes "$last" | head -60 | awk -v n="$requests" '
      /^ *[0-9,]+ / { ir = $1; gsub(",", "", ir); printf "%12.0f instr/req  %s\n", ir / n, $0; next } { print }'
    ;;
  perf)
    perf=${PERF:-perf}
    # shellcheck disable=SC2086
    ${SERVER_PIN:-} "${SERVER[@]}" > /dev/null 2>&1 &
    pid=$!
    wait_port "$PORT" || { echo "the server did not start" >&2; exit 1; }
    load -json > "$SCRATCH/load.json" &
    lpid=$!
    sleep 1
    "$perf" stat -e context-switches -x, -o "$SCRATCH/stat.txt" -p "$pid" -- sleep "$SECONDS_EACH" &
    statpid=$!
    "$perf" record -F 999 -g -o "$SCRATCH/perf.data" -p "$pid" -- sleep "$SECONDS_EACH" 2> /dev/null
    wait "$lpid" "$statpid"
    requests=$(grep -o '"requests":[0-9]*' "$SCRATCH/load.json" | cut -d: -f2)
    awk -F, -v n="$requests" '$3 == "context-switches" {
      printf "%d requests measured; %.1f context switches a request\n", n, $1 / n }' "$SCRATCH/stat.txt"
    "$perf" report -i "$SCRATCH/perf.data" --no-children --sort dso,sym --stdio -g none 2> /dev/null \
      | grep '%' | head -40
    ;;
  sample)
    "${SERVER[@]}" > /dev/null 2>&1 &
    pid=$!
    wait_port "$PORT" || { echo "the server did not start" >&2; exit 1; }
    load -pid "$pid" -db-pid "$db_pid" > "$SCRATCH/load.txt" &
    lpid=$!
    sleep 2
    mkdir -p results
    report=results/sample-$NAME-$CONNS.txt
    read -r user_before system_before <<<"$(cpu_seconds "$pid")"
    began=$(python3 -c 'import time; print(time.time())')
    sample "$pid" $((SECONDS_EACH - 2)) 1 -file "$report" > /dev/null 2>&1
    ended=$(python3 -c 'import time; print(time.time())')
    read -r user_after system_after <<<"$(cpu_seconds "$pid")"
    wait "$lpid"
    cat "$SCRATCH/load.txt"
    python3 sample_shares.py "$report" "$(echo "$ended - $began" | bc)" \
      "$(echo "$user_after - $user_before" | bc)" "$(echo "$system_after - $system_before" | bc)"
    ;;
  *)
    echo "usage: ./profile.sh threads|waits|syscalls|callgrind|perf|sample <server> [conns] [seconds]" >&2
    exit 2
    ;;
esac
