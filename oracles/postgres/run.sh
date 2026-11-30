#!/usr/bin/env bash
# The service oracles of the store models against a PostgreSQL made for the run: the key-value
# store (`store`), the typed store (`db`), every operation on every type (`edges`), transactions
# open at once (`histories`), connections lost (`faults`) and migrations' SQL against their
# functions (`migrations`):
#
#   oracles/postgres/run.sh [--version VERSION] [--record]
#
# It runs `lake exe lanesServiceOracle store db edges histories faults migrations` under
# scripts/with-postgres, which makes a cluster with scripts/postgres-test-server, names it in
# LANES_POSTGRES, and stops and removes it after. PostgreSQL's binaries must be on PATH or in
# /usr/lib/postgresql/<version>/bin; with --version they are the ones oracles/postgres/build.sh
# builds from the pinned source of that version. Without PostgreSQL it fails.
#
# LANES_ORACLE_CASES is how many generated cases `edges`, `histories` and `faults` each run,
# 2000 unless given: 80,000 calls one at a time, 2,000 histories and 2,000 lost connections.
set -euo pipefail
root=$(cd "$(dirname "$0")/../.." && pwd)
if [ "${1:-}" = --version ]; then
  PATH="$("$root/oracles/postgres/build.sh" "$2"):$PATH"
  shift 2
fi
if ! command -v initdb >/dev/null && ! ls /usr/lib/postgresql/*/bin/initdb >/dev/null 2>&1; then
  echo "store: not run, no PostgreSQL: initdb is not on PATH or in /usr/lib/postgresql" >&2
  exit 1
fi
cd "$root"
export LANES_ORACLE_CASES="${LANES_ORACLE_CASES:-2000}"
exec scripts/with-postgres lake exe lanesServiceOracle store db edges histories faults migrations "$@"
