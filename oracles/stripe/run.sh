#!/usr/bin/env bash
# The service oracle of the Stripe client against stripe-mock, Stripe's server generated from its
# OpenAPI description:
#
#   oracles/stripe/run.sh [--record]
#
# It builds stripe-mock at the version below (in LANES_ORACLE_CACHE, or .lake/oracles) with the Go
# toolchain oracles/go/go.mod names, starts it on a free local port, runs `lake exe
# lanesServiceOracle stripe-mock`, then stops it by its process id. Without go it says it is
# skipped.
set -euo pipefail
root=$(cd "$(dirname "$0")/../.." && pwd)
version=0.206.0
if ! command -v go >/dev/null; then
  echo "stripe-mock: skipped, no go to build stripe-mock"
  exit 0
fi
cache=${LANES_ORACLE_CACHE:-$root/.lake/oracles}
bin=$cache/stripe-mock/$version
if [ ! -x "$bin/stripe-mock" ]; then
  mkdir -p "$bin"
  toolchain=$(awk '$1 == "toolchain" { print $2 }' "$root/oracles/go/go.mod")
  (cd "$bin" && GOTOOLCHAIN="$toolchain" GOBIN="$bin" GOFLAGS=-modcacherw \
    go install "github.com/stripe/stripe-mock@v$version")
fi
log=$cache/stripe-mock.log
"$bin/stripe-mock" -http-addr 127.0.0.1: > "$log" 2>&1 &
mock=$!
trap 'kill "$mock" 2>/dev/null || true' EXIT
port=
for _ in $(seq 100); do
  port=$(sed -n 's/^Listening for HTTP at address: 127\.0\.0\.1:\([0-9]*\)$/\1/p' "$log")
  [ -n "$port" ] && break
  sleep 0.1
done
if [ -z "$port" ]; then
  echo "stripe-mock: it did not start:" >&2
  cat "$log" >&2
  exit 1
fi
echo "stripe-mock $version"
export LANES_STRIPE_MOCK="127.0.0.1:$port"
status=0
(cd "$root" && lake exe lanesServiceOracle stripe-mock "$@") || status=1
exit $status
