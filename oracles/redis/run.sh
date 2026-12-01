#!/usr/bin/env bash
# The service oracles of the Redis models against redis-server, or valkey-server:
#
#   oracles/redis/run.sh [--record]
#
# It needs Redis 7 or later, or Valkey, for `--enable-debug-command`. It starts the server
# named by LANES_REDIS_SERVER (redis-server by default) on a free port,
# with nothing saved but the snapshot the run asks for and DEBUG allowed from this machine, runs
# `lake exe lanesServiceOracle redis redis-pubsub`, then stops the server by its process id.
# Without the server it fails.
set -euo pipefail
root=$(cd "$(dirname "$0")/../.." && pwd)
server=${LANES_REDIS_SERVER:-redis-server}
if ! command -v "$server" >/dev/null; then
  echo "redis, redis-pubsub: not run, no $server" >&2
  exit 1
fi
dir=$(mktemp -d)
port=$(python3 -c 'import socket; s = socket.socket(); s.bind(("127.0.0.1", 0)); print(s.getsockname()[1])')
"$server" --port "$port" --bind 127.0.0.1 --save "" --appendonly no --dir "$dir" \
  --enable-debug-command local > "$dir/server.log" 2>&1 &
pid=$!
trap 'kill "$pid" 2>/dev/null || true; rm -rf "$dir"' EXIT
for _ in $(seq 100); do
  if python3 -c "import socket; socket.create_connection(('127.0.0.1', $port), 1)" 2>/dev/null; then
    break
  fi
  sleep 0.1
done
"$server" --version
export LANES_REDIS="127.0.0.1:$port"
status=0
(cd "$root" && lake exe lanesServiceOracle redis redis-pubsub "$@") || status=1
exit $status
