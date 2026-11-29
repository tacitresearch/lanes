#!/usr/bin/env bash
# PostgreSQL built from its pinned source, for running the oracles on a version the machine
# does not have:
#
#   oracles/postgres/build.sh 18.7            # prints the directory of its binaries
#   PATH="$(oracles/postgres/build.sh 18.7):$PATH" oracles/postgres/run.sh
#
# The build is kept in .cache/postgres/<version> of the repository (LANES_PG_CACHE names another
# place), and is made once. It needs a C compiler, make, bison, flex, curl and bzip2, and no
# root. The source is checked against the SHA-256 below, which is the one postgresql.org
# publishes beside the archive.
set -euo pipefail
root=$(cd "$(dirname "$0")/../.." && pwd)
version=${1:?usage: oracles/postgres/build.sh VERSION}
case "$version" in
  16.15) sha=c1575341fa7bd40f5274ea465b34390f4dc64cdd0770af327005caaeb9f6b7ed ;;
  16.16) sha=9d5cd8633043b75740d5d59749c6b7365e6aeb53c47098b1a5e80bb18f87881a ;;
  17.11) sha=dd27f2b3c59e73ed14aa3324901242bf69a032a6347805f274e6260322d42979 ;;
  17.12) sha=9cf136a703d8ee2f83465c43be4e9e8e7930c82b0bfba13be7e2537be769ac55 ;;
  18.7) sha=441dfae4280cae3e0425e5f876f80559fb0731c140f1aae22b3e5a54d0411bfd ;;
  *) echo "build.sh: no pinned source for PostgreSQL $version" >&2; exit 2 ;;
esac
prefix="${LANES_PG_CACHE:-$root/.cache/postgres}/$version"
if [ ! -x "$prefix/bin/initdb" ]; then
  work=$(mktemp -d "${TMPDIR:-/tmp}/lanes-pg-build.XXXXXX")
  trap 'rm -rf "$work"' EXIT
  (
    cd "$work"
    curl -fsSLO "https://ftp.postgresql.org/pub/source/v$version/postgresql-$version.tar.bz2"
    if command -v sha256sum >/dev/null; then
      echo "$sha  postgresql-$version.tar.bz2" | sha256sum -c - >/dev/null
    else
      echo "$sha  postgresql-$version.tar.bz2" | shasum -a 256 -c - >/dev/null
    fi
    tar xjf "postgresql-$version.tar.bz2"
    cd "postgresql-$version"
    ./configure --prefix="$prefix" --without-readline --without-zlib --without-icu > configure.log
    make -j"$(getconf _NPROCESSORS_ONLN)" > make.log 2>&1
    make install > install.log
  ) >&2
fi
echo "$prefix/bin"
