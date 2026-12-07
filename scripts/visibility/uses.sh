#!/bin/bash
# Who names each declaration of a directory: the data `scripts/visibility/plan.py` plans from.
#
#   scripts/visibility/uses.sh Lanes.Db
#   scripts/visibility/uses.sh Lanes.Lib,Lanes.Data
#
# From the repository root, after `lake build Lanes Lanes.Proofs Lanes.Semantics Lanes.Services
# Lanes.Testing LanesTests LanesCli LanesReach`, and `lake build` in every example and in
# `bench/`. It reads the built modules of the library, its tests and tools, the examples and the
# bench, and writes one `.tsv` per
# package to `.lake/visibility/` (the format is in `scripts/visibility/Uses.lean`). Modules that
# define `main` are read one at a time, since two cannot be imported together.
set -euo pipefail
prefix=${1:?usage: scripts/visibility/uses.sh <module-prefix>}
out=.lake/visibility
lib=$PWD/.lake/build/lib/lean
mkdir -p "$out"
rm -f "$out"/*.tsv

modules() { # <package dir> <its built modules> <git globs>...
  (cd "$1" && git ls-files "${@:3}" | grep '\.lean$' | grep -v templates | while read -r file; do
    module=$(echo "${file%.lean}" | tr / .)
    [ -f "$2/${file%.lean}.olean" ] || continue
    if grep -q '^\(unsafe \|partial \)\?def main' "$file"; then echo "MAIN $module"; else echo "$module"; fi
  done)
}

uses() { # <package dir> <its built modules> <git globs>...
  local all plain mains path=$2
  all=$(modules "$@")
  plain=$(echo "$all" | grep -v '^MAIN' || true)
  mains=$(echo "$all" | grep '^MAIN' | sed 's/MAIN //' || true)
  [ "$1" = . ] || path=$2:$lib
  # shellcheck disable=SC2086
  lake env lean --run scripts/visibility/Uses.lean "$prefix" "$path" $plain
  for module in $mains; do
    lake env lean --run scripts/visibility/Uses.lean "$prefix" "$path" "$module"
  done
}

uses . "$lib" 'Lanes/**' Lanes.lean 'LanesTests/**' 'LanesCli/**' 'LanesReach/*.lean' > "$out/library.tsv"
for dir in examples/*/ bench/; do
  [ -d "$dir/.lake/build/lib/lean" ] || { echo "uses.sh: $dir is not built" >&2; exit 1; }
  uses "$dir" "$PWD/$dir.lake/build/lib/lean" . > "$out/$(basename "$dir").tsv"
done
wc -l "$out"/*.tsv
