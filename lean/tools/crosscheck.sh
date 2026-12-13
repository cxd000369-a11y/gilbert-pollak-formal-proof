#!/usr/bin/env bash
# Export the dependency graph from the first build for an independent byte comparison.
set -euo pipefail
cd -- "$(dirname -- "$0")/.."
unset LEAN_PATH LEAN_SRC_PATH
export LEAN_NUM_THREADS=${LEAN_NUM_THREADS:-2}
case ${1:-compare} in
  export)
    test $# -eq 2
    dest=$2
    mkdir -p "$dest"
    echo "cwd=$PWD"
    date -u +%FT%TZ
    set -x
    lake env lean --trust=0 -DwarningAsError=true -s 131072 --run audit/Dependencies.lean "$dest"
    set +x
    date -u +%FT%TZ
    ;;
  compare)
    test $# -eq 3
    for f in modules.txt imports.tsv constants.tsv direct.tsv compiler.tsv; do
      cmp "$2/$f" "$3/$f"
      sha256sum "$2/$f" "$3/$f"
    done
    echo 'Identical module and constant graphs, including the 13 root columns'
    ;;
  *) echo 'usage: bash tools/crosscheck.sh export dir | compare dir1 dir2' >&2; exit 2 ;;
esac