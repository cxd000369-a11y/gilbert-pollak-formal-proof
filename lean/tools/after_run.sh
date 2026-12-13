#!/usr/bin/env bash
# Check a newly completed replay and compare it to the build at the project root.
set -euo pipefail
cd -- "$(dirname -- "$0")/.."
if (( $# != 1 )) || [[ ! -f "$1/logs/verify.exit" ]]; then
    printf '%s\n' 'usage (from lean/): bash tools/after_run.sh runs/all.XXXXXXXX' >&2
    exit 2
fi
run=$(cd -- "$1" && pwd -P)
[[ $(cat "$run/logs/verify.exit") == 0 ]]
grep -Fxq 'identical .olean digests 73/73' "$run/logs/clean-compare.log" || {
    echo 'The two .olean sets differ. Review platform, paths and inputs.' >&2
    exit 1
}
unset LEAN_PATH LEAN_SRC_PATH
export PYTHONDONTWRITEBYTECODE=1
dest=$(mktemp -d "$run/extra.XXXXXXXX")
mkdir "$dest/crosscheck"
echo "Additional results: $dest"
record_extra() {
    local key=$1 code=0
    shift
    {
        printf 'cwd=%s\n' "$PWD"
        date -u +%FT%TZ
        printf '$'
        printf ' %q' "$@"
        echo
        "$@" || code=$?
        date -u +%FT%TZ
        printf 'exit_code=%s\n' "$code"
    } >"$dest/crosscheck/$key.log" 2>&1
    echo "$code" >"$dest/crosscheck/$key.exit"
    printf '%s exit_code=%s\n' "$key" "$code"
    if (( code != 0 )); then
        tail -n 24 "$dest/crosscheck/$key.log" >&2
        exit "$code"
    fi
}
record_extra foundations lake env lean --trust=0 -DwarningAsError=true tools/Foundations.lean
record_extra original bash tools/crosscheck.sh export "$dest/tables"
record_extra compare bash tools/crosscheck.sh compare "$dest/tables" "$run/tables"
record_extra guide python3 -B tools/guide.py "$run" "$dest/Guide.html"
record_extra paper lake env lean --trust=0 -DwarningAsError=true tools/PaperStatement.lean
if [[ -d evidence/tables ]]; then
    record_extra reference bash tools/crosscheck.sh compare evidence/tables "$run/tables"
    cmp Guide.html "$dest/Guide.html"
    for key in index.tsv tables/axioms.tsv tables/routes.tsv clean-project.txt clean-closure.txt clean-everything.txt; do
        cmp "evidence/$key" "$run/$key"
    done
    echo 'Saved and new logical tables, replay lists and guide match.'
fi
echo 'Additional checks passed.'
