#!/usr/bin/env bash
# Run at the root of an extracted copy. Existing evidence is never overwritten.
# Reuse only pinned upstream packages for the second project build.
set -euo pipefail
cd -- "$(dirname -- "$0")"
ROOT=$PWD
mode=${1:-all}
case "$mode" in
  all|build|clean) ;;
  *) echo 'usage: bash replay.sh [all|build|clean]' >&2; exit 2 ;;
esac
export PYTHONDONTWRITEBYTECODE=1
export LEAN_NUM_THREADS=${LEAN_NUM_THREADS:-3}
export GP_CHECK_JOBS=${GP_CHECK_JOBS:-3}
unset LEAN_PATH LEAN_SRC_PATH
mkdir -p runs
run=$(mktemp -d "$ROOT/runs/$mode.XXXXXXXX")
out=$run/logs
mkdir "$out"
printf 'Run directory: %s\n' "$run"
printf 'step\texit\tstart_utc\tend_utc\tcommand\n' > "$out/status.tsv"

record_gp() {
  local name=$1 code=0 command start end
  shift
  printf -v command '%q ' "$@"
  start=$(date -u +%FT%TZ)
  printf '%s  %s  started\n' "$start" "$name"
  {
    printf 'cwd=%s\nstart=%s\n$ %s\n' "$PWD" "$start" "$command"
    "$@" || code=$?
    end=$(date -u +%FT%TZ)
    printf '\nend=%s\nexit_code=%s\n' "$end" "$code"
  } >"$out/$name.log" 2>&1
  printf '%s\n' "$code" >"$out/$name.exit"
  printf '%s\t%s\t%s\t%s\t%s\n' "$name" "$code" "$start" "$end" "$command" >>"$out/status.tsv"
  printf '%s  %s  exit_code=%s\n' "$end" "$name" "$code"
  if [ "$code" -ne 0 ]; then tail -n 18 "$out/$name.log" >&2; exit "$code"; fi
}
inspect_gp() {
  local tag=$1
  record_gp "$tag-build" lake build
  record_gp "$tag-lock" python3 audit/check_lock.py
  record_gp "$tag-statement" lake env lean --trust=0 -DwarningAsError=true audit/Statement.lean
  record_gp "$tag-guard" lake env lean --trust=0 -DwarningAsError=true audit/Guard.lean
}
kernel_gp() {
  local tag=$1 subset=$2
  record_gp "$tag-$subset" lake env lean --trust=0 -DwarningAsError=true -s 131072 \
    --run audit/Replay.lean "$subset" "$run/$tag-$subset.txt"
}
record_gp inputs python3 audit/check_lock.py --inputs
record_gp index python3 audit/make_checks.py --index "$run/index.tsv"
# lake build resolves the locked packages if they were not already installed.
inspect_gp main
if [[ $mode == build ]]; then echo 'OK build'; exit 0; fi
record_gp clean-stage python3 audit/stage.py stage "$run/clean"
cd -- "$run/clean"
record_gp clean-before ls -la .lake
inspect_gp clean
cd -- "$ROOT"
record_gp clean-compare python3 audit/stage.py compare "$run/clean"
if [[ $mode == clean ]]; then echo 'OK clean'; exit 0; fi
# All of the long checks below operate on the rebuilt copy.
cd -- "$run/clean"
record_gp clean-source lake env python3 audit/source_check.py
record_gp clean-axioms lake env lean --trust=0 -DwarningAsError=true audit/Check.lean
kernel_gp clean project
kernel_gp clean closure
kernel_gp clean everything
record_gp clean-deps lake env lean --trust=0 -DwarningAsError=true -s 131072 \
  --run audit/Dependencies.lean "$run/tables"
record_gp verify python3 audit/verify.py "$run"
cd -- "$ROOT"
echo "OK all"
