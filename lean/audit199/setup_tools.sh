#!/usr/bin/env bash
# Build external checkers at the recorded revisions. Do not overwrite existing tools.
set -euo pipefail
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
if [[ $# -ne 1 || -e $1 || -L $1 ]]; then
  echo 'usage: bash audit199/setup_tools.sh NEW_TOOLS_DIRECTORY' >&2
  exit 2
fi
dir=$(realpath -m "$1")
mkdir -p "$dir"
cd "$dir"

fetch_checker() {
  local name="$1" repo="$2" rev="$3"
  mkdir "$name"
  git -C "$name" init -q
  git -C "$name" remote add origin "https://github.com/$repo.git"
  git -C "$name" fetch --depth=1 --no-tags origin "$rev"
  git -C "$name" checkout -q --detach "$rev"
  test "$(git -C "$name" rev-parse HEAD)" = "$rev"
  printf '%s %s\n' "$name" "$rev"
}

fetch_checker lean4export leanprover/lean4export bae5a4a9c1cddec1fd97a82907cb5be9da884b2d
fetch_checker nanoda_lib ammkrn/nanoda_lib 7aa17cf6d5aca6a298db935f5a317076db2d1e25
fetch_checker lean4lean digama0/lean4lean c0273e3c2de46a7de695fca618376a5b9aa84489
for t in lean4export lean4lean; do
  (
    cd "$t"
    test "$(lean --githash)" = 6caaee842e9495688c1567e78c0e68dbb96942aa
    lake build "$t"
    sha256sum ".lake/build/bin/$t"
  )
done
(
  cd nanoda_lib
  rustc --version
  cargo --version
  cargo build --locked --release --bin nanoda_bin -j1
  sha256sum Cargo.lock target/release/nanoda_bin
)
