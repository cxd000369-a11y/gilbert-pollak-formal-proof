# Reproducing the proof

Use a fresh directory for each attempt. Keep the original configuration and the saved logs. There are three distinct tests. An offline check reads the saved evidence, a full run actually builds and submits proof terms to Lean, and a cross-check compares the new logical outputs to the archived ones.

## 1. Select and verify the files

Take the commit recorded in the [v1.0.0 release](https://github.com/cxd000369-a11y/gilbert-pollak-formal-proof/releases/tag/v1.0.0). If using the custom release ZIP, first verify the asset against the release checksum list. The archives that GitHub generates automatically can use different ZIP metadata. For a Git checkout, use

```bash
git clone --branch v1.0.0 --depth 1 \
  https://github.com/cxd000369-a11y/gilbert-pollak-formal-proof.git gp-review
cd gp-review
git rev-parse HEAD
sha256sum --check --quiet evidence/SHA256SUMS
cd lean
```

The standalone Lean ZIP starts with the equivalent of the `lean/` directory. From there, without fetching any dependency, run

```bash
sha256sum --check --quiet SHA256SUMS
python3 -B tools/recheck.py
python3 -B tools/english_guide.py --compare
python3 -B tools/test_inputs.py
python3 -B tools/trace.py --list
```

The original offline checker validates the files and recorded commands. It recomputes reachability, axiom sets, routes and the Chinese guide in a temporary copy. The English guide comparison checks every unchanged code block. The input tests check altered files in a temporary directory. The last command recomputes all 13 closure sizes. These checks use Python's standard library. Consult [the evidence guide](../evidence/README.md) to distinguish the two fresh runs from the earlier records.

A matching digest detects changes relative to a trusted manifest. Neither a digest beside a file nor a Git tag by itself authenticates a publisher or a proof. Read the scripts and compare the revision with a separately recorded value before running code.

## 2. Prepare Lean

The recorded machine ran Debian 13 on x86-64, with a four-CPU quota, 16 GiB memory limit, GNU Bash 5.2, Git 2.56.1 and Python 3.12.14. Allow several GiB of working space for Lean, source checkouts and compiled dependencies. Use an ordinary path without spaces on a filesystem supporting symlinks. On Linux have Git, a C toolchain, Bash, Python 3.11 or newer, GNU coreutils, `cmp`, `grep`, `tar`, `zstd` and the official Lean distribution available.

With [elan](https://github.com/leanprover/elan) installed, run `elan toolchain install leanprover/lean4:v4.19.0`. Alternatively put the official [Lean v4.19.0](https://github.com/leanprover/lean4/releases/tag/v4.19.0) distribution's `bin` directory first on `PATH`. The release checks used the latter route.

```bash
set -euo pipefail
unset LEAN_PATH LEAN_SRC_PATH
export LEAN_NUM_THREADS=3 GP_CHECK_JOBS=3
lean --version
lake --version
python3 -B audit/check_lock.py --inputs
python3 -B tools/fetch_pins.py
```

Expect Lean 4.19.0 (commit beginning `6caaee842e94`), Lake 5.0.0 and 88 public input matches, with a second check against seven earlier files. [fetch_pins.py](../lean/tools/fetch_pins.py) requires an empty package area. It performs shallow fetches of the nine exact revisions in [lake-manifest.json](../lean/lake-manifest.json), including the tag `v0.0.57` for ProofWidgets. It refuses to replace an existing checkout. If direct commit fetches are restricted, omit the helper in a **new** tree and let Lake obtain the locked dependencies. Networking is needed for fresh clones and may be needed for upstream build assets. Never run `lake update` to resolve an error while reproducing this edition.

The mathlib commit is `c44e0c8ee63ca166450922a373c7409c5d26b00b`. See the [complete pin and license register](dependency-licenses.md). The ordinary build needs no private handoff documents and no previously built project files.

## 3. Run the original commands

In the same Bash session, with `pipefail` enabled, run

```bash
lake build
mkdir -p runs
driver=$(mktemp runs/driver.XXXXXXXX)
bash replay.sh all | tee "$driver"
run=$(sed -n '1s/^Run directory: //p' "$driver")
test -n "$run"
cat "$run/logs/status.tsv"
bash tools/after_run.sh "$run"
python3 -B tools/trace.py --tables "$run/tables" GP.Trial.Ready.connected
sha256sum --check --quiet SHA256SUMS
```

The first command builds the Lake targets `GP135` and `GP`. [replay.sh](../lean/replay.sh) allocates a new directory under `runs/` on every invocation. If standard output was redirected differently, take the directory from its first line. Preserve the entire directory on failure. The modes `build` and `clean` stop before the kernel stages. Only `all` runs all 20 steps.

| Steps | Inspect |
| --- | --- |
| 1–2 | The frozen input pins and the generated 700-entry theorem index. |
| 3–6 | First build, exact toolchain and dependency checkouts, statement and guards. |
| 7–8 | A fresh project with no compiled proof modules. Only the pinned upstream package directory is linked. |
| 9–13 | Second build, repeated checks, byte comparison of sources and hashes for 73 compiled modules. |
| 14–15 | Per-file elaboration, private theorem checks and public axiom outputs. |
| 16 | Project declarations above the upstream base. |
| 17–18 | Union of the three theorem closures, then the complete logical project with dependencies, each from an empty environment. |
| 19–20 | Dependency export and separate graph traversal. |

The driver must exit zero, record 20 zero exits and finish with `OK all`. Inspect the actual types and the three permitted axioms in the [status report](verification-status.md). Lean combines several names into one submission for some declaration groups. The number of kernel submissions differs from the number of names.

[after_run.sh](../lean/tools/after_run.sh) requires matching local compiled digests. It regenerates the graph from the first build, compares five export files byte for byte, prints foundations, regenerates the guide and elaborates the downstream [paper check](../lean/tools/PaperStatement.lean). With the release evidence present, it also compares the archived tables, source index, three replay lists and guide. It preserves the results under a new `extra.*` directory. Log timestamps and paths vary. A difference in logical tables merits investigation even if all commands returned zero.

## When a check fails

- **Network or binary cache** — the release run built the required mathlib modules from source. `lake exe cache get` is optional. If the cache is inaccessible, try the commands above on a clean tree. Verify the ProofWidgets release tag before diagnosing a Lean failure.
- **Memory pressure** — set `LEAN_NUM_THREADS=1` and `GP_CHECK_JOBS=1`, then retry in a fresh checkout. Keep the same toolchain and revisions.
- **Lock mismatch** — record the particular repository, revision, URL and status. The checker inspects actual Git checkouts. A package directory of loose files is insufficient. A Git URL rewrite may change the observed URL.
- **Unexpected binary difference** — compare toolchain revision, system, inputs, build paths and logical data. Reproduction across different architectures has not been established. Keep the output rather than editing the expected hashes.
- **Mathematical mismatch** — quote the first differing definition or theorem and the hypotheses it changes. See the [review guide](review-guide.md) and [reproduction issue form](https://github.com/cxd000369-a11y/gilbert-pollak-formal-proof/issues/new?template=04-reproduction.yml). Redact private account and machine details.

## Other evidence

[The paper build](../paper/README.md) has its own toolchain and comparison. The [provenance record](provenance.md) explains how a holder of the original handoff can authenticate all three historical objects. The original and public proof sources can be checked independently of the online article or any chat history.
