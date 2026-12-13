# Ordinary Gilbert–Pollak inequality · Lean 4

For each finite set $X$ of at least two points in the real Euclidean plane, the infimum of the Euclidean minimum spanning tree lengths of **all** finite supersets of $X$ is at least $\sqrt{3}/2$ times the Euclidean minimum spanning tree length of $X$.

Read the [independent specification](GP/Problem.lean#L14) first. Then examine the [main theorem](GP.lean#L28), [standard graph version](GP.lean#L58) and [proof of the independent specification](GP.lean#L70). The separate [cost comparison](tools/PaperStatement.lean) includes every finite spanning tree, with arbitrary auxiliary points. [GeometricInf.lean](GP/GeometricInf.lean) handles connected unions of segments.

This is the complete ordinary-inequality proof library. AI systems participated extensively in research, implementation and internal review. **The work has not received external mathematical peer review.** The project has no uniform reuse license. Refer to the [project and rights record](https://github.com/cxd000369-a11y/gilbert-pollak-formal-proof/blob/v1.0.0/docs/rights.md).

## Read the recorded evidence

From this directory, on Linux with Python 3.11 or later and GNU coreutils, run

```bash
sha256sum --check --quiet SHA256SUMS
python3 -B tools/recheck.py
python3 -B tools/english_guide.py --compare
python3 -B tools/trace.py --list GP.Trial.Ready.connected
```

These commands check saved files offline. The data in [evidence/](evidence/) come from the release verification run. Inspect the [20 steps](evidence/logs/status.tsv), [statement](evidence/logs/clean-statement.log), [full replay](evidence/logs/clean-everything.log) and [graph verification](evidence/logs/verify.log). Download [Guide.en.html](Guide.en.html) or [Guide.html](Guide.html) and open it locally for a navigable proof index. Both guides are script-free.

## Rebuild and rerun the kernel

Use a fresh directory, Bash, Git, Python 3, a C toolchain, network access for upstream dependencies, and the official **Lean 4.19.0** distribution including Lake. With elan installed, `elan toolchain install leanprover/lean4:v4.19.0` installs that release. The following commands assume a filesystem with symlinks and a path without spaces.

```bash
set -euo pipefail
unset LEAN_PATH LEAN_SRC_PATH
export LEAN_NUM_THREADS=3 GP_CHECK_JOBS=3
lean --version
lake --version
python3 -B audit/check_lock.py --inputs
python3 -B tools/fetch_pins.py
lake build
mkdir -p runs
driver=$(mktemp runs/driver.XXXXXXXX)
bash replay.sh all | tee "$driver"
run=$(sed -n '1s/^Run directory: //p' "$driver")
test -n "$run"
bash tools/after_run.sh "$run"
```

The optional fetch helper is for a new checkout. It fetches all nine Git revisions, including the exact ProofWidgets tag. Alternatively let Lake clone the packages from the existing manifest. Do not run `lake update`. The script `replay.sh` creates a new directory under `runs/` and rebuilds the project with just the upstream package directory linked. The last line of the driver must be `OK all`. The additional script checks the foundation printout, the paper statement, the export of the original build and the archived logical tables against the rebuilt copy. A difference in compiled bytes requires inspection. The version, architecture and environment can affect binary output.

## What is in this directory?

| Files | Function |
| --- | --- |
| [GP.lean](GP.lean), [GP/](GP/), [GP135.lean](GP135.lean), [GP135/](GP135/) | 73 proof modules, with 700 named source theorems. |
| [lakefile.toml](lakefile.toml), [lake-manifest.json](lake-manifest.json), [lean-toolchain](lean-toolchain) | Original targets, lock and compiler. The Lake package name and internal version are historical. |
| [audit/](audit/), [replay.sh](replay.sh) | Build, guards, source checks, axiom audit, kernel replay and dependency export. |
| [frozen/](frozen/), [tools/historical/](tools/historical/) | Ordinary text, the release input pins and the earlier handoff checker. The complete engineering containers remain preserved outside the repository. |
| [tools/](tools/), [evidence/](evidence/) | Additional tests, offline reader and data. None is imported by the proof libraries. |
| [docs/](docs/) | Historical Chinese documentation, including the [proof outline](docs/PROOF.md) and [audit method](docs/AUDIT.md). Use the instructions on this page with the public package. |

For details see the [full reproduction guide](https://github.com/cxd000369-a11y/gilbert-pollak-formal-proof/blob/v1.0.0/docs/reproduction.md) and [paper correspondence](https://github.com/cxd000369-a11y/gilbert-pollak-formal-proof/blob/v1.0.0/docs/proof-map.md).

## 中文入口

先读 [独立题面](GP/Problem.lean)，再看 [三个定理](GP.lean)。[离线中文索引](Guide.html) 可在本地打开，按名称搜索和展开定理。[原证明说明](docs/PROOF.md) 记录从纸面到形式化的路线。离线核对已保存的数据与重跑 Lean 内核分别使用上面的两组命令。公开版不需要私有交接文件。项目内部的 AI 辅助审查尚未获得外部数学同行评审。
