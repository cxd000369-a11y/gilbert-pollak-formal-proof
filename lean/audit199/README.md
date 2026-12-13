# Replaying the even result

[Problem statements](../GPEven/Problem.lean) · [P](../GPEven/ContactProblem.lean) · [55 theorem roots](roots.txt) · [Type guards](Guard.lean) · [Paper map](../../docs/even/proof-map.md) · [Mathematical review](../../audits/even/README.md)

The v2.0.0 checks cover the even result, including the prescribed-distance theorem, both equality directions, attainment, the count of geometric images and sharpness. The v1.0.0 evidence and `lean/replay.sh` belong to the ordinary result. Use [the v1 tag](https://github.com/cxd000369-a11y/gilbert-pollak-formal-proof/tree/v1.0.0) to reproduce that edition.

## Inspect an existing run offline

Download the complete source and evidence ZIPs in the [v2.0.0 release](https://github.com/cxd000369-a11y/gilbert-pollak-formal-proof/releases/tag/v2.0.0). Verify their hashes against the published `SHA256SUMS`, then extract them into sibling directories. In the source root, set `REV` to the 40-character **source** commit named in the release. The evidence contains the raw exporter input. Allow about 300 MB to unpack it. Use Python 3.11 or later on Linux.

```bash
python3 -B scripts/check_even_bundle.py ../GP-even-v2.0.0-evidence/checks --commit "$REV"
```

This [offline program](../../scripts/check_even_bundle.py) checks both SHA-256 manifests, reconstructs Git blobs, directories and the commit from the source files, recorded modes and commit object, and verifies the command results. It runs the dependency comparison and the paper-map check again in scratch space. The script never executes commands taken from a log. It checks the recorded structural comparison against the decoded counts. Repeating the actual term-by-term comparison with the environment also requires a Lean build. A published hash or a revision you have independently obtained is needed to establish which version was checked. Run the following procedure for **new proof checks**.

## Clean verification from source

The recorded platform was Linux x86-64 with GNU coreutils, Git, Bash, Python 3.12.14, SymPy 1.14.0, Lean 4.19.0 with its standard source tree, Lake 5.0.0 and Rust/Cargo 1.94.0. Use a compiler and linker suitable for Lean and Rust. Network access to GitHub and the Cargo registry is needed to fetch missing sources. The [paper build instructions](../../paper/even/BUILD.md) list the TeX, font and PDF tools needed for the optional byte-for-byte PDF rebuild. The release run includes that rebuild.

| Component | Revision |
| --- | --- |
| Lean | [`6caaee842e9495688c1567e78c0e68dbb96942aa`](https://github.com/leanprover/lean4/tree/6caaee842e9495688c1567e78c0e68dbb96942aa) |
| mathlib | [`c44e0c8ee63ca166450922a373c7409c5d26b00b`](https://github.com/leanprover-community/mathlib4/tree/c44e0c8ee63ca166450922a373c7409c5d26b00b) and eight other packages in [lake-manifest.json](../lake-manifest.json) |
| lean4export | [`bae5a4a9c1cddec1fd97a82907cb5be9da884b2d`](https://github.com/leanprover/lean4export/tree/bae5a4a9c1cddec1fd97a82907cb5be9da884b2d) |
| Nanoda | [`7aa17cf6d5aca6a298db935f5a317076db2d1e25`](https://github.com/ammkrn/nanoda_lib/tree/7aa17cf6d5aca6a298db935f5a317076db2d1e25) |
| Lean4Lean | [`c0273e3c2de46a7de695fca618376a5b9aa84489`](https://github.com/digama0/lean4lean/tree/c0273e3c2de46a7de695fca618376a5b9aa84489) |

Start with a new parent directory. The commands below assume the pinned Lean distribution is on `PATH` or selected through the toolchain files. Set up SymPy in your Python environment. Do not set `LEAN_PATH` or `LEAN_SRC_PATH`. No previous project build is allowed. Keep the tools and output outside the Git repository.

```bash
set -euo pipefail
git clone --branch v2.0.0 --single-branch https://github.com/cxd000369-a11y/gilbert-pollak-formal-proof.git gp
cd gp/lean
git rev-parse HEAD
lean --version
lake --version
export LEAN_NUM_THREADS=3 MATHLIB_NO_CACHE_ON_UPDATE=1 PYTHONDONTWRITEBYTECODE=1
run=$(mktemp -d)
echo "$run"
python3 -B tools/fetch_pins.py >"$run/fetch.log" 2>&1
bash audit199/setup_tools.sh "$run/tools" >"$run/tools.log" 2>&1
rc=0
python3 -B -u audit199/verify.py --tools "$run/tools" --out "$run/checks" \
  --workers 3 --paper >"$run/run.log" 2>&1 || rc=$?
echo "$rc" >"$run/run.exit"
tail -30 "$run/run.log"
test "$rc" = 0
python3 -B ../scripts/check_even_bundle.py "$run/checks" --commit "$(git rev-parse HEAD)"
```

Use `--workers 1` for less concurrent memory use. Omitting `--paper` skips only the PDF rebuild and comparison. It is recorded as such in `result.json`. The frozen text, exact revisions, mathematical review replay and both proof checkers are still required. To run only the Lean project build, run `lake build` after the dependency fetch in a separate clean checkout.

[`tools/fetch_pins.py`](../tools/fetch_pins.py) fetches exact revisions. [`setup_tools.sh`](setup_tools.sh) builds the three checker repositories including the exporter. The [driver](verify.py) first builds the 29 directly imported mathlib modules and their dependencies through Lake. Existing matching upstream packages may be reused. The release preparation also tested a fresh source fetch because the optional prebuilt mathlib cache returned HTTP 403 in the build environment. The procedure does not require that cache. A project build directory or any project `.olean` in a source directory fails the initial check.

## What is checked

1. [Inventory](inventory.py) verifies clean checkouts and pins, including both independent problem files, policy, root list and Lake lock. It checks imports, source reachability and a list of disallowed constructs. `GP` and `GP135` contribute the unchanged ordinary-edition foundations. `GPEven` adds 259 modules. The source scan is supplemental.
2. The frozen mathematical input is checked against the edit script. The independent [review calculations](../../audits/even/GP199-checks.py) are repeated. The driver compares all output lines after the environment version line and separately records exact byte equality. These calculations do not enter Lean.
3. The driver compiles the independent main definitions, runs `lake build`, verifies the set of 332 local module outputs, checks the contact formulation and applies the results to the [guards](Guard.lean). [Definitions](Definitions.lean) expands the mathematical vocabulary. [Targets](Targets.lean) prints every theorem type and its transitive axioms.
4. [Replay.lean](Replay.lean) reads compiled declarations at trust level 0. It builds their dependency closure, then starts a **second, empty kernel environment** with no imports or declarations and trust level 0. Each checked declaration or mutual block goes through `Kernel.Environment.addDeclCore`. The kernel reconstructs constructors and recursors. The script compares types and bodies, checks generated constructor and recursor metadata and collects each root's axioms again. The number of submissions is smaller than the number of names. The replay program is outside the proof project.
5. The `closure` run accepts no exclusion. The additional `everything` run selects logical entries of every project module and their dependencies. It reports compiler-generated unsafe or partial entries excluded at selection time. Both runs reject any such entry in a logical dependency closure. The command is `lake env lean --trust=0 -s 131072 --run audit199/Replay.lean closure OUT/closure.names`, or `everything OUT/wide.names` for the broad run. A development replay exhausted the default stack. The driver provides additional stack space and streams the dependency table.
6. The exporter is invoked on `GPEven` with the exact ordered [roots](roots.txt) after `--`. Nanoda checks the complete `all.ndjson` against [strict.json](strict.json). Only `propext`, `Classical.choice` and `Quot.sound` are permitted, and violations are fatal. The natural number and string extensions are enabled. The driver hashes the input before and after checking. A negative control removes `Classical.choice` and must reject the **same input** with exit 1 and a specific error.
7. [Readback.lean](Readback.lean) independently parses the same export into Lean names, universe levels and expressions. It matches every declaration against the project environment, including the types, definition bodies, theorem proofs, opaque values, block data and recursor rules. It uses Lean's alpha equivalence like the exporter's term table, ignoring binder names and binder annotations and stripping elaboration metadata. There is no reduction or proof-irrelevance shortcut. A second negative control changes a bound-variable index in a short copy through the first inductive block. The readback must report a type mismatch at Equivalence. This standalone utility is compiled with Lean and leanc in a temporary directory. It contributes no input to the formal proof. Nanoda remains the independent type checker.
8. [check_export.py](check_export.py) reads the NDJSON expressions and reconstructs the references in types and bodies. It compares each direct edge using the Lean 4.19 `getUsedConstantsAsSet` convention, including mutual type names. It checks the full union and every root separately. Projection type names and recursor-rule references must resolve. Extra records must be explained by complete blocks. The script also checks that the geometric argument is upstream of the bounds and the recovery argument is upstream of the full results. The ordinary final theorem is forbidden as a dependency. [The paper map](../../scripts/check_even_map.py) checks source line numbers, modules and actual closure membership.
9. The [supplementary probe](GcdProbe.lean) imports only `Init.Data.Nat.Gcd` after `prelude`. It is compiled with standard Lean, then run with `LEAN_PATH=. lean4lean --fresh GcdProbe`. At the pin above the latter exits 1 with `(kernel) invalid form for primitive def Nat.gcd`. The supplement is **NOT_PASSED**, and the GP run is **NOT_RUN**. No constant is skipped or replaced. The driver only attempts the full supplemental pass if the probe succeeds. This failure is independent of the required standard-kernel and Nanoda checks.
10. The final inventory must match the first, the checked-out commit must be unchanged and every tracked file must still have its original hash. [notices.py](notices.py) records the exact external modules used by the logical closure, their source and compiled hashes and the upstream license notices.

## Reading the evidence

| Files inside `checks/` | Meaning |
| --- | --- |
| `commit.txt`, `commit.raw`, `tree.raw`, `source.sha256`, `environment.json` | Source identity, modes, file hashes and the clean starting state |
| `commands.jsonl`, `*.exit`, `*.log`, `modules.sha256` | Working directories relative to `lean/`, exact invocations, times, return codes, outputs and local build products |
| `definitions.log`, `targets.log`, `roots.tsv` | Definitions, statements, axiom reports and per-root counts including each root itself |
| `kernel.log`, `wide.log`, `closure.names`, `wide.names` | Two empty-environment checks and their full name sets |
| `closure.tsv`, `membership.tsv` | Declaration, module and direct edges in each row of the first table. In the second, an inclusive reachability column for each root. |
| `all.ndjson`, `export.sha256`, `export.tsv`, `extra.tsv`, `opaque.tsv` | Actual Nanoda input, digest, record types, block extras and upstream opaque entries. The latter have checked bodies. |
| `readback.log`, `altered-prefix.ndjson`, `altered.log` | Structural comparison and deliberately changed first block with the expected error |
| `coverage.log`, `map.log`, `negative.log`, `lean4lean.json` | Comparison, indexed declarations, deliberately rejected policy and separate supplementary status |
| `review.log`, `paper/`, `upstream/`, `result.json`, `SHA256SUMS` | Review output, PDF rebuild when requested, upstream sources and notices, summary and full run manifest |

To check the exported input with a separately built Nanoda, unpack the evidence, change into `checks/` and run `sha256sum --check export.sha256` followed by `/absolute/path/to/nanoda_lib/target/release/nanoda_bin strict.json`. Compare its total with `export.tsv` including block extras. No access to Lean or the original build cache is required for this last run.

A successful exit of the main driver concerns the required machine checks. The three expected nonzero exits are `negative.exit` for the deliberately restricted policy, `altered.exit` for the changed index, and `probe.exit` for the separately reported Lean4Lean incompatibility. The correspondence of the definitions to the intended problem is a mathematical review question. The [statement guide](../../docs/even/statement.md) and [revision log](../../audits/even/README.md) accompany the logs.
