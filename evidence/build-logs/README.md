# Build records

Times inside the captured logs are UTC. The runs used the official x86-64 Linux package `lean-4.19.0-linux.tar.zst`, 343,842,845 bytes. Its locally observed SHA-256 was `6fe3ce97a58f44e2b3567d455b994eacec5bfe9ae7774f2a573444480ba813fe`. The upstream release metadata list the size and no publisher digest for this file. Lean reported commit `6caaee842e9495688c1567e78c0e68dbb96942aa`. See [the toolchain release](https://github.com/leanprover/lean4/releases/tag/v4.19.0) and [the pinned repository licenses](../../docs/dependency-licenses.md).

## Build history

| Record | Meaning |
| --- | --- |
| [Archive recovery](origin-recovery.log) · [delivery manifest](delivery-check.log) · [original files](origins-complete.log) | Recovering and checking the original engineering archive, 99-file handoff and six checkpoints. |
| [Handoff setup](handoff-setup.log) · [first build](handoff-build.log) | Original files in their restored layout. The original audit driver ran after this build. |
| [Unpacked checks](unpacked/recheck.log) · [build](unpacked/logs/status.tsv) · [comparison](unpacked/compare.log) | Independent unpacking of the recovered engineering archive, its offline audit and its project build. This third copy used the handoff run's upstream packages. It ran the shorter `build` mode. |
| [Public setup](public-setup.log) · [source build](public-build.log) · [extra checks](public-extras.log) | A separate copy, with nine fresh Git checkouts. Before the first source build this tree had no project or dependency `.olean` files. Its full verification is under [lean/evidence](../../lean/evidence/). |
| [Input control tests](input-controls.log) | The public checker was also run on disposable altered inputs, including a missing specification, changed proof and unexpected module. [Repeat the tests](../../lean/tools/test_inputs.py). |
| [English manuscript](manuscript.log) | XeLaTeX build and equality check, distinct from the downstream Lean test named [paper](../../lean/evidence/crosscheck/paper.log). |

## Optional cache attempts

Two optional mathlib cache requests occurred during preparation. Their failure output is kept separate.

- The [first attempt](handoff-cache.log) stopped at the ProofWidgets release fetch. The shallow checkout initially lacked its release tag. The tag `v0.0.57` was fetched and checked against the pinned commit. The [public setup helper](../../lean/tools/fetch_pins.py) includes this check.
- On a preliminary public tree the cache client built successfully. The [partial transcript](public-cache-partial.log) records HTTP 403 errors. The transfer was stopped after repeated failures, with zero downloaded mathlib cache files. This transcript ends mid-command. Its last progress line is not a successful completion record.

The generated cache-client build directories were set aside before that preliminary build. After three out-of-scope sentences were omitted from the 135 excerpt, the final public build started in another empty directory and made no cache request. It fetched all nine pinned source repositories again. The two full runs documented here used mathlib compiled from the recorded Git sources. Upstream packages and their build assets remain external requirements. The [reproduction instructions](../../docs/reproduction.md) omit the cache requests.
