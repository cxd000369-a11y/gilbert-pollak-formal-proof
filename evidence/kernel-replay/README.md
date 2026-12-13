# Comparing kernel runs

The proof libraries were built in separate directories from the original handoff and from the public inputs. A third copy was unpacked from the original engineering archive for a build comparison. The project also has an earlier set of logs. Start with the **public reproduction** to check this edition.

| Run | Commands and evidence | Role |
| --- | --- | --- |
| Public reproduction | [Initial build](../build-logs/public-build.log) · [20 steps](../../lean/evidence/logs/status.tsv) · [cross-checks](../../lean/evidence/crosscheck/) | New build from the public inputs and separately obtained upstream sources. |
| Handoff reproduction | [Initial build](../build-logs/handoff-build.log) · [driver](handoff/driver.log) · [20 steps](handoff/logs/status.tsv) · [cross-checks](handoff/crosscheck/) | New build and replay from the complete original 99-file input tree, with the original input checker. |
| Unpacked build | [Six steps](../build-logs/unpacked/logs/status.tsv) · [comparison](../build-logs/unpacked/compare.log) | A fresh copy of the recovered historical ZIP. Shared only upstream packages with the handoff tree. No separate full replay is attributed to this copy. |
| Historical | [Original 20 steps](../historical/lean/logs/status.tsv) · [archived audit](../historical/GP-Ordinary-audit.md) | Evidence from the earlier formalization. |

Both new full runs execute the original `bash replay.sh all`. Each uses a second project directory without project build products, linked to the pinned upstream packages of its own first build. The source pass re-elaborates 73 modules plus nine batches for private declarations. Kernel replay operates on the rebuilt declarations. Every step records its own exit code.

## Three kernel passes within each full run

| Scope | Names | Kernel submissions | Initial imports | Public log |
| --- | ---: | ---: | ---: | --- |
| Local logical project above the library base | 1,465 | 1,412 | 3,530 | [project](../../lean/evidence/logs/clean-project.log) |
| Joint dependencies of the three result theorems | 27,533 | 26,656 | 0 | [closure](../../lean/evidence/logs/clean-closure.log) |
| All local logical declarations and their dependencies | 34,149 | 33,130 | 0 | [everything](../../lean/evidence/logs/clean-everything.log) |

The [replay code](../../lean/audit/Replay.lean) checks that the two empty bases have no imported modules or declarations. Trust level is zero. A single kernel submission can define several names, for example in inductive declarations. The three final roots have overlapping dependencies. In particular, summing their individual sizes would overcount. There are 323 compiler-only entries outside the logical union. See [compiler.tsv](../../lean/evidence/tables/compiler.tsv).

## What matched?

[logical-matches.tsv](logical-matches.tsv) compares the original delivery, the handoff run and the public run. Five files come directly from Lean, two tables from the independent traversal, and the remaining entries are the three replay lists, the theorem index and the original Chinese guide. [compiled-matches.tsv](compiled-matches.tsv) records the common hash for each of the 73 local `.olean` files. It reports observations on the tested platform. It makes no claim of identical compiled bytes on every platform.

Each run also compares two exports of the graph. The handoff records include a [comparison to the historical package](handoff/crosscheck/previous.log). The [public comparison](../../lean/evidence/crosscheck/compare.log) uses both builds of the distributed sources. The optional [paper audit](../../lean/tools/PaperStatement.lean) is run downstream. It does not enlarge the proof libraries.

From a clean copy of the repository, run `python3 -B scripts/check_tree.py`. It checks file coverage, the driver and 20 command records of each full run, the original input digests, four sets of compiled hashes and the historical hashes of all 52 log files and 12 shared outputs. To rerun the kernel use the [reproduction guide](../../docs/reproduction.md).
