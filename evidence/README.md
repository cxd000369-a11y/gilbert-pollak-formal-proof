# Evidence directory

| To inspect | Open |
| --- | --- |
| Exactly which public files to expect | [Repository checksums](SHA256SUMS) and [Lean checksums](../lean/SHA256SUMS). Each excludes itself. The repository manifest includes the Lean one. |
| How the research records were frozen | [Source register](../docs/source-register.tsv) and [provenance](../docs/provenance.md). |
| Earlier evidence and original hashes | [Historical archive](historical/README.md). Separate from the release runs. |
| Setup and initial builds | [Build logs](build-logs/README.md). Includes the two optional cache failures and the check of the unpacked original ZIP. |
| Both new full replays and comparisons | [Kernel records](kernel-replay/README.md) and [public driver](../lean/evidence/driver.log). |
| Statement, guard checks and permitted axioms | [Statement](../lean/evidence/logs/clean-statement.log), [guards](../lean/evidence/logs/clean-guard.log), [700 named theorems](../lean/evidence/tables/axioms.tsv) and [foundations](../lean/evidence/crosscheck/foundations.log). |
| Direct dependencies, including library declarations | [Direct edges](../lean/evidence/tables/direct.tsv), [closure flags](../lean/evidence/tables/constants.tsv), [graph verification](../lean/evidence/logs/verify.log). Large TSV files are easiest to inspect locally. |
| Article and Lean | [Source map](../docs/proof-map.md), [article statement check](../lean/evidence/crosscheck/paper.log) and [PDF build](build-logs/manuscript.log). |

## Offline checks

From a clean copy at the repository root, run

```bash
sha256sum --check --quiet evidence/SHA256SUMS
python3 -B scripts/check_tree.py
python3 -B scripts/check_map.py
(cd lean && python3 -B tools/recheck.py)
```

The first three commands verify the recorded bytes, the source register and its public counterparts, the sequence of checks, replay counts, root axiom lists and linked declarations. For the four metadata-only records they check the register and its links. They cannot authenticate a missing original. The last command recomputes the graph checks in a temporary directory using the original Python checker. The [full instructions](../docs/reproduction.md) also cover compilation and kernel replay.

The same kernel, pinned libraries and computer environment are part of the trust boundary. A successful replay checks the formal content. The mathematical relevance of the definitions and the written proof remain open to [independent scrutiny](../docs/review-guide.md).
