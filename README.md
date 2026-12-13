# The Gilbert–Pollak inequality

**A mathematical proof and a Lean 4 formalization of the ordinary planar bound.** This project used extensive AI assistance. Its internal reviews and formal verification are documented below. **External mathematical peer review has not been obtained.**

[Read the paper](paper/manuscript.pdf) · [Check the independent statement](lean/GP/Problem.lean#L14) · [Follow the proof map](docs/proof-map.md) · [Reproduce the verification](docs/reproduction.md) · [中文入口](docs/README.zh-CN.md)

For a finite set $X$ of at least two distinct points in the Euclidean plane, let $M(X)$ be the length of a minimum spanning tree on exactly those points. Let $S(X)$ be the infimum of $M(Z)$ as $Z$ ranges over **all finite supersets** of $X$ in the plane. The result is

$$
 S(X)\ \geq\ \frac{\sqrt{3}}{2}\,M(X).
$$

There is no limit on the number of auxiliary points. A [separate equivalence](lean/GP/GeometricInf.lean#L96) allows connected finite families of straight segments, even when a terminal lies in the interior of a segment.

## How the proof works

A minimum spanning tree encodes a hierarchy of bottleneck distances on the original terminals. The proof expresses its length as a sum over thresholds and uses these same thresholds to define potentials for groups of terminal labels. This permits cutting a competitor at a point that is not a terminal.

If the contact inequality failed, a selected counterexample would have a balanced trivalent tree. Parallel redrawings and two uses of connectivity give at least $2m-3$ tight edges on $m$ support points. A planar count forces a triangle. Affine extension on that triangle then lets the edge and vertex estimates telescope on the original tree, contradicting the supposed violation. The number of original labels remains unrestricted.

## Choose a starting point

| To examine | Start here |
| --- | --- |
| The written argument | [22-page English article](paper/manuscript.pdf), [LaTeX and five figures](paper/README.md), [earlier Chinese draft 178](paper/history/GP-178.pdf) |
| What the kernel checks | [Mathlib-only proposition](lean/GP/Problem.lean), [main theorem](lean/GP.lean#L28), [standard graph formulation](lean/GP.lean#L58), [proof of the proposition](lean/GP.lean#L70) |
| Differences between the paper and Lean | [Source links by section](docs/proof-map.md), [formalization guide](docs/formalization-guide.md), [changes](docs/changes.md) |
| The actual dependencies | Download the offline [English](lean/Guide.en.html) or [Chinese](lean/Guide.html) proof index and open it locally. Both contain the same code and require no JavaScript. |
| What was rerun | [Verification status](docs/verification-status.md), [raw records and checksums](evidence/README.md), [three kernel passes](evidence/kernel-replay/README.md) |
| Internal reports and external review | [Review archive](audits/README.md), [review guide](docs/review-guide.md), [report a finding](https://github.com/cxd000369-a11y/gilbert-pollak-formal-proof/issues/new/choose) |

## Reproduce an identified revision

The software edition is **v1.0.0**. For its publication status, exact revision and downloadable files, see the [GitHub release record](https://github.com/cxd000369-a11y/gilbert-pollak-formal-proof/releases/tag/v1.0.0). Find the ten files in the **release notes**. Their links pin a separate download commit in this repository. GitHub’s Assets section supplies automatic source archives. A local checkout alone does not establish publication. Use the [download guide](docs/release-assets.md) and [release checklist](docs/release-checklist.md) when auditing a snapshot.

In a clean checkout on Linux, these checks use Python and GNU coreutils. They do not invoke Lean.

```bash
sha256sum --check --quiet evidence/SHA256SUMS
python3 -B scripts/check_tree.py
python3 -B scripts/check_map.py
(cd lean && python3 -B tools/recheck.py)
```

To perform a **new kernel replay**, install Lean 4.19.0 including Lake 5.0.0. The [manifest](lean/lake-manifest.json) pins mathlib to `c44e0c8ee63ca166450922a373c7409c5d26b00b`. From the repository root, in a fresh checkout, run

```bash
cd lean
python3 -B tools/fetch_pins.py
lake build
bash replay.sh all
```

Expect 20 zero exits and `OK all`. Check the actual statement, guards and axiom output in the new run directory. See [the full procedure](docs/reproduction.md) for prerequisites and the additional paper and graph checks.

The proof has 73 modules and 700 named source theorems. The ordinary theorem depends on 26,739 declarations including itself. The replay from an empty environment covers the joint closure of the three final results and, in a separate pass, all 34,149 logical declarations in the project and their dependencies. The three results use `propext`, `Classical.choice` and `Quot.sound`. Replaying with the same kernel does not establish the fidelity of the formal statement to the intended mathematics. That correspondence is an explicit [review question](docs/review-guide.md).

## Scope, credit and rights

This edition covers only the ordinary inequality. Strengthenings, equality classification and new uniqueness questions are outside its scope. The original [research agenda](research-agenda/reusable-methods.md) is a list of possible investigations and supplies no premise to the proof.

The initiator supplied the goal, made project decisions and authorized publication. AI systems participated extensively in exploration, proof derivation, formalization, review and editing. The [contribution statement](docs/contributions.md) explains the roles and the limits of the [citation metadata](CITATION.cff). This project makes no claim of academic priority or community acceptance.

No uniform reuse license has been chosen. Consult the [rights audit](docs/rights.md), [provenance](docs/provenance.md) and [source register](docs/source-register.tsv). The public packages preserve the full ordinary proof and exclude private archival locators and out-of-scope material. No Zenodo DOI is claimed. See [archiving instructions](docs/archiving.md) and [version history](CHANGELOG.md).
