# Verification of the ordinary Gilbert–Pollak inequality

**This is a project-internal verification record. The project has not received external mathematical peer review.** The checks described here use Lean's standard kernel. The [research reports](../audits/README.md), [historical archive](../evidence/historical/README.md) and [new runs](../evidence/kernel-replay/README.md) have different roles.

## Exact mathematical claim

Let $X$ be a finite subset of the real Euclidean plane with at least two distinct points. A spanning tree on $X$ has precisely those vertices and its length is the sum of its Euclidean edge lengths, counted once each. Write $M(X)$ for the minimum of these lengths. Then

$$
 S(X) = \inf_{\substack{Z\supseteq X \\ Z\ \mathrm{finite}}} M(Z)
 \ \ge\ \frac{\sqrt{3}}2 M(X).
$$

The inequality permits any finite number of auxiliary points. There is no assumption of general position or of attainment of the outer infimum. The first edition covers only this ordinary inequality. No claim about an improved constant on a subclass, a classification of equality or uniqueness of minimizers is part of the result.

The [main theorem](../lean/GP.lean#L28), shown with qualified names, is

```lean
GP.gilbert_pollak (X : Finset (EuclideanSpace ℝ (Fin 2))) (hX : 2 ≤ X.card) :
    GP.S X ≥ (Real.sqrt 3 / 2) * GP.M X
```

The independent proposition [OrdinaryGilbertPollak](../lean/GP/Problem.lean#L14) imports only mathlib files. It explicitly requires a minimum over undirected trees for every finite superset, nonempty and bounded-below candidate costs, and the inequality. [GP.gilbert_pollak_library](../lean/GP.lean#L70) proves that proposition. [GP.gilbert_pollak_standard](../lean/GP.lean#L58) is a further formulation in terms of undirected trees. [GP.S_eq_geometric_inf](../lean/GP/GeometricInf.lean#L96) identifies the infimum for connected finite unions of straight segments, charged by index.

A separate check, [PaperAudit.sameCost](../lean/tools/PaperStatement.lean), compares the infimum over *all* tree costs on finite supersets with the infimum over their minima. The comparison uses no Gilbert–Pollak bound. The [printed results](../lean/evidence/crosscheck/paper.log) include the resulting theorem for the first formulation. This file is not imported into the proof.

## Tested environment and inputs

| Component | Observed value |
| --- | --- |
| Toolchain | Lean 4.19.0, revision `6caaee842e9495688c1567e78c0e68dbb96942aa`, Lake 5.0.0 |
| mathlib | `c44e0c8ee63ca166450922a373c7409c5d26b00b` |
| Dependencies | [Nine locked Git revisions](dependency-licenses.md). See the [actual clean-tree check](../lean/evidence/logs/clean-lock.log). |
| Library sources | 73 modules, unchanged from the original delivery. The independent specification is among them. |
| Named source theorems | 674 public, 26 private, 700 total. The private probes are grouped into nine batches. |
| Logical graph | 3,603 modules including upstream imports. The graph contains 34,149 declarations, of which 1,465 are local, and 718,079 direct dependency edges. |

The original [examined sources](../evidence/historical/source-99.sha256) and the [public input verifier](../lean/audit/check_lock.py) are documented in [provenance](provenance.md). The checker found no `sorry`, `admit` or project-defined unproved axiom in the proof libraries. It also checks for several other shortcuts. A text scan alone is insufficient. The dependency, axiom and kernel checks below address the actual terms.

## What was rerun?

On 13 December 2026 the release preparation repeated `lake build` and `bash replay.sh all` in separate trees. Both new runs contain a second build from clean project sources using only their own upstream package tree. Each initial source build used separately obtained Git dependencies. Optional cache requests failed and are [documented separately](../evidence/build-logs/README.md).

| Input | Build | Full replay and additional evidence |
| --- | --- | --- |
| Historical engineering delivery | [Original record](../evidence/historical/GP-Ordinary-audit.md) | [Original 20 steps](../evidence/historical/lean/logs/status.tsv). Preserved from the archive. |
| Complete original handoff | [New source build](../evidence/build-logs/handoff-build.log) | [20/20 zero exits](../evidence/kernel-replay/handoff/logs/status.tsv), [empty-environment replay](../evidence/kernel-replay/handoff/logs/clean-everything.log). |
| Recovered ZIP | [Fresh unpacked build](../evidence/build-logs/unpacked/logs/status.tsv) | Six-step build mode, offline audit and [73 matching compiled digests](../evidence/build-logs/unpacked/compare.log). |
| Public proof tree | [New source build](../evidence/build-logs/public-build.log) | [20/20 zero exits](../lean/evidence/logs/status.tsv), [public driver](../lean/evidence/driver.log), [extra checks](../evidence/build-logs/public-extras.log). |

The public and historical trees share the same proof terms. No project's compiled outputs were copied into either clean project build. See the [73 local binary comparisons](../evidence/kernel-replay/compiled-matches.tsv) and [12 logical output comparisons](../evidence/kernel-replay/logical-matches.tsv). Raw log paths and clocks identify the separate runs.

## Replayed declarations and foundations

| Root | Inclusive dependencies | Local | Axioms |
| --- | ---: | ---: | --- |
| `GP.gilbert_pollak` | 26,739 | 1,110 | `propext`, `Classical.choice`, `Quot.sound` |
| `GP.gilbert_pollak_standard` | 27,521 | 1,139 | Same three |
| `GP.gilbert_pollak_library` | 27,530 | 1,148 | Same three |

These sets overlap. The [first pass](../lean/evidence/logs/clean-project.log) submits 1,465 local logical names above the upstream base. The [second pass](../lean/evidence/logs/clean-closure.log) replays the **union** of the three closures, 27,533 names. The [third pass](../lean/evidence/logs/clean-everything.log) covers all 34,149 logical names. The last two passes each start with zero imports and zero declarations. Trust level is zero throughout. The [graph traversal](../lean/evidence/logs/verify.log) checks 13 sets of reachability flags and the three replay lists.

Of the 700 named source theorems, 686 use the three stated axioms and 14 use only `propext` and `Quot.sound`. The [per-theorem table](../lean/evidence/tables/axioms.tsv) includes private declarations. Read the [type and definition printout](../lean/evidence/logs/clean-statement.log), [guard examples](../lean/evidence/logs/clean-guard.log) and [foundation printout](../lean/evidence/crosscheck/foundations.log) before interpreting the counts.

## What remains open to review

The initial repository [status note](https://github.com/cxd000369-a11y/gilbert-pollak-formal-proof/blob/044beb1f36dc53da2dfe321ee3737590fe6259dd/docs/verification-status.md) summarized the project report before this reproduction. This record supersedes it. The [comparison guide](formalization-guide.md) documents differences between the prose proof and the formal route, including the planar count. A kernel check validates a formal proposition relative to its definitions and foundations. Its fidelity to the intended mathematics, the correctness of the exposition and the trust placed in the implementation still require judgment. [Independent checks and precise objections](review-guide.md) are welcome.
