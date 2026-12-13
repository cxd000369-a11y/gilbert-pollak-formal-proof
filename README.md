# Gilbert–Pollak inequality: proof and Lean formalization

**Status: publication preparation; external mathematical peer review has not yet been obtained.**

This repository is being prepared to archive a proof project for the ordinary Gilbert–Pollak inequality in the Euclidean plane.

The target statement is

\[
S(X) \geq \frac{\sqrt{3}}{2} M(X),
\]

for every finite set \(X\subset\mathbb{R}^2\) with at least two distinct points, where \(M(X)\) is the Euclidean minimum-spanning-tree length and \(S(X)\) is the infimum of the lengths of finite straight-line networks connecting \(X\) (equivalently, the formulation documented in the accompanying Lean project).

## Verification status

The project archive records:

- a written proof and expanded proof manuscript;
- project-internal independent AI-assisted paper reviews;
- a Lean 4.19.0 formalization of the stated inequality;
- clean-build and kernel-replay logs, with the declared dependencies and axioms.

These are project-reported verification results, not external peer review. Users should inspect the formal statement, definitions, source, dependency lock, scripts, and raw logs before relying on the result. The repository will be marked as a frozen v1.0 release only after the source package, manuscript, provenance, licensing, and reproducibility materials have been audited and uploaded.

## Planned contents

- `paper/`: manuscript source and PDF.
- `lean/`: complete Lean project and reproducibility instructions.
- `audits/`: project-internal review reports and scope statements.
- `docs/`: proof map, Lean-to-paper correspondence, change log.
- `evidence/`: checksums and raw build / kernel replay records.

## AI assistance and contributions

This project was developed with substantial assistance from AI systems, including mathematical exploration, proof drafting, formalization, and audit support. The project initiator supplied the research goal, made project decisions, and authorized publication preparation. A detailed contribution statement will accompany the frozen release. No claim is made here that an AI system has an independently recognized academic author status.

## Scope exclusions

The current release target covers only the ordinary Gilbert–Pollak inequality. The even-terminal strengthening and equality-case classification are separate ongoing research and are not part of this frozen release.

## Reproducibility

The formalization report identifies Lean 4.19.0 and mathlib commit `c44e0c8ee63ca166450922a373c7409c5d26b00b`. Exact commands and checksums will be published with the complete source archive. Do not infer a successful local reproduction from the summary alone.

## Current status

This repository has just been initialized. The proof source, manuscript, formalization archive, audit reports, and evidence files are not yet uploaded. No version tag or DOI has been issued.
