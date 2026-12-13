# Review guide

Thank you for examining this project. The goal is to make it easy to challenge the mathematics, the formal statement, and the correspondence between them.

## Scope of the first release

The target is the ordinary planar Gilbert–Pollak inequality for every finite set of at least two distinct points in the Euclidean plane:

\[
S(X) \geq \frac{\sqrt{3}}{2} M(X).
\]

The even-cardinality strengthening and equality-case classification are not part of this claim.

## Suggested review order

1. Read the independent formal statement in `GP/Problem.lean` and compare it with the informal definition of the Steiner network infimum.
2. Read the proof map and the exact Lean theorem statement.
3. Inspect the reduction from an arbitrary strict counterexample to the triangular support configuration.
4. Pay particular attention to the extremal selection, admissible parallel motions, connectivity after motion, rank/edge count, and planar face-counting arguments.
5. Check the final tree-summation inequality and its connection to the original finite-terminal problem.
6. Reproduce the clean Lean build and kernel replay using the pinned toolchain and dependency manifest.

## What feedback is most useful?

- A concrete counterexample to a stated lemma, with all hypotheses checked.
- A missing hypothesis or invalid inference, identified at the earliest failing step.
- A mismatch between the informal theorem and the formal statement.
- A reproducibility failure with exact command, environment, and log.
- A relevant prior result or reference that changes the novelty or attribution discussion.

Please distinguish a mathematical objection from a formalization or packaging issue. A successful Lean build verifies the formal proposition under its stated definitions and axioms; it does not by itself establish that the definitions faithfully encode the intended informal problem.

## Current status

The repository is under preparation. The project reports internal AI-assisted paper reviews and a complete Lean kernel-checked formalization. External mathematical peer review has not yet been obtained. The source archive, manuscript, audit reports, and raw evidence are being assembled; until those are present, please treat this repository as an announcement of the project and its verification report, not as a complete reproducibility release.
