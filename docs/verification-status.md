# Verification status — ordinary Gilbert–Pollak inequality

Date of the project report: 2026-12-13.

## Formal statement

The project reports the theorem

\[
S(X) \geq \frac{\sqrt{3}}{2}M(X)
\]

for every finite subset \(X\) of the real Euclidean plane with at least two distinct points.

The Lean entry point is:

\`\`\`lean
GP.gilbert_pollak
  (X : Finset (EuclideanSpace ℝ (Fin 2)))
  (hX : 2 ≤ X.card) :
  GP.S X ≥ (Real.sqrt 3 / 2) * GP.M X
\`\`\`

The formal project also records an independent statement, `OrdinaryGilbertPollak`, spelling out finite graph trees, unordered-edge lengths, attainment of the finite-set MST minimum, and the infimum over finite supersets. The report states that the geometric finite-network formulation is connected to this formulation by a proved equivalence.

## Reported environment and checks

- Lean 4.19.0
- Lake 5.0.0
- mathlib commit: `c44e0c8ee63ca166450922a373c7409c5d26b00b`
- 73 local Lean modules
- 674 public and 26 private named declarations checked by the audit scripts
- Main theorem dependency closure: 26,739 declarations (inclusive)
- Empty-environment kernel replay: 34,149 declarations across the full logical project; the three public theorem closures were replayed separately.
- Reported allowed axioms for the public theorem statements: `propext`, `Classical.choice`, `Quot.sound`.
- The report states there are no project-defined unproved axioms, `sorry`, or `admit` in the delivered proof.
- Main build, clean build, and build from the delivered archive reportedly exited successfully; replay script reported all 20 steps successful.

These figures are transcribed from the project's verification report. They are not independently reproduced by the GitHub repository at this stage. The exact Lean source archive, dependency lock, scripts, raw logs, and SHA-256 manifest must be uploaded before this repository can claim to be independently reproducible.

## Paper-review status

The project records multiple AI-assisted internal paper reviews, including a separate review of the core reduction. These reviews are useful evidence but are not external mathematical peer review and may share model or methodological blind spots.

## Scope exclusions

The formalized result is the ordinary inequality only. The even-cardinality strengthening and equality-case classification are not included in this theorem and remain separate research.

## Trust and interpretation

Lean kernel checking validates the formal proposition from its stated definitions and dependencies. It does not by itself establish that a formalization faithfully captures an intended informal theorem; that correspondence must be assessed from the definitions and equivalence theorems. Nor does an internal AI review substitute for external expert review.
