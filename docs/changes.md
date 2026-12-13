# Mathematical and editorial change record

The claim throughout this edition is the planar inequality for every finite set with at least two distinct points. The constant is $\sqrt{3}/2$. The quantity $S$ is the infimum of the minimum spanning tree lengths over **all** finite supersets in the real Euclidean plane. No existence assumption for a shortest Steiner network has been added.

## Draft 135 to draft 178

The [historical eight-item crosswalk](../paper/history/CHANGES.md) and the [paper dependency record](../paper/history/DEPENDENCIES.md) give line and formula references. Key expansions include the closed endpoint charts, single-leaf variation, stability of the primary objective after two-sided motion, the two separate uses of connectivity, the common face, side multiplicities and the final remainder identity. The calibration of each charge uses the full label set even after the support is reduced. The public [135 extract](../lean/frozen/135-ordinary.md) preserves line numbers and omits material outside the ordinary argument. Within the selected ranges it omits the last sentence of lines 61 and 204 and the first sentence of line 173. The hypotheses and inferences for the ordinary bound remain unchanged. The full [178 text](../lean/frozen/178.md) is byte-identical to the expanded review source.

## Draft 178 to the English article

| Location | Editorial or mathematical treatment |
| --- | --- |
| §§1–2 | State both infima explicitly. Lemma 2.1 supplies the two directions for indexed segment networks, including overlaps, interior terminals, repeated segments and a singleton. Abstract incidence is kept distinct from coincident coordinates. |
| §§3–4 | Separate the bottleneck identity from the general positive ultrametric. Define the last level, tied levels and the zero tail. Write $n,m,k$ separately for labels, support points and groups. |
| §5 | Expand the two-step obstruction, the mixed-charge bound and the nonnegative square identity. The parameter-line proof includes a degenerate affine constraint, parallel edges and coincidence. |
| §6 | State the comparison class before compactness. Impose closed norm bounds after translation, keep both endpoints of designated edges in the charts and normalize again only after selection. Count the remote groups after each cut and the positive arms after contraction. |
| §§7–8 | Give the leaf-rooted reconstruction of the internal velocities. Differentiate the unconstrained single-leaf variation separately. Deduce preservation of the global optimum from two signs of time. Apply connectivity to the displaced configuration. The sliding velocity in (16) is a length per time. |
| §9 | Count sides including repeated visits at a cut vertex. Include a proof of the form of Euler's count used. Obtain three boundary supports and zero missing hull edges before excluding interior supports by the longest side. |
| §10 | Sum the edge and vertex remainders on the actual rooted tree, retaining all original labels. Explicitly pass the bound through the infimum. |
| §§11–12 | Add the precise independent graph formulation, a comparison of the formal alternatives and a derivation of the circulation measurement bound. Include checking commands, trust assumptions, AI roles and review status. |
| Figures and literature | Draw five explanatory figures in TikZ. Add the collinear threshold example and the parallel-chord parameter example. Retain the six background references from draft 178 and cite the Lean and mathlib papers. No prior lower bound or external computation is an assumption of the proof. |

The main formulas of 178 are renumbered. For example, the contact inequality (3) becomes (6), the chord estimate (5) becomes (9), the compatibility equation (7) becomes (12), the sliding projection (8) becomes (14), the edge bound (11) becomes (18) and the remainder identity (14) becomes (21). The mathematical routes are documented separately so that the scope of a successful kernel check is clear.

## Paper to Lean

- The paper normalizes with zero rods. Lean first bounds the size of a compressed comparison and then minimizes the node count after the three scores. It proves that arbitrarily large valid trials are covered. A preliminary extra objective from the exploratory checkpoints is absent from the delivered proof.
- Squared-distance estimates and a linear image calculation replace some derivative and reconstruction arguments. The code expresses sliding speeds by the parameter on the unit interval.
- Lean uses ray sums on circulations, tracks the two sides of an edge and considers one missing hull edge at a time. It separately reaches the three-support conclusion by a diameter argument. It does not invoke the text's particular Euler proof.
- The main term uses finite threshold sums. Integral identities, the segment-network equivalence, the original tight-edge characterization and the standard graph formulations can be audited separately.

See the [original formalization change record](../lean/docs/CHANGES.md), the [six-stage history](../lean/docs/CHECKPOINTS.md) and the [linked map](proof-map.md).

## Original engineering archive to the public tree

All 73 Lean library modules, five audit Lean files, `tools/Foundations.lean`, the lock, toolchain, `lakefile.toml` and `replay.sh` retain their original bytes. The original three frozen inputs were verified before deriving the public edition. Only the private-input part of [check_lock.py](../lean/audit/check_lock.py) changes in the proof audit. Compare the [original](../lean/tools/historical/check_lock.py). Its lock, actual Git tree, source-token and import checks are retained. The public input section checks 88 file digests plus seven earlier digests. It does not claim to re-read privately retained documents during a public build.

The earlier README is retained as [historical documentation](../lean/docs/ORIGINAL-README.md). The current README explains the public paths. Additional tooling prepares pinned shallow clones, checks authenticated originals, repeats the export and tests a second interpretation of the infimum. The [supplementary Lean check](../lean/tools/PaperStatement.lean) is downstream of the proof libraries and outside their theorem counts. No theorem or proof term was edited for publication.

All source changes after a version has been distributed should be recorded in the [changelog](../CHANGELOG.md), with new evidence if the proof or checking logic changes.
