# Research agenda: extracting reusable methods from the GP proof

This document is a research agenda, not a claim that the listed techniques are new or universally applicable. Each item must be compared with the literature and stated with its exact hypotheses before any novelty or generality claim is made.

## 1. Threshold decompositions of finite ultrametrics

**Observed role in this project:** encode the MST length through the hierarchy of threshold components, with tied edge lengths handled together.

**Questions to investigate**
- Which finite metric or tree structures admit an analogous layer integral or finite-sum identity?
- Can the decomposition be stated independently of Euclidean geometry?
- What is the sharp identity when edge weights have ties or zero values?

**Deliverable:** a standalone lemma with hypotheses, proof, examples, and counterexamples to over-broad variants.

## 2. Potentials derived from hierarchical cluster charges

**Observed role:** construct vertex/group potentials whose singleton, complement, disjoint-union, and edge-difference rules feed the geometric inequalities.

**Questions**
- Which abstract charge functions generate the same potential rules?
- Are the fee axioms sufficient, or is the particular ultrametric construction essential?
- Can one characterize all admissible potentials by linear inequalities?

**Deliverable:** an axiomatic potential package, with a minimal axiom set and examples showing independence where possible.

## 3. Multi-stage extremal selection on variable-size finite objects

**Observed role:** choose a counterexample through successive extrema while preserving competition against arbitrary finite trials.

**Questions**
- Which compactness and reduction assumptions are actually necessary?
- Can the argument be generalized to other finite networks or combinatorial-geometric optimization problems?
- What fails if the size reduction, closedness, or final tie-breaker is removed?

**Deliverable:** a general extremal-selection theorem and a catalogue of failure modes.

## 4. Parallel redrawing and compatibility constraints

**Observed role:** infinitesimal coordinated motion converts geometric optimality into equal-slope constraints and a graph connectivity/edge-count conclusion.

**Questions**
- What is the exact linear-algebraic statement behind the redrawing argument?
- Can it be formulated as a rigidity or matroid-rank lemma?
- Which hypotheses guarantee that both positive and negative small motions remain admissible?

**Deliverable:** a coordinate-free lemma, plus explicit counterexamples when admissibility or rank hypotheses fail.

## 5. Connectivity and rank bounds for planar support graphs

**Observed role:** use connectivity after admissible perturbations and combine rank constraints with planar counting.

**Questions**
- Which parts are genuinely planar, and which hold for graphs embedded on other surfaces?
- Can the rank argument be expressed through graphic matroids or rigidity matroids?
- What is the sharp edge bound under the exact motion constraints?

**Deliverable:** a theorem separating graph-theoretic, geometric, and topological assumptions.

## 6. Summing local nonnegative remainders over trees

**Observed role:** extend boundary potentials and sum edge/branch inequalities to obtain a global lower bound.

**Questions**
- Can the telescoping identity be abstracted to rooted trees or hypergraphs?
- Which local remainder conditions are sufficient for a global inequality?
- Can the method yield stability estimates, not just the sharp inequality?

**Deliverable:** a reusable Lean library of tree-summation lemmas, independent of the GP-specific geometry.

## Research discipline

For every proposed generalization:
1. state definitions and quantifiers precisely;
2. prove the claim independently of the GP theorem where possible;
3. record exact Lean declaration names and dependencies;
4. search the literature before claiming novelty;
5. test boundary cases and construct counterexamples to weakened hypotheses;
6. keep conjectures and unreviewed extensions separate from the frozen ordinary-GP release.
