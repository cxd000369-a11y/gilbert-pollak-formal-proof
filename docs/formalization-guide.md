# Formalization guide

## Four entry points

Start with [GP/Problem.lean](../lean/GP/Problem.lean). It imports the Euclidean-space and graph libraries and has no import from this proof. Then open [GP.lean](../lean/GP.lean).

| Declaration | What the reader should verify |
| --- | --- |
| [`OrdinaryGilbertPollak`](../lean/GP/Problem.lean#L14) | A proposition. It quantifies over finite subsets of `EuclideanSpace ℝ (Fin 2)` with cardinality at least two. The minimum is required to exist on every finite superset. |
| [`GP.gilbert_pollak`](../lean/GP.lean#L28) | The short theorem using the definitions `GP.S` and `GP.M`. |
| [`GP.gilbert_pollak_standard`](../lean/GP.lean#L58) | A check using mathlib undirected trees and a distance sum, avoiding the project's custom tree predicate in the statement. |
| [`GP.gilbert_pollak_library`](../lean/GP.lean#L70) | A proof of the entire independently written proposition. Read the definitional unfolding after `change` and the equality of the cost sets. |

The word “independent” describes the specification and the separate verification runs. The three proofs share mathematical dependencies. The library theorem invokes the ordinary theorem after identifying the two formulations.

## Definitions before values

- The subtype `↥Y` has precisely the points of `Y` as vertices. The graph must be a `SimpleGraph.IsTree`. The sum is over `G.edgeFinset`. The lift from unordered pairs uses symmetry of distance.
- [Standard.lean](../lean/GP/Standard.lean) converts a directed representation to a simple tree and back. `Standard.lengths_eq` compares the entire sets of lengths. `Standard.M_isLeast` gives attainment. [MSTMinimum.lean](../lean/GP/MSTMinimum.lean) defines `candidates` and takes `sInf`. Nonemptiness and lower boundedness rule out reliance on a default infimum.
- [GeometricInf.lean](../lean/GP/GeometricInf.lean) quantifies over finite families of segments with connected union. The sum counts a repeated segment once for each index. A terminal may lie inside a rod. The equivalence does not assume existence of a shortest Steiner network.
- [Guard.lean](../lean/audit/Guard.lean) checks the literal type, positivity, the two-point formula and a unit witness. [PaperStatement.lean](../lean/tools/PaperStatement.lean) separately compares unrestricted tree costs against the infimum of minima using `SimpleGraph`. Neither file is imported by a proof module.

## How the argument reaches the main statement

The modules in [GP135](../lean/GP135) prove statements about triangle data and rooted trees. They can be read as a conditional interface. [Fees.lean](../lean/GP/Fees.lean) supplies the actual potential, [Chord.lean](../lean/GP/Chord.lean) supplies the geometric estimate, and [Network.lean](../lean/GP/Network.lean) constructs the configuration where they apply. [Real.lean](../lean/GP/Real.lean) turns any suitable tree into a trial with the original labels. [GP.lean](../lean/GP.lean) applies the bound to each finite superset separately.

The [linked proof map](proof-map.md) follows the argument stage by stage. To see the seven earlier files reused verbatim and the other published input digests, read [source-pins.md](../lean/frozen/source-pins.md). The Lake package name `gp135` and version field `0.1.0` are retained to preserve the historical project. The repository's release version is separate.

## Reading the evidence

The [English guide](../lean/Guide.en.html) and [original Chinese guide](../lean/Guide.html) are searchable offline documents. Open one locally after downloading the project. They use the same code blocks and links. No JavaScript or network access is required. The [source index](../lean/evidence/index.tsv) links names to line numbers. To inspect a path from the ordinary theorem, run this from `lean/`.

```bash
python3 -B tools/trace.py --list GP.Trial.Ready.connected
python3 -B tools/trace.py --root GP.gilbert_pollak_library GP.Standard.lengths_eq
# Look up the first path and list the direct dependencies of the main theorem.
awk -F '\t' '$1 == "GP.gilbert_pollak" && $2 == "GP.Trial.Ready.connected" {print $3}' \
  evidence/tables/routes.tsv
awk -F '\t' '$1 == "GP.gilbert_pollak" {print $2}' evidence/tables/direct.tsv
```

The first query finds a seven-edge path through `GP.Trial.TopD.edge_lemma`. The second finds a two-edge path through `GP.Standard.M_isLeast`. Repeating the second with the default root finds no path. The short theorem does not use that conversion. The [query tool](../lean/tools/trace.py) traverses all edges, including nonlocal declarations. It returns 1 for a known but unreachable target and reports an unknown name separately. Pass `--tables runs/all.XXXXXXXX/tables` for your own completed run.

Each row in [constants.tsv](../lean/evidence/tables/constants.tsv) has a source module, kernel name, declaration kind, local flag and thirteen reachability columns. The root counts include the root. The sets overlap. [Axioms by theorem](../lean/evidence/tables/axioms.tsv) uses the original kernel name and a flag for reachability from the ordinary theorem. Private checks issue temporary `#check` and `#print axioms` commands via standard input. The `_stdin` names in that diagnostic log differ from the actual module names.

## Trust boundary

1. [check_lock.py](../lean/audit/check_lock.py) checks source inputs, toolchain revision, package remotes and clean worktrees. Its lexical scan is a diagnostic. The mathematical evidence comes from elaboration, kernel checks, inspected definitions and axiom traversal.
2. [Replay.lean](../lean/audit/Replay.lean) reads the compiled declarations. In `project` mode it imports only the upstream base and reconstructs the local logical declarations. In `closure` and `everything` modes it checks that the new environment has no modules or declarations before submitting the selected dependencies. It uses `Kernel.Environment.addDeclCore` and compares reconstructed terms.
3. [Dependencies.lean](../lean/audit/Dependencies.lean) exports direct dependencies and Lean's root-membership flags. [verify.py](../lean/audit/verify.py) traverses the direct edges again, matches the three replay lists and checks the reachability of the axioms in reverse. The compiler-only entries are listed separately and excluded from the logical set.
4. The allowed axioms are `propext`, `Classical.choice` and `Quot.sound`. See [the actual foundations printout](../lean/evidence/crosscheck/foundations.log). Replay uses the same Lean kernel. The compiler, runtime, checking programs, hardware and provenance of installed tools remain part of the practical trust assumptions.

See [reproduction](reproduction.md) for exact commands and [verification status](verification-status.md) for the distinction between historical reports and fresh measurements.
