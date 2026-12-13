# The Gilbert–Pollak Inequality

[Open the English manuscript](manuscript.pdf) · [TeX source](main.tex) · [Original expanded Chinese draft](history/GP-178.pdf) · [Proof map](../docs/proof-map.md)

This manuscript addresses the ordinary planar inequality for every finite terminal set of size at least two. Sections 1–10 give the mathematical argument. Section 11 compares it to the Lean development, including the alternative planar counting proof. Section 12 describes the verification boundary and the roles of AI and the initiator.

The [eight references in BibTeX format](references.bib) are provided for readers' bibliographies. The paper itself uses the inline entries in [sections/references.tex](sections/references.tex). Their identifiers refer to the cited literature. For this project see [citation guidance](../docs/contributions.md).

**Review status.** Separate project-internal AI reviews examined earlier Chinese drafts. No external mathematical peer review is recorded. This English edition has its own exposition and numbering. The older reports do not purport to review it.

The standalone paper ZIP contains this directory. The links to sibling directories refer to the [complete project](https://github.com/cxd000369-a11y/gilbert-pollak-formal-proof/tree/v1.0.0). No uniform reuse license has been selected. See the [rights record](https://github.com/cxd000369-a11y/gilbert-pollak-formal-proof/blob/v1.0.0/docs/rights.md) and [font notices](https://github.com/cxd000369-a11y/gilbert-pollak-formal-proof/tree/v1.0.0/docs/notices).

## Build

Use Python 3.10 or newer, XeLaTeX, xdvipdfmx and the packages listed in [main.tex](main.tex). On Linux the tested font families are TeX Gyre Pagella, Pagella Math, Heros, Latin Modern Mono and DejaVu Sans Mono. The figures are drawn by TikZ. No network requests, shell escape, external drawings or BibTeX run are required to compile.

From the repository root, run

```bash
cd paper
python3 build.py --compare
```

This compiles in a temporary directory, checks for errors and compares the PDF bytes without overwriting the supplied file. Use `python3 build.py` to replace the local PDF with a freshly built copy. For ordinary reading, two XeLaTeX passes on `main.tex` also work. The plain command produces `main.pdf` and does not set the deterministic trailer ID.

The script sets a source-derived trailer ID and a fixed typesetting time of 13 December 2026 at midnight in Hong Kong. The PDF timestamp is not evidence of a publication date. Two clean builds matched on the recorded [TeX environment](../evidence/build-logs/manuscript.log). Font or TeX revisions can change bytes even with the same source. Compare the distributed file with the [repository checksums](../evidence/SHA256SUMS) before diagnosing a local typesetting difference.

### Rebuild both editions

With the additional Chinese typesetting packages and Noto CJK fonts in [the 178 build note](history/BUILD.md), run `python3 -B verify.py` from `paper/`. It checks the English file, verifies the original TeX, PDF and example digests for 178, replays the example and compiles the earlier Chinese article twice in a separate temporary directory. See [the paired rebuild log](../evidence/build-logs/pair-build.log). No supplied file is overwritten.

## Reading order

| Pages | Content | Source |
| --- | --- | --- |
| 1–2 | Problem, terminal trees, geometric networks | [Introduction and definitions](sections/introduction.tex) |
| 3–4 | Threshold partitions, charge rules, contact inequality | [Potentials](sections/potentials.tex) |
| 5–6 | Two-step obstruction, edge interpolation, general chords | [Chords](sections/chords.tex) |
| 7–9 | Compactness, comparison, cuts, balance and avoidance | [Extrema](sections/extrema.tex) |
| 10–13 | Parallel redrawing, the preserved class and two uses of connectivity | [Motion](sections/motion.tex) |
| 14–16 | Common face, counting with bridges, triangular support | [Planarity](sections/plane.tex) |
| 17 | Affine extension, tree sum and the infimum | [Conclusion](sections/conclusion.tex) |
| 18–20 | Independent graph statement and formal alternatives | [Lean](sections/formal.tex) |
| 21–22 | Verification, contributions, references | [Reproducibility and bibliography](sections/references.tex) |

The five figures show [thresholds](figures/thresholds.tex), [parallel chords](figures/chord.tex), [complementary groups at a cut](figures/cut.tex), [sliding speed](figures/slide.tex) and [edge-side multiplicity](figures/bridge.tex). They illustrate the arguments and carry no numerical proof obligations.

## Earlier material

- [Draft 135, ordinary excerpts](../lean/frozen/135-ordinary.md) preserves the original line numbers for review. Only the selected lines are present.
- [Draft 178, original text](../lean/frozen/178.md), [TeX](history/GP-178.tex) and [PDF](history/GP-178.pdf) record the expanded ordinary proof. The PDF here was recompiled and matched the original delivery digest. Its historical status sentence predates the full verification and is left intact.
- [Changes](history/CHANGES.md), [paper dependencies](history/DEPENDENCIES.md) and [historical build notes](history/BUILD.md) describe that earlier edition. Filenames and relative paths in these historical notes refer to the original private package. This directory includes the ordinary-scope materials. It omits the mixed-scope archive and private locators.
- The [edition log](../docs/changes.md) records mathematical and presentational differences. The [rights audit](../docs/rights.md) covers the embedded typefaces.

### Recheck the earlier examples

The progress note for 178 contains an [example program](history/check_examples.py) and its [expected output](history/examples.json). Run the following from `paper/`.

```bash
python3 -I -S history/check_examples.py | cmp - history/examples.json
```

This checks a polynomial identity on a rational grid, counts directed edge sides in two plane drawings and checks the telescoping signs on a small rooted tree. These illustrate particular calculations. The general proof is in the manuscript and Lean modules.
