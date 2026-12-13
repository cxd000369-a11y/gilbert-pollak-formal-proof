# Change log

## v2.0.0 — even terminal sets

The [release record](https://github.com/cxd000369-a11y/gilbert-pollak-formal-proof/releases/tag/v2.0.0) identifies the source commit and the associated evidence package. The parent is the unchanged [v1.0.0 revision](https://github.com/cxd000369-a11y/gilbert-pollak-formal-proof/tree/8f3a60e1f8593230953048a79756d80ef225b814).

- Added [the even inequality and its prescribed-distance version](docs/even/statement.md), with independent definitions, an explicit contact proposition, price optimization, equality, geometric counts and sharpness. The new Lean library is [GPEven](lean/GPEven.lean). The toolchain, lock and all 73 prior Lean proof modules are unchanged.
- Preserved [review draft 4.0](paper/even/frozen) and added [revision 4.1](paper/even/GP-199.pdf), [its editable sources and build instructions](paper/even/BUILD.md) and an [exact edit script](paper/even/edits.py). Proposition P requires at least four total labels. Lemma 3 now includes a zero viewing angle. The underlying inequalities and their equality conditions are unchanged.
- Added a separate [mathematical review and checks](audits/even/README.md), a [paper-to-code map](docs/even/proof-map.md), a [record of related work](docs/even/context.md) and [cross-checks for 55 theorem roots](lean/audit199/README.md). Lean4Lean remains blocked on its standard-library probe. External mathematical peer review remains outstanding.

## v1.0.0 — ordinary inequality

The [release record](https://github.com/cxd000369-a11y/gilbert-pollak-formal-proof/releases/tag/v1.0.0) is the authority for publication time and revision. The release notes link the ten [publication files](docs/release-assets.md) at a dedicated download commit. The historical Lake package version remains unchanged. No project DOI is recorded.

- Added a [22-page English exposition](paper/manuscript.pdf) and all five figure sources. Retained the [expanded Chinese text](lean/frozen/178.md), its TeX, its hash-matched PDF and the ordinary part of the frozen baseline. The [mathematical change record](docs/changes.md) explains the revisions.
- Preserved all 73 proof modules and the original toolchain, Lake configuration, dependency lock and replay logic. Separated the public input checks from the privately retained archive containers. Retained the earlier checker alongside the public one.
- Added the [statement comparison](lean/tools/PaperStatement.lean), [paper map](docs/proof-map.md), [offline indexes](lean/README.md), direct graph queries and input-control tests.
- Separated earlier [review reports](audits/README.md) and [historical engineering evidence](evidence/historical/README.md) from the [new verification records](evidence/kernel-replay/README.md). External mathematical peer review remains outstanding.
- Added [rights and attribution notes](docs/rights.md), [AI disclosure](docs/contributions.md), five issue forms, a deposit guide, byte manifests and release verification scripts. No uniform license has been selected.

## Initial repository

The [initial review-oriented tree](https://github.com/cxd000369-a11y/gilbert-pollak-formal-proof/tree/044beb1f36dc53da2dfe321ee3737590fe6259dd) introduced the scope, the reported results, the publication checklist, the review guide and [research agenda](research-agenda/reusable-methods.md). Its status was preparation only. The agenda is retained independently of the ordinary proof.
