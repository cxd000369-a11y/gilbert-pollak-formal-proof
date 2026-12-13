# Provenance, distribution and licensing

**No repository-wide reuse license has been selected.** The project initiator authorized the public dissemination of this ordinary-inequality project in this repository. That authorization does not specify an open-source or open-content grant. There is deliberately no root `LICENSE`. The reuse terms for project material remain pending. This page records the scope of the source and rights audit, without assigning ownership or changing any third-party terms.

## Distribution decisions

| Material | Source | Public treatment |
| --- | --- | --- |
| English article, figures and editorial notes | Prepared for this edition from the ordinary argument in drafts 135 and 178. Figures are compiled locally from TikZ code. | Paper, source and the change record are included. No personal authorship or blanket reuse terms have been assigned. |
| Draft 135 | Frozen project source with additional sections outside this release. | The [ordinary extract](../lean/frozen/135-ordinary.md) preserves 167 complete lines and the ordinary parts of three more at their original line numbers. The broader source remains private. |
| Draft 178 | Expanded ordinary-only review draft. | The original text and TeX are included. The rebuilt PDF has the original digest. The older status language is preserved and dated. Internal links in the change notes are removed. |
| Lean libraries and project tooling | The 99-file handoff, its matching engineering archive, and seven reused files verified against the earlier handoff. | All 73 proof modules, all audit Lean sources, the original build configuration, verification logic and recorded evidence are supplied. The [adaptation](changes.md) limits public inputs to the authorized scope. |
| Internal reports | Two reports from one review conversation, a separate core audit and an additional reassessment. | Full substantive text with editorial notices and redacted private references. See [review records](../audits/README.md). They do not confer external review status. |
| Historical delivery | Original ZIPs, handoffs, digest lists and verification records. | The original full containers combine private references, older work or material outside the ordinary result. They have been preserved separately. The public tree includes the technical records, exact hashes, [original command logs](../evidence/historical/lean/logs/status.tsv) and a [means of checking private copies](../lean/tools/verify_origins.py). |
| External papers | Bibliographic sources cited by the mathematical text. | Citations and stable links only. No external article PDFs, artwork, reviewers' correspondence or journal branding are included. |
| Lean, Lake, mathlib and other packages | Official toolchain and nine pinned upstream Git repositories. | External dependencies. The lock and build records identify revisions. No upstream source distributions, compiled library trees or caches are bundled. |
| Fonts | Subsets embedded in the two PDFs by XeLaTeX and xdvipdfmx. | The [font notices](notices/README.md) identify TeX Gyre, Latin Modern, DejaVu and Noto CJK and retain their respective terms. |

The [source inventory](provenance.md) identifies exact versions and digests. Historical audit files can contain original command paths, declaration names and references to archived files. The distribution excludes private page, conversation and attachment identifiers. The [repository checksums](../evidence/SHA256SUMS) apply to the public files.

## Third-party dependencies

The default upstream licenses were read at the revisions in the actual lock. The [revision-by-revision register](dependency-licenses.md) includes license digests and links. Lean and Lake carry Apache-2.0 and distribution-specific component notices. Eight of the nine dependency repositories use Apache-2.0 at their root. The Lean CLI package (`Cli`) uses MIT. Importing a library does not grant permission to relicense it. Printed definitions and signatures in verification logs identify the upstream objects being checked.

## Before a separate grant or deposit

Establish which rights holders may license the manuscript, proof software and other project text. Record any permissions and exceptions per component. Confirm the appropriate creator attribution and the deposit terms before selecting a license on an archive platform. The software identifier in [CITATION.cff](../CITATION.cff) is a descriptive project name. It does not purport to resolve personal authorship or register an organization.

## 中文说明

本次公开授权覆盖本仓库内的普通不等式项目。项目方尚未指定面向他人的统一再使用许可，因此暂不放置统一的 `LICENSE`。第三方依赖和字体继续适用各自条款。源档案中超出普通下界范围的内容及私有定位符未公开。另行归档前仍须确认创建者、许可选项和平台条款。
