# v1.0 release checklist

This document defines acceptance for the ordinary inequality bundle. The [GitHub record](https://github.com/cxd000369-a11y/gilbert-pollak-formal-proof/releases/tag/v1.0.0) must identify a published release of the same revision. A copy of this document inside an archive cannot certify a later upload. The [original checklist](https://github.com/cxd000369-a11y/gilbert-pollak-formal-proof/blob/044beb1f36dc53da2dfe321ee3737590fe6259dd/docs/release-checklist.md) remains in Git history.

## Content and verification

- [x] [Paper, source and figures](../paper/README.md), including a clean PDF rebuild and the earlier Chinese manuscript.
- [x] [Complete Lean tree](../lean/README.md) with 73 unchanged proof modules, actual TOML Lake configuration, toolchain declaration and dependency lock.
- [x] [Statement alignment](formalization-guide.md), [paper map](proof-map.md) and [change log](changes.md).
- [x] [Two paper reviews and a separate core assessment](../audits/README.md), clearly identified as internal AI-assisted checks.
- [x] [Origin and rights decisions](rights.md), including third-party terms and the pending status of the uniform project license.
- [x] [AI and initiator roles](contributions.md), review status, [external review guide](review-guide.md) and issue forms.
- [x] [Raw build and verification evidence](../evidence/README.md) for the original delivery and fresh reproductions, with the [reproduction procedure](reproduction.md).
- [x] [Root file coverage](../evidence/SHA256SUMS), [Lean file coverage](../lean/SHA256SUMS), offline checks and article links.

## Publication procedure

1. Confirm the target repository and unchanged parent revision. Push the verified tree without rewriting history. Clone the pushed revision into a fresh directory and verify file hashes.
2. Check the [expected assets](release-assets.md). Package that exact commit with [scripts/package.py](../scripts/package.py). Verify the three ZIPs and their contents. Check that no private source containers, credentials or work-in-progress results are included.
3. Prepare the GitHub release for `v1.0.0` at the selected revision. Download the ten files linked in the release notes and compare each digest and byte count. The custom ZIPs contain the complete public material for their respective scopes.
4. Publish only after verification. Check that the non-draft, non-prerelease GitHub record, public Git tag, Git commit, release notes and downloaded files all agree. Record the post-publication check separately from the frozen edition.

## Separate follow-up

- [ ] Deposit the exact files in Zenodo after creator, license, authorization and terms are resolved. Record a DOI only when registered and verified. See [the deposit guide](archiving.md).
- [ ] Obtain external mathematical peer review. The [issue chooser](https://github.com/cxd000369-a11y/gilbert-pollak-formal-proof/issues/new/choose) is open for independent findings. No person or institution is claimed as an external reviewer.

This first version covers the ordinary inequality only. Other proposed research remains separate.
