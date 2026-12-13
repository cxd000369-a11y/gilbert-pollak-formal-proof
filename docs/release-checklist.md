# v1.0 release checklist

Current state: **preparation only; no release or DOI exists yet.**

- [ ] Upload the frozen proof manuscript and its LaTeX sources.
- [ ] Upload the complete Lean source archive and extracted source tree.
- [ ] Upload the exact dependency lock and toolchain declaration.
- [ ] Upload raw build, clean-build, theorem-type, axiom, and kernel-replay logs.
- [ ] Upload SHA-256 manifests and verify every artifact after upload.
- [ ] Include the two internal paper-review reports and the separate core-reduction review, clearly labelled as AI-assisted internal reviews.
- [ ] Audit all third-party material and licenses; do not relicense mathlib or other dependencies.
- [ ] Check that the paper's definitions and theorem match the formal statement.
- [ ] Run the documented replay from a clean environment.
- [ ] Add a contribution and AI-assistance statement consistent with the actual record and platform rules.
- [ ] Freeze a versioned GitHub release only after all checks pass.
- [ ] Deposit that exact release in Zenodo and record the DOI only after it is minted.
- [ ] Seek external mathematical review; do not imply it has already occurred.

The ordinary inequality is the only scope of the first release. Ongoing strengthening and equality-case work must remain outside the frozen v1.0 package.
