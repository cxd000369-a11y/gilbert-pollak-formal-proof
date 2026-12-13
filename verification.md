# GP 199 verification record · v2.0.0

[Source at the checked revision](https://github.com/cxd000369-a11y/gilbert-pollak-formal-proof/tree/7ef59bc2d01786295a6350f5c19c9527fe115df4) · [Article](https://github.com/cxd000369-a11y/gilbert-pollak-formal-proof/blob/7ef59bc2d01786295a6350f5c19c9527fe115df4/paper/even/GP-199.pdf) · [Statements](https://github.com/cxd000369-a11y/gilbert-pollak-formal-proof/blob/7ef59bc2d01786295a6350f5c19c9527fe115df4/docs/even/statement.md) · [Source map](https://github.com/cxd000369-a11y/gilbert-pollak-formal-proof/blob/7ef59bc2d01786295a6350f5c19c9527fe115df4/docs/even/proof-map.md) · [Procedure](https://github.com/cxd000369-a11y/gilbert-pollak-formal-proof/blob/7ef59bc2d01786295a6350f5c19c9527fe115df4/lean/audit199/README.md)

**验收范围。** 《逐层距离与偶数点的最短连接》修订稿 4.1。独立数学审查已完成，审查中影响范围的问题已处理。Lean 标准内核、严格白名单 Nanoda、导出覆盖与表达式回读通过。附加 Lean4Lean 为 **NOT_PASSED**，其 GP 检查为 **NOT_RUN**。本项目由 AI 深度参与研究和内部审查，尚未经外部数学同行评审。

For every finite set of an even number of distinct planar points, with at least two points, the result is

$$
4S^2\ge4B_{*}^2+\rho^2\ge3M^2+\rho^2.
$$

Here $M$ is a genuine Euclidean spanning-tree minimum, $S$ is the infimum over arbitrary finite supersets, $\rho$ is minimum spacing and $B_*$ optimizes the prices on that set's bottleneck merge tree. The program treats distinct clusters as distinct variables even at tied heights. All strict ancestor pairs are constrained. The general theorem for prescribed lower distances also checks the actual bottlenecks at equality. The formal statements include both equality directions, simultaneous equality, coordinate realization, attainment, the number of different optimal geometric images and sharpness.

## Scope of the paper review

The independent mathematical review was carried out in a separate internal AI session. Its report and recomputation are in `audits/even/`. Three private archive locators in the public report have been replaced by repository links. The mathematical text is retained. The review tested the mathematical argument separately from the two proof checkers.

* Proposition P requires **at least four labels in total**. The number of placed labels may be smaller. The three-label example in the report violates the unrestricted version. This distinction is explicit in the independent [P statement](https://github.com/cxd000369-a11y/gilbert-pollak-formal-proof/blob/7ef59bc2d01786295a6350f5c19c9527fe115df4/lean/GPEven/ContactProblem.lean), §1.6 of the revision and the original dependency table.
* Lemma 3 permits a zero viewing angle at a collinear third point. It uses positivity of the dot product. No general-position restriction was added.
* The revised text specifies distinct labels, nonnegative thresholds, the quantifier for existence of an equality network, and counting by fixed-coordinate subsets of the plane. The implications for A and E are unchanged. The [disposition table](https://github.com/cxd000369-a11y/gilbert-pollak-formal-proof/blob/7ef59bc2d01786295a6350f5c19c9527fe115df4/audits/even/README.md) and the editing script record the changes.
* The full review calculation output matches byte for byte. The proof uses no external enumeration, numerical certificate or unproved geometric premise.

## Source and tool identity

| Item | Identity |
| --- | --- |
| Source revision | `7ef59bc2d01786295a6350f5c19c9527fe115df4` |
| Source Git tree | `ee25f5c49a8b80be34b9453c09da8f82af3895da` |
| Parent, unchanged v1.0.0 | `8f3a60e1f8593230953048a79756d80ef225b814` |
| Tracked file count and digest of `checks/source.sha256` | 690 files · `252be15161215c1fb9acc1c943c5fc328ad6f7c9fdd94ed7b26174b89f93c6b9` |
| Frozen 4.0 Markdown, 91,865 bytes | `6fa5711b058d337f279ca2765b7fa082d5fd340759137b715c3663d0bcdf37bc` |
| Frozen 4.0 dependency table | `29bc404fd5173c124febe9fcdc3eff448cee7c8ba86ab2e9bb8ec98932adc2a0` |
| Revised 4.1 PDF, 45 pages | `bc13465744ca8f936e6df8184715a39b385e1add13fc5329ddd241b285a6eac0` |
| Revised Markdown | `d11defd1799faab9921acab03527862d310193c5651c5d64957a4453e53dfacb` |
| Revised TeX | `891d0b4b42bd110e02c9ac02ff77d24a9bc93d0820aa8c363370daba1ca2a4e2` |
| Public review report | `c46230f1d8c434e01da40c9768a57253bab6bf406c294b0c9b5f9686933ed70a` |
| Lean 4.19.0 and Lake 5.0.0 | `6caaee842e9495688c1567e78c0e68dbb96942aa` |
| mathlib | `c44e0c8ee63ca166450922a373c7409c5d26b00b` |
| Lake lock SHA-256 | `af2c0fd99eb39179aeb1302055b5af8f21dfd3e2828a61af01a9e09b38695a82` |
| lean4export | `bae5a4a9c1cddec1fd97a82907cb5be9da884b2d` |
| nanoda_lib | `7aa17cf6d5aca6a298db935f5a317076db2d1e25` |
| Lean4Lean | `c0273e3c2de46a7de695fca618376a5b9aa84489` |

The source revision is a direct child of the ordinary release. The earlier 73 Lean proof modules, Lean toolchain and dependency lock are unchanged. `lean/lakefile.toml` adds `GPEven` and changes the software version. The v1 release, branch and historical records remain available separately.

## Results

| Test | Outcome |
| --- | --- |
| Clean project compilation | 332 local modules, 259 of them in `GPEven`. Both runs started without project build outputs. |
| Statement audit | 55 theorem types and axiom reports. The independent problem files import no local proof implementation. |
| Lean standard kernel, joint closure | 32,624 declarations, 31,612 kernel submissions. Empty starting environment, no imports, trust level zero. No exclusion. |
| Lean standard kernel, wider check | 39,835 logical declarations including upstream dependencies, 38,612 submissions. All 332 local modules. 593 compiler entries marked unsafe or partial were listed separately in this wider pass. |
| Nanoda | 33,210 checked declarations, exit 0. Strict whitelist, fatal on a disallowed axiom. |
| Coverage | All 55 roots and each transitive dependency independently matched. 836,782 direct dependency edges. The 586 additional export records are generated recursors in the same inductive blocks. |
| Expression readback | 4,674,210 expressions. All 33,210 types, 30,844 bodies and 832 recursor rules match under alpha equivalence after stripping elaboration metadata. |
| Paper correspondence | 51 items including Lemmas 1–39. All 202 indexed declarations occur in the kernel closure and the export. The PDF rebuild is byte-identical. |
| Negative controls | Nanoda rejects the unchanged input after removal of `Classical.choice`. Readback rejects the modified bound variable in `Equivalence`. Both expected exits are 1. |
| Additional control on the full export | With the strict policy unchanged, substituting the proof of A for that of E in a temporary copy causes Nanoda to fail its type equality assertion at [tc.rs](https://github.com/ammkrn/nanoda_lib/blob/7aa17cf6d5aca6a298db935f5a317076db2d1e25/src/tc.rs#L92), exit 101. See `control/wrong_body.py` and its log. |
| Supplementary Lean4Lean | Standard Lean compiles `GcdProbe.lean`. Lean4Lean exits 1 at `(kernel) invalid form for primitive def Nat.gcd` before any project import. No GP pass was attempted with it. |

The exact three transitive axioms for **every root** are `propext`, `Classical.choice` and `Quot.sound`. See `targets.log` and `roots.tsv`. There is no placeholder, project axiom or native proof oracle in the audited closure. The 22 opaque entries in `opaque.tsv` belong to Lean's standard library or mathlib. Their bodies are included and checked. The expression comparison uses the binding convention of the exporter. It neither reduces the terms nor substitutes proof irrelevance for body comparison.

Both `Nat.gcd` and `Nat.gcd.eq_def` occur in all 55 root closures and were included in the two required checks. The [later upstream primitive update](https://github.com/digama0/lean4lean/commit/bf836d18ee43201285beb87f3a62c58aab5f55b7) targets [Lean 4.20.1](https://github.com/digama0/lean4lean/blob/bf836d18ee43201285beb87f3a62c58aab5f55b7/lean-toolchain). This run uses neither a patched primitive nor a skip list.

### Selected roots

Counts include the root itself. Expand the underlying propositions using `definitions.log`. The full comparison is in `roots.tsv` and `membership.tsv`.

| Root | Inclusive closure | Project entries |
| --- | ---: | ---: |
| `GP199.optimal_prices` | 12,780 | 156 |
| `GP199.theoremP` | 30,034 | 3,190 |
| `GP199.lowerA` | 31,021 | 3,391 |
| `GP199.lowerE` | 31,077 | 3,436 |
| `GP199.theoremA` | 32,316 | 4,507 |
| `GP199.theoremE` | 32,400 | 4,582 |
| `GP199.actual_at_equality` | 32,428 | 4,603 |
| `GP199.unique_six` | 32,419 | 4,585 |
| `GP199.four_count` | 32,442 | 4,584 |
| `GP199.sharpness` | 32,410 | 4,592 |
| `GP199.spacing_sharp` | 32,440 | 4,613 |

## Reproduction and records

Two independent project checkouts used the **same Git revision**. The first reused the pinned upstream builds. The second used the nine pinned Git dependencies fetched afresh. The optional precompiled mathlib cache returned HTTP 403 during preparation. The required upstream modules were therefore built from source. No external cache is necessary for the documented commands.

The two NDJSON exports are byte-identical. The compiled module hashes agree for 1,063 of 1,063 external modules used by the closure and 332 of 332 project modules. Target types, axiom reports, direct edges, per-root membership, the coverage tables, the review output and the rebuilt PDF match byte for byte. See `comparison.json` and `compare_runs.py`.

The separate `preparation/package_objects.tsv` inventory looks at every dependency package's compiled `.olean` files on disk, including cached objects outside the logical dependency list. There were 2,273 matching files, 0 differing files at a common path, 61 files only in the original package cache and 0 only in the second build. The logical dependency list above and the wider on-disk inventory have different scopes.

| Evidence | First run | Rebuilt dependencies |
| --- | --- | --- |
| Start, UTC | 2026-12-13T14:24:59+00:00 | 2026-12-13T15:13:53+00:00 |
| End, UTC | 2026-12-13T14:46:39+00:00 | 2026-12-13T15:26:38+00:00 |
| Driver exit | 0 | 0 |
| Export SHA-256 | `2a34ae88905d41715547a18a205afd189527ec24963f1bcb5e603e613e645f43` | `2a34ae88905d41715547a18a205afd189527ec24963f1bcb5e603e613e645f43` |
| SHA-256 of the run's `SHA256SUMS` | `f6d1d3765d18526852ea19c90cdb2a336b52e2c464795be31648abaf6555bd67` | `a618001ed017c60a64e69f1a83bdd3f2b38516dc34adae61652dc926a0336b65` |

The source archive contains all tracked files of the revision including the proofs, article, review, scripts and version pins. The evidence archive contains the actual Nanoda input, logs, exit codes, source digests, commands and upstream notices. The top-level release manifest covers all custom downloads except itself. GitHub may also generate its own source archives.

1. Check `SHA256SUMS`, unpack the source and evidence archives side by side, and change into `GP-even-v2.0.0-source`.
2. Run the offline checker below. It reconstructs the Git identity and verifies the recorded checks, dependency graph and mapping. The last command verifies the second run. Read the evidence archive's `README.md` before doing so.
3. For fresh proof checks, follow [the exact build procedure](https://github.com/cxd000369-a11y/gilbert-pollak-formal-proof/blob/7ef59bc2d01786295a6350f5c19c9527fe115df4/lean/audit199/README.md). The exporter and checker binaries are built from their pinned sources.

```bash
e=../GP-even-v2.0.0-evidence
python3 -B scripts/check_even_bundle.py "$e/checks" --commit 7ef59bc2d01786295a6350f5c19c9527fe115df4
cp "$e/checks/all.ndjson" "$e/repeat/checks/all.ndjson"
python3 -B scripts/check_even_bundle.py "$e/repeat/checks" --commit 7ef59bc2d01786295a6350f5c19c9527fe115df4
```

The proofs and statements are available for independent inspection. The checks establish the declared Lean results at this revision. They do not replace external peer review. No additional license is granted by these archives.
