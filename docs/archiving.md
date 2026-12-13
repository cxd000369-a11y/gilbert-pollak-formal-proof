# Archiving this version in Zenodo

**Preparation only.** No Zenodo deposit, reserved identifier or registered DOI is claimed. The GitHub edition and any later Zenodo deposit are separate publication decisions. There is no authorized Zenodo connection for this operation.

## Decisions before deposit

1. Confirm the authority to deposit the full public edition on Zenodo and to accept the applicable terms. Review the release together with the [source register](source-register.tsv) and [component rights](rights.md). Do not upload the private original containers.
2. Confirm at least one genuine, accountable creator, with approved spelling, identity and role. Zenodo requires a person or organization. The descriptive software-project entry in [CITATION.cff](../CITATION.cff) is insufficient evidence for assigning that role. An AI system must not be listed as a human creator.
3. Resolve the license or rights statement for every component covered by the deposit. Zenodo's default **CC BY 4.0** has not been authorized. Replace it with verified terms, including any necessary exceptions. Do not infer permission from GitHub visibility. If the rights cannot be represented accurately, pause the deposit.
4. Check for an existing record or pending integration for the same release. Use one deposit route. Do not enable an account integration, change repository access or accept platform terms as a side effect of checking the files.

## Verify the exact GitHub release

Open [the release page](https://github.com/cxd000369-a11y/gilbert-pollak-formal-proof/releases/tag/v1.0.0). Require a published, non-draft, non-prerelease record. Compare the full target commit, tag and publication time to the release record. The ten files are linked in the body of the release, each at the same fixed download commit in this repository. The GitHub Assets section contains the automatic source archives. The command `gh release download` cannot obtain the ten linked files. From a new directory with Git, GitHub CLI, tar, GNU coreutils and Python 3, check the release and export the download snapshot.

```bash
repo=cxd000369-a11y/gilbert-pollak-formal-proof
gh release view v1.0.0 --repo "$repo" --json url,tagName,isDraft,isPrerelease,publishedAt,body
git clone --depth 1 --single-branch --branch downloads-v1.0.0 "https://github.com/$repo.git" gp-v1-downloads
git -C gp-v1-downloads rev-parse HEAD
# Compare HEAD with the full download commit in the release. Stop if they differ.
mkdir gp-v1-assets
git -C gp-v1-downloads archive HEAD | tar -xf - -C gp-v1-assets
cd gp-v1-assets
sha256sum --check SHA256SUMS
python3 -m zipfile -t GP-ordinary-v1.0.0.zip
python3 -m zipfile -t GP-ordinary-v1.0.0-lean.zip
python3 -m zipfile -t GP-ordinary-v1.0.0-paper.zip
```

Compare the checksum file with an independently retained release receipt. The complete ZIP is the canonical public tree. The Lean and paper ZIPs are subsets for convenience. The two PDFs and two offline HTML guides are also available separately. `FILES.tsv` describes every tracked file. `release.json` identifies the commit, version and component assets. `SHA256SUMS` covers the nine other linked files. The two on-demand GitHub source downloads are outside this list.

## Manual deposit of the exact files

After the decisions above are resolved, sign in to [Zenodo](https://zenodo.org/) with the account authorized for this record. Use **New upload**. Upload the entire verified asset set, including the checksum file, with filenames unchanged. The manual route is useful for preserving the exact custom assets. Review any automatically imported metadata before saving. Use [the GitHub integration](https://help.zenodo.org/docs/vcs/archive-software/) only if separately authorized and appropriate for the intended files.

| Field | Proposed value or required check |
| --- | --- |
| Resource type | Software, for a formal proof project with its manuscript, supporting records and reproduction tools. |
| Title | The Gilbert–Pollak Inequality: A Proof and Formal Verification — Lean project and manuscript |
| Version | `1.0.0`, Git tag `v1.0.0`. Use the precise commit in `release.json`. |
| Date | The actual first public date of the edition, checked against the GitHub release. The fixed ZIP and PDF timestamps are for reproducibility. |
| Creators and contributors | Enter the verified people or organization and roles approved for this deposit. Only add affiliations and ORCIDs that have been confirmed. |
| Description | See the text below. |
| Keywords and languages | Gilbert–Pollak inequality, Euclidean Steiner ratio, minimum spanning tree, Lean 4, formal verification. English and Chinese. |
| License and access | Use only the approved component terms. Check file access and remember that metadata are public. |
| Related identifiers | Link the exact GitHub release and its source commit as URLs. Do not use a cited paper's DOI as this project's identifier. |
| DOI | Check whether the same object already has an identifier. If it does not, use Zenodo's option to assign a new DOI. A draft reservation is provisional. |

The following description can be adapted after the metadata review.

> The project presents a proof and a Lean 4.19.0 formalization of the ordinary planar Gilbert–Pollak inequality for finite sets of at least two distinct terminals. The infimum is over all finite supersets. The files include an English article, Chinese review material, complete proof modules, pinned dependencies, replay scripts and verification records. AI systems contributed substantially to exploration, proof, formalization and internal review. The project initiator defined the goal, made project decisions and authorized the GitHub release. The work has not received external mathematical peer review.

Save and validate the draft, preview the citation, inspect every filename and byte count, and recheck creator, license and access choices. An authorized person must decide whether to publish. After publication verify the landing page and DOI resolution, download the files again and repeat the SHA-256 check. Record the **version DOI**, and separately the **concept DOI** if supplied. Cite the version DOI for this exact release. Add verified identifiers in a later documentation update without moving the Git tag or replacing its files. Use a new Zenodo version for later file changes.

## Official guidance

[New upload](https://help.zenodo.org/docs/deposit/create-new-upload/) · [Creators](https://help.zenodo.org/docs/deposit/describe-records/creators/) · [Licenses](https://help.zenodo.org/docs/deposit/describe-records/licenses/) · [DOI reservation](https://help.zenodo.org/docs/deposit/describe-records/reserve-doi/) · [Versions](https://help.zenodo.org/docs/deposit/manage-versions/) · [GitHub/GitLab integration support](https://support.zenodo.org/help/en-gb/24-github-gitlab-integration)

## 中文要点

先核对 GitHub 公开版本、完整提交号和附件摘要，再由有权限的存档人确认真实创建者、各部分的再使用条款及平台义务。Zenodo 表单默认的 CC BY 4.0 尚未获授权。不要把软件项目描述名自动当作组织或论文作者。可采用手工存档保留所有自定义附件。检查有无重复记录，预览后再决定是否发表。只有在记录实际发布、DOI 可解析且重新下载核验通过之后，才登记版本 DOI 和平台提供的概念 DOI。不要改动既有 Git 标签。
