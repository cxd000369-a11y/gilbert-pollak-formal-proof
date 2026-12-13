# Verifying a release download

Use the exact [GitHub release](https://github.com/cxd000369-a11y/gilbert-pollak-formal-proof/releases/tag/v1.0.0) and compare the commit with the tag. GitHub's two auto-generated source links are separate from the ten custom files below. A full copy of this edition fits in a single file, `GP-ordinary-v1.0.0.zip`.

| File | Contents |
| --- | --- |
| `GP-ordinary-v1.0.0.zip` | Entire tracked tree. Start at the top-level README. Includes all documentation, evidence and checks. |
| `GP-ordinary-v1.0.0-lean.zip` | Complete contents of `lean/` in their own root. Run the proof checks there. External pinned dependencies are retrieved at build time. |
| `GP-ordinary-v1.0.0-paper.zip` | Complete contents of `paper/` in their own root. Includes the typesetting program, sources, figures, both PDFs and the selected Chinese records. |
| `manuscript.pdf` | English mathematical paper, 22 pages. |
| `GP-178.pdf` | Earlier 17-page Chinese review draft with its original historical status statement. |
| `Guide.en.html` and `Guide.html` | English and Chinese versions of the script-free index. Download and open locally. |
| `FILES.tsv` | Path, size, SHA-256, source, version, purpose and public distribution treatment for every tracked file in the tagged tree. |
| `release.json` | Full Git revision and metadata for the eight preceding files, including the two guides. |
| `SHA256SUMS` | SHA-256 digests of the nine other custom files. Its own hash can be recorded separately. |

The two subset ZIPs start at their respective component directories. For links pointing to sibling directories, use the full ZIP or the tagged repository. The subsets make no separate license grant. The [rights record](rights.md) and [notices](notices/README.md) apply throughout. The public releases omit private archive containers. See [the original identities](provenance.md).

## Get the files

The release notes link all ten files by full Git commit in this repository. GitHub's native upload service was unavailable for this publication. The **Assets** section offers only the automatic source archives. The precise download commit is separate from the source commit identified by tag `v1.0.0` and by `release.json`.

For a single file, use its link in the release notes. For all ten, either follow all ten links or export the [download branch](https://github.com/cxd000369-a11y/gilbert-pollak-formal-proof/tree/downloads-v1.0.0) as follows, starting in a new directory.

```bash
repo=cxd000369-a11y/gilbert-pollak-formal-proof
git clone --depth 1 --single-branch --branch downloads-v1.0.0 "https://github.com/$repo.git" gp-v1-downloads
git -C gp-v1-downloads rev-parse HEAD
# Compare HEAD with the full download commit in the release. Stop if they differ.
mkdir gp-v1-assets
git -C gp-v1-downloads archive HEAD | tar -xf - -C gp-v1-assets
(cd gp-v1-assets && sha256sum --check SHA256SUMS)
```

## Verify the complete set

Save the ten files together without renaming them. In that directory, use a trusted copy of the checksum list and run `sha256sum --check SHA256SUMS`. For detailed comparison against the Git tree, run the following from a clean checkout of the tag. Replace the example absolute path with the asset directory.

```bash
git rev-parse HEAD
python3 -B scripts/check_tree.py
python3 -B scripts/check_map.py
python3 -B scripts/package.py --verify /path/to/downloads
```

[The packaging checker](../scripts/package.py) compares filenames, ZIP metadata, CRCs, extracted bytes, shell executable bits, the file inventory and the revision. It also verifies the individual PDFs, guides and the two asset manifests. Never execute downloaded code solely on the basis of a checksum that came with it.

## Rebuild packages

From the same clean Git checkout (including `.git`), select a new directory outside the repository. This does not contact GitHub.

```bash
python3 -B scripts/package.py ../gp-local-assets
```

The script fixes path order, per-member timestamps, Unix modes and compression level. Different compressors or library versions may change compressed bytes. Verify the extracted contents against the actual tag and published hashes. To compile the proof, follow [reproduction.md](reproduction.md).
