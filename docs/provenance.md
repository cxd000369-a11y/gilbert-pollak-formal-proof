# From the archive to this edition

The project keeps the original research records separate from the public edition. The [source register](source-register.tsv) gives byte counts, original SHA-256 values, sources, versions, purposes and public counterparts for the underlying manuscripts, reports and deliveries. File labels in this register are local archival labels. Private page, conversation and file locators are retained with the originals and omitted here.

## Which text was used?

- **135** is the frozen source. The [ordinary excerpt](../lean/frozen/135-ordinary.md) retains lines 44–47, 50–53, 58–61, 67–122, 124–139 and 144–229 with the original numbering. Of the 170 lines in those ranges, 167 are verbatim. The last sentence of lines 61 and 204 and the first sentence of line 173 were omitted to remove forward references outside the scope of the ordinary bound. The first and second [review reports](../audits/README.md) refer to that numbering.
- **178** expands the same ordinary argument. The [text](../lean/frozen/178.md) and [standalone TeX](../paper/history/GP-178.tex) are exact. The [PDF](../paper/history/GP-178.pdf) was recompiled to the byte count and SHA-256 in the [historical delivery record](../evidence/historical/178-delivery.sha256). The old compilation report identifies its own packaging layout. The [example program](../paper/history/check_examples.py) and [output](../paper/history/examples.json) were recoverable, with their own digests, from the linked project progress record.
- The [English manuscript](../paper/manuscript.pdf) is a new exposition. [Changes](changes.md) records the mathematical and editorial choices. The [proof map](proof-map.md) identifies the declarations that implement the argument and flags alternative proof paths.
- The [audits](../audits/README.md) preserve the scope, reservations and chronology of the internal assessments. Drafts 135 and 178 and the two-stage core review refer to different points in time. The earlier judgments do not review the new English typesetting or endorse a software release.

The register uses `exact` for byte-preserving copies, `exact-recompiled` for the hash-matched PDF, `edited` for annotated copies with private references removed, and `excerpt` for selections. The categories `scoped`, `digest-list` and `private` identify containers kept outside the public tree. The counterpart column points to the relevant public item, which can itself be a manifest or a description. These distinctions concern dissemination. [Reuse rights](rights.md) are separate.

### Limits of the historical collection

The four `metadata-only` entries at the end of the [register](source-register.tsv) identify three **auxiliary** attachments and one older source archive referenced in the November handoff. Their byte counts and hashes are those of the records. The original binary files were unavailable. The related public paths identify the associated evidence. They are distinct from the three software delivery objects below.

- The older packaging ZIP for draft 178 is identified by its [delivery manifest](../evidence/historical/178-delivery.sha256). The manuscript, TeX, hash-matched PDF, changes, dependencies, build instructions and worked checks were obtained separately.
- The text handoff for the preliminary [section 5 project](../evidence/historical/section5-history.md) identifies that archive. The handoff supplies the [76 entries](../evidence/historical/previous-76.sha256), including proof sources and historical test logs. It omits separate setup logs, dependency exports and package metadata.
- The additional [reassessment](../audits/reassessment.md) was preserved as complete Markdown. The archive service also supplied the text extracted from the ten-page PDF. A fresh rendering of the Markdown matched that text page by page after decoding six mathematical glyphs and trimming outer whitespace. Its PDF digest differed. The rendering is not distributed as an original.
- The still earlier handoff from November contains a selection of 16 files from a superseded project. Its source ZIP is identified in the handoff. This edition uses the later, complete formalization of the ordinary inequality.

None of those auxiliary containers is used as an input to the release build. The historical proof delivery and the fresh verification of the public sources are checked separately.

## Original Lean delivery

The [five-file manifest](../evidence/historical/DELIVERY-SHA256SUMS) is an original record. The three principal identities are

| Object | Bytes | SHA-256 |
| --- | ---: | --- |
| `GP-Ordinary-source.md` | 825,510 | `dcd3b2553b266b6380e788ea6d78db1c189a4018aeb44422b7379574c876782d` |
| `GP-Ordinary-Lean-20261213.zip` | 4,559,568 | `43d09ec04fa0655e890c2c0a2474833c9255120eed7d452d98b69dab04e6e428` |
| `GP-Ordinary-checkpoints.zip` | 961,618 | `ced69fbbbe6780c0f90c2757e56cd17ef1a8cbf91bf6a6f9649bcb3e00c2bcfb` |

The text handoff was read in full from the archived reference. Its [99 input files](../evidence/historical/source-99.sha256) were decoded without normalizing line endings. The [previous handoff](../evidence/historical/previous-76.sha256) contained 76 files. The root file GP135.lean, its four modules, the manifest and the toolchain were compared to the corresponding earlier files. [The pin list](../lean/frozen/source-pins.md) identifies the seven files reused verbatim.

The archival interface provided the name and size of the main ZIP but did not deliver raw ZIP bytes. Its exact byte stream was recovered from the archived packaging instructions, source payloads, historical logs and reproducible table data. The fixed archive layout and timestamps were retained. Regenerated logical data had to match the archived digests. The result was accepted only after the size and SHA-256 of the **entire ZIP** matched the pre-existing manifest. This is a byte-level recovery. All 164 member CRCs and the [163 internal digest entries](../evidence/historical/original-manifest.sha256) were checked. All 99 handoff inputs were then compared with the archive. The recovered archive was also [unpacked and built](../evidence/build-logs/unpacked/logs/status.tsv).

The submitted checkpoint attachment had a misleading filename extension. Its binary signature, size and SHA-256 identified the actual ZIP. Its 333 digest entries and the six stage lists of 28, 62, 74, 71, 75 and 87 entries were checked. The nested `01-ABCD/source.zip` stores `GP135.lean` twice. Both members were read individually and have identical 39-byte contents. The verifier handles that one recorded case explicitly and rejects other duplicate paths. All 90 files shared by stage 06 and the text handoff matched byte for byte. See the [checks](../evidence/build-logs/origins-complete.log) and [stage descriptions](../lean/docs/CHECKPOINTS.md).

## What can a reader verify?

All 73 proof modules, five Lean audit sources, `tools/Foundations.lean`, the Lake configuration, toolchain, manifest and original replay driver retain their bytes. The archived reports and the complete technical logs are preserved. The public input checker verifies scope-limited, hash-pinned files. The [earlier checker](../lean/tools/historical/check_lock.py) records how the complete private payloads were checked. See [the change record](changes.md) for this single adaptation to the audit code and [the comparison evidence](../evidence/kernel-replay/README.md) for the checks on the two trees.

For anyone who already has the original files, the following comparison reads ZIP members directly without extracting or executing them. The three arguments may appear in any order. Each may also be checked separately.

```bash
cd lean
python3 -B tools/verify_origins.py \
  /path/to/GP-Ordinary-source.md \
  /path/to/GP-Ordinary-Lean-20261213.zip \
  /path/to/GP-Ordinary-checkpoints.zip
```

The historical manifests refer to the original names and directory layouts. For a clean public checkout use [evidence/SHA256SUMS](../evidence/SHA256SUMS) and [lean/SHA256SUMS](../lean/SHA256SUMS) as described in the [reproduction instructions](reproduction.md). The public ZIPs have new names and digests. They exclude private locators and material outside the ordinary inequality. The full mathematical verification can be repeated without the private archives.
