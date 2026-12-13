"""Build or verify the v1.0.0 GitHub assets from the exact, clean Git checkout."""
import argparse
import csv
import io
import json
from pathlib import Path
import stat
import subprocess
from zipfile import ZIP_DEFLATED, ZipFile, ZipInfo

from check_tree import ROOT, digest, lines, read_manifest, require, safe, tracked_sources, verify

TAG = "v1.0.0"
PREFIX = "GP-ordinary-" + TAG
REPO = "https://github.com/cxd000369-a11y/gilbert-pollak-formal-proof"
FIXED_DATE = (2026, 12, 13, 0, 0, 0)
VIEWS = {"": "", "-lean": "lean/", "-paper": "paper/"}
DOWNLOADS = ("paper/manuscript.pdf", "paper/history/GP-178.pdf", "lean/Guide.html", "lean/Guide.en.html")


def git(*args):
    return subprocess.check_output(["git", "-C", ROOT, *args])


def snapshot():
    commit = git("rev-parse", "--verify", "HEAD^{commit}").decode().strip()
    require(not git("status", "--porcelain"), "Use a clean Git checkout")
    names = git("ls-files", "-z").decode().rstrip("\0").split("\0")
    require(set(names) == set(tracked_sources()), "Export differs from the Git file list")
    for record in git("ls-files", "--stage", "-z").decode().rstrip("\0").split("\0"):
        meta, name = record.split("\t", 1)
        require(int(meta.split()[0], 8) == file_mode(name), "Unexpected Git mode for " + name)
    files = {name: (ROOT / name).read_bytes() for name in sorted(names)}
    verify(files)
    return commit, files


def describe(name):
    # Source, original version or generation, purpose, public treatment.
    common = "Public project material. Reuse license pending"
    items = {
        ".github": ("Release preparation", TAG, "Issue form or issue settings"),
        "audits": ("Internal AI-assisted reviews", "135 and 178", "Reports and scope notes"),
        "docs": ("Release preparation", TAG, "Research and verification documentation"),
        "paper": ("Expanded ordinary argument", TAG, "English article, figures or build"),
        "lean": ("Lean project", TAG, "Proof, verification and reader tools"),
        "scripts": ("Release preparation", TAG, "File verification and packaging"),
        "research-agenda": ("Original repository", "Initial project", "Separate research agenda"),
        "evidence": ("Release checks", TAG, "Build, provenance and verification evidence"),
    }
    if name.startswith("docs/notices/") and name.endswith(".txt"):
        return "External font distribution", "See docs/notices/README.md", "Font notice", "Public under original terms"
    if name in {"paper/manuscript.pdf", "paper/history/GP-178.pdf"}:
        edition = TAG if name == "paper/manuscript.pdf" else "178"
        return ("English release article" if edition == TAG else "Hash-matched review draft",
                edition, "Typeset manuscript", common + ". Embedded fonts retain their terms")
    if name == "paper/history/CHANGES.md":
        return "Public copy of draft 178 changes", "178", "Historical changes, private links removed", common
    if name.startswith("paper/history/"):
        return "Review draft and records", "178", "Earlier text, checks and history", common
    if name == "lean/Guide.en.html":
        return "English adaptation of the generated guide", TAG, "Offline declaration index", common
    if name.startswith("lean/evidence/") or name == "lean/Guide.html":
        return "Fresh public reproduction", TAG, "Proof records, index or graph", common
    if name == "lean/frozen/135-ordinary.md":
        return "Frozen baseline", "135", "Ordinary excerpts with original line numbers", common
    if name == "lean/frozen/178.md":
        return "Expanded manuscript", "178", "Original ordinary proof text", common
    if name == "lean/frozen/source-pins.md":
        return "Release preparation", TAG, "Public input digests and earlier reused files", common
    if name == "lean/docs/CHANGES.md":
        return "Public copy of the Lean handoff", "2026-12-13", "Change log, private links removed", common
    if name == "audits/README.md":
        return "Release preparation", TAG, "Scope and provenance of the internal reviews", common
    if name in ("audits/review-round-1.md", "audits/review-round-2.md"):
        part = "Sections 1 to 4" if name.endswith("1.md") else "Section 5 and its interface"
        return "Two-round internal AI review", "135", part + ", public copy", common
    if name in ("audits/core-snapshot.md", "audits/independent-core-audit.md"):
        phase = "135 before comparison" if "snapshot" in name else "135 with 178 comparison"
        return "Independent internal AI review", phase, "Core reduction audit, public copy", common
    if name == "audits/reassessment.md":
        return "Separate internal AI reassessment", "135", "Sections 1 to 5, public Markdown copy", common
    if name.startswith("evidence/historical/lean/"):
        return "Original Lean archive", "2026-12-13", "Original verification record", common
    if name.startswith("evidence/historical/"):
        return "Historical project delivery", "Prior and full formalizations", "Audit, digests or original logs", common
    if name.startswith("evidence/build-logs/unpacked/"):
        return "New build of the recovered ZIP", TAG, "Build and offline evidence checks", common
    if name == "evidence/build-logs/public-cache-partial.log":
        return "Preliminary cache attempt", TAG, "Partial transcript of unsuccessful download", common
    if name.startswith("evidence/kernel-replay/handoff/"):
        return "Fresh original-source reproduction", TAG, "20 steps and cross-checks", common
    if name.startswith(("lean/GP", "lean/docs/", "lean/tools/historical/")) or name in {
            "lean/lake-manifest.json", "lean/lakefile.toml", "lean/lean-toolchain", "lean/replay.sh",
            "lean/tools/Foundations.lean", "lean/tools/crosscheck.sh", "lean/tools/guide.py", "lean/tools/recheck.py"}:
        return "Original Lean handoff", "2026-12-13", "Proof sources, lock or historical guidance", common
    if name.startswith("lean/audit/"):
        source = "Release input adaptation" if name.endswith("/check_lock.py") else "Original Lean handoff"
        return source, "2026-12-13", "Replay and audit program", common
    origin = items.get(name.partition("/")[0], ("Release preparation", TAG, "Project overview or metadata"))
    return *origin, common


def catalogue(files):
    buffer = io.StringIO()
    table = csv.writer(buffer, delimiter="\t", lineterminator="\n")
    table.writerow(("path", "bytes", "sha256", "source", "version", "purpose", "public_distribution"))
    for name, data in sorted(files.items()):
        table.writerow((name, len(data), digest(data), *describe(name)))
    return buffer.getvalue().encode()


def view(files, suffix):
    scope = VIEWS[suffix]
    return {PREFIX + suffix + "/" + name[len(scope):]: data
            for name, data in sorted(files.items()) if name.startswith(scope)}


def file_mode(name):
    return stat.S_IFREG | (0o755 if name.endswith(".sh") else 0o644)


def write_zip(destination, entries):
    with ZipFile(destination, "x") as archive:
        for name, data in entries.items():
            info = ZipInfo(name, date_time=FIXED_DATE)
            info.create_system = 3
            info.external_attr = file_mode(name) << 16
            archive.writestr(info, data, compress_type=ZIP_DEFLATED, compresslevel=9)


def compare_zip(path, entries):
    with ZipFile(path) as archive:
        require(archive.namelist() == list(entries) and archive.testzip() is None, path.name)
        for item in archive.infolist():
            require(safe(item.filename) and item.date_time == FIXED_DATE
                    and item.external_attr >> 16 == file_mode(item.filename)
                    and archive.read(item) == entries[item.filename], item.filename)
    print(f"{path.name}: {len(entries)} members, CRCs and contents verified")


def metadata(commit, content):
    obj = {
        "repository": REPO,
        "tag": TAG,
        "commit": commit,
        "release_url": REPO + "/releases/tag/" + TAG,
        "title": "The Gilbert–Pollak Inequality: A Proof and Formal Verification",
        "scope": "Ordinary planar inequality. Finite sets with at least two distinct points.",
        "review": "Internal AI-assisted reviews. No external mathematical peer review.",
        "contributions": "Extensive AI participation in discovery, proof, formalization and internal review.",
        "rights": "No uniform license. See docs/rights.md and docs/notices/.",
        "toolchain": "leanprover/lean4:v4.19.0",
        "mathlib": "c44e0c8ee63ca166450922a373c7409c5d26b00b",
        "manifest_scope": "Component assets. SHA256SUMS additionally covers this JSON.",
        "components": {name: {"bytes": len(data), "sha256": digest(data)}
                       for name, data in sorted(content.items())},
    }
    return (json.dumps(obj, ensure_ascii=False, indent=2, sort_keys=True) + "\n").encode()


def run(destination, verify_only):
    require(destination != ROOT and ROOT not in destination.parents, "Use a directory outside the checkout")
    commit, files = snapshot()
    if not verify_only:
        destination.mkdir(parents=True, exist_ok=False)
    expected = {n.split("/")[-1]: files[n] for n in DOWNLOADS}
    expected["FILES.tsv"] = catalogue(files)
    if not verify_only:
        for name, data in expected.items():
            (destination / name).write_bytes(data)
    for suffix in VIEWS:
        name = PREFIX + suffix + ".zip"
        path = destination / name
        entries = view(files, suffix)
        if not verify_only:
            write_zip(path, entries)
        compare_zip(path, entries)
        expected[name] = path.read_bytes()
    expected["release.json"] = metadata(commit, expected)
    expected["SHA256SUMS"] = lines(expected)
    if not verify_only:
        for name in ("release.json", "SHA256SUMS"):
            (destination / name).write_bytes(expected[name])
    actual = set()
    for item in destination.iterdir():
        require(item.is_file() and not item.is_symlink(), item.name)
        actual.add(item.name)
    require(actual == set(expected), "Unexpected asset list: " + str(actual ^ set(expected)))
    for name, data in expected.items():
        require((destination / name).read_bytes() == data, "Unexpected asset bytes: " + name)
    require(len(read_manifest(expected["SHA256SUMS"])) == len(expected) - 1, "Checksum count")
    print("Release assets checked:", len(expected), "Git revision", commit)
    print(digest(expected["SHA256SUMS"]), " SHA256SUMS")


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("directory", type=Path, help="new output directory, or downloaded asset directory with --verify")
    cli.add_argument("--verify", action="store_true", help="check the existing files without modifying them")
    args = cli.parse_args()
    run(args.directory.resolve(), args.verify)
