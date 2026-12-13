"""Offline consistency check of a GP 199 source tree and checks/ directory.

Only Python's standard library is needed. This checks recorded evidence,
including the full kernel-to-export dependency comparison. Run verify.py from
a fresh Git checkout for new compiler, kernel and Nanoda runs.
"""
import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys
import tempfile

SOURCE = Path(__file__).resolve().parents[1]
AUDIT = SOURCE / "lean/audit199"


def require(ok, what):
    if not ok:
        raise ValueError(what)


def sha(file):
    with file.open("rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()


def relative(text):
    p = Path(text)
    require(p.as_posix() == text and not p.is_absolute() and ".." not in p.parts and text != ".",
            f"unexpected path {text!r}")
    return p


def manifest(path, root):
    entries = {}
    for row in path.read_text(encoding="utf-8").splitlines():
        s, delim, name = row.partition("  ")
        require(delim and re.fullmatch("[0-9a-f]{64}", s) and name not in entries, row)
        file = root / relative(name)
        require(file.is_file() and file == file.resolve(), name)
        require(sha(file) == s, f"SHA256 mismatch for {name}")
        entries[name] = s
    require(entries, path.name)
    return entries


def git_id(kind, data):
    header = f"{kind} {len(data)}\0".encode()
    return hashlib.sha1(header + data).digest()


def tree_id(directory):
    entries = []
    for key, item in directory.items():
        if isinstance(item, dict):
            mode, oid, order = b"40000", tree_id(item), key + b"/"
        else:
            mode, oid = item
            order = key
        entries.append((order, mode + b" " + key + b"\0" + oid))
    return git_id("tree", b"".join(s for _, s in sorted(entries)))


def check_source(folder, source, expected=None):
    commit = (folder / "commit.txt").read_text().strip()
    if expected:
        require(expected == commit, f"expected {expected}, received {commit}")
    raw = (folder / "commit.raw").read_bytes()
    require(git_id("commit", raw).hex() == commit, "commit object")
    env = json.loads((folder / "environment.json").read_bytes())
    require(env["commit"] == commit and env["initial_project_build"] == "absent", "environment")
    paths = manifest(folder / "source.sha256", source)
    tree, seen = {}, set()
    records = (folder / "tree.raw").read_bytes().split(b"\0")
    require(records.pop() == b"", "missing tree terminator")
    for record in records:
        info, name = record.split(b"\t", 1)
        mode, kind, oid = info.split()
        require(mode in (b"100644", b"100755") and kind == b"blob", info)
        key = name.decode("utf-8")
        require(key in paths and key not in seen, key)
        seen.add(key)
        got = git_id("blob", (source / relative(key)).read_bytes())
        require(got.hex().encode() == oid, key)
        node = tree
        *parents, end = name.split(b"/")
        for p in parents:
            node = node.setdefault(p, {})
        require(end not in node, name)
        node[end] = (mode, got)
    require(seen == paths.keys(), "tree/manifest paths")
    tree_hash = tree_id(tree).hex()
    require(env["tree"] == tree_hash and raw.startswith(f"tree {tree_hash}\n".encode()), "Git tree")
    print(f"OK {len(seen)} source files, tree {tree_hash}, commit {commit}", flush=True)
    return commit


def check_commands(folder):
    data = json.loads((folder / "result.json").read_bytes())
    probe = json.loads((folder / "lean4lean.json").read_bytes())
    require(data["supplementary_lean4lean"] == probe, "supplementary status")
    expected = dict.fromkeys(("inventory revision review dependencies problem build contact guard definitions "
                              "kernel wide export nanoda readback.compile readback.link readback targets "
                              "coverage map notices probe.compile "
                              "after source.recheck").split(), 0)
    if data["paper_rebuilt_identically"]:
        expected.update({"paper": 0, "paper.cmp": 0})
        require(sha(folder / "paper/GP-199.pdf") == sha(SOURCE / "paper/even/GP-199.pdf"), "PDF")
    expected["negative"] = expected["altered"] = 1
    expected["probe"] = probe["probe_exit"]
    if probe["probe_exit"]:
        require(probe["GPEven"] == "NOT_RUN" and probe["status"] == "NOT_PASSED", "probe")
    else:
        expected["lean4lean"] = probe["exit"]
        require(probe["status"] == probe["GPEven"] ==
                ("NOT_PASSED" if probe["exit"] else "PASSED"), "Lean4Lean")
    commands = [json.loads(line) for line in (folder / "commands.jsonl").read_text().splitlines()]
    require(len(commands) == len(expected) and
            {row["step"]: row["exit"] for row in commands} == expected, "step count/status")
    for key, value in expected.items():
        require((folder / (key + ".exit")).read_text() == f"{value}\n", key)
        require((folder / (key + ".log")).is_file(), key)
    require(data["required_machine_checks"] == "PASSED" and
            data["structural_readback"] == "PASSED" and
            data["negative_control"] == data["changed_index"] == "REJECTED_AS_EXPECTED", "overall result")
    require((folder / "inventory.log").read_bytes() == (folder / "after.log").read_bytes(),
            "inventory changed")
    review = (folder / "review.log").read_bytes()
    original = (SOURCE / "audits/even/GP199-run.txt").read_bytes()
    require((review == original) == data["review_replay_byte_identical"] and
            review.splitlines()[1:] == original.splitlines()[1:], "review reproduction")
    for name in ("roots.txt", "strict.json", "GcdProbe.lean"):
        require(sha(folder / name) == sha(AUDIT / name), name)
    counts = {k: len((folder / f).read_text().splitlines()) for k, f in
              (("roots", "roots.txt"), ("closure", "closure.names"), ("broad", "wide.names"),
               ("export", "export.tsv"), ("extras", "extra.tsv"))}
    require(data["counts"] == counts and counts["roots"] == 55, "counts")
    require(len((folder / "modules.sha256").read_text().splitlines()) == 332, "module count")
    print(f"OK {len(expected)} command records, {counts}", flush=True)
    print("Lean4Lean supplement", probe, flush=True)
    return data


def rerun(folder):
    # All writes go to scratch. Do not alter the signed-off run directory.
    with tempfile.TemporaryDirectory() as name:
        tmp = Path(name)
        generated = {"opaque.tsv", "export.tsv", "extra.tsv", "roots.tsv", "membership.tsv"}
        for src in folder.iterdir():
            if src.is_file() and src.name not in generated:
                (tmp / src.name).symlink_to(src)
        checked = subprocess.check_output([sys.executable, "-B", AUDIT / "check_export.py",
                                           tmp / "all.ndjson", tmp])
        require(checked == (folder / "coverage.log").read_bytes(), "export comparison report")
        for p in generated:
            require(sha(tmp / p) == sha(folder / p), p)
    mapped = subprocess.check_output([sys.executable, "-B", SOURCE / "scripts/check_even_map.py",
                                      "--checks", folder])
    require(mapped == (folder / "map.log").read_bytes(), "map")
    print("OK root and dependency comparison, per-root membership and paper map")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("checks", type=Path)
    parser.add_argument("--commit", help="full expected Git revision from the release record")
    args = parser.parse_args()
    folder = args.checks.resolve()
    entries = manifest(folder / "SHA256SUMS", folder)
    require(set(entries) | {"SHA256SUMS"} == {
        p.relative_to(folder).as_posix() for p in folder.rglob("*") if p.is_file()},
        "evidence directory differs from manifest")
    print(f"OK {len(entries)} evidence files", flush=True)
    commit = check_source(folder, SOURCE, args.commit)
    data = check_commands(folder)
    require(data["commit"] == commit and data["export_sha256"] == entries["all.ndjson"],
            "commit or export digest")
    require(manifest(folder / "export.sha256", folder) == {"all.ndjson": entries["all.ndjson"]},
            "export manifest")
    rerun(folder)
    print("OK offline consistency. Use verify.py to replay the proofs.")


if __name__ == "__main__":
    main()
