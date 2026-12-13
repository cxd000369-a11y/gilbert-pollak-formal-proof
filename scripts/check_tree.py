"""Check the two SHA-256 manifests in a clean public checkout, without Git or Lean."""
import hashlib
from pathlib import Path, PurePosixPath
import re

ROOT = Path(__file__).resolve().parents[1]
ROOT_SUMS = "evidence/SHA256SUMS"
LEAN_SUMS = "lean/SHA256SUMS"


def digest(content):
    return hashlib.sha256(content).hexdigest()


def require(ok, explanation):
    if not ok:
        raise SystemExit(str(explanation))


def safe(name):
    path = PurePosixPath(name)
    return (name and path.parts and not path.is_absolute() and "." not in path.parts
            and ".." not in path.parts and path.as_posix() == name and "\\" not in name
            and all(ord(c) >= 32 and ord(c) != 127 for c in name))


def lines(entries):
    return "".join(digest(entries[f]) + "  " + f + "\n" for f in sorted(entries)).encode()


def read_manifest(raw):
    result = {}
    for row in raw.decode().splitlines():
        value, sep, name = row.partition("  ")
        require(sep and re.fullmatch("[0-9a-f]{64}", value) and safe(name) and name not in result,
                "Invalid manifest line: " + row)
        result[name] = value
    return result


def tracked_sources():
    """Find release files, omitting only local state and Python's bytecode cache."""
    def walk(directory):
        for item in directory.iterdir():
            name = item.relative_to(ROOT).as_posix()
            if name in {".git", "lean/.lake", "lean/runs"} or item.name == "__pycache__":
                continue
            require(not item.is_symlink() and safe(name), "Unexpected path: " + name)
            if item.is_dir():
                yield from walk(item)
            else:
                require(item.is_file(), "Not a regular file: " + name)
                yield name
    return sorted(walk(ROOT))


def compare(expected, files, label):
    recorded = read_manifest(expected)
    require(set(files) == set(recorded),
            f"{label} file list differs: {sorted(set(files) ^ set(recorded))}")
    for name, data in files.items():
        require(digest(data) == recorded[name], "SHA-256 mismatch: " + name)
    require(lines(files) == expected, "Non-canonical manifest: " + label)
    print(f"{label}: {len(files)} file digests verified")


def check_sources(files):
    """Compare the public witnesses, without assuming access to any private archive."""
    table = files["docs/source-register.tsv"].decode().splitlines()
    header = "original_label bytes sha256 source version purpose public_treatment public_counterpart"
    require(table[0].split("\t") == header.split(), "Unexpected source register header")
    entries = {}
    unavailable = set()
    for row in table[1:]:
        name, size, pin, source, version, purpose, treatment, path = row.split("\t")
        require(safe(name) and name not in entries and int(size) > 0 and source and version and purpose
                and re.fullmatch("[0-9a-f]{64}", pin), "Source record: " + name)
        require((path in files if treatment != "private" else not path), "Public path: " + name)
        entries[name] = pin
        if treatment in {"exact", "exact-recompiled"}:
            require(len(files[path]) == int(size) and digest(files[path]) == pin, "Source mismatch: " + name)
        elif treatment == "edited":
            require(pin.encode() in files[path], "Edited copy missing its source digest: " + name)
        elif treatment == "metadata-only":
            unavailable.add(name)
        else:
            require(treatment in {"private", "scoped", "excerpt", "digest-list"}, "Unknown treatment: " + name)
    delivery = read_manifest(files["evidence/historical/DELIVERY-SHA256SUMS"])
    require(len(delivery) == 5 and delivery.items() <= entries.items()
            and not unavailable.intersection(delivery), "Original delivery record differs")
    require(len(entries) == 29 and len(unavailable) == 4, "Source register length")
    print("Source register: 25 materials, 4 metadata-only records, five original delivery hashes checked")


def check_replays(files, runs):
    counts = {"project": (1465, 3530, 1412), "closure": (27533, 0, 26656), "everything": (34149, 0, 33130)}
    for p in runs:
        for key, (names, base, submissions) in counts.items():
            log = files[p + "logs/clean-" + key + ".log"].decode().splitlines()
            require(f"replaying {names} declarations, base imports = {base}, trustLevel = 0" in log
                    and f"checked kernel submissions {submissions}" in log
                    and "kernel replay complete" in log, p + key)
            for suffix, count in (("", 26739), ("_standard", 27521), ("_library", 27530)):
                entry = (f"GP.gilbert_pollak{suffix}: {count} dependencies (inclusive), "
                         "axioms #[propext, Quot.sound, Classical.choice]")
                require(entry in log, p + key + " " + entry)
    for p in runs[:2]:
        steps = ["foundations", "original", "compare", "guide", "paper"]
        if p == runs[1]:
            steps.append("previous")
        for step in steps:
            base = p + "crosscheck/" + step
            require(files[base + ".exit"].strip() == b"0"
                    and files[base + ".log"].splitlines()[-1] == b"exit_code=0", base)
    for kind in ("public", "handoff"):
        log = files["evidence/build-logs/" + kind + "-build.log"].splitlines()
        require(b"Build completed successfully." in log, "Incomplete initial build: " + kind)
    print("Replay counts, trust level, three root axiom lists, 11 additional checks and initial builds agree")


def verify(files):
    require(ROOT_SUMS in files and LEAN_SUMS in files, "Missing release manifest")
    compare(files[ROOT_SUMS], {n: b for n, b in files.items() if n != ROOT_SUMS}, ROOT_SUMS)
    compare(files[LEAN_SUMS], {n[5:]: b for n, b in files.items()
                               if n.startswith("lean/") and n != LEAN_SUMS}, LEAN_SUMS)
    require(sum(n.startswith(("lean/GP/", "lean/GP135/")) and n.endswith(".lean")
                for n in files) == 71 and {"lean/GP.lean", "lean/GP135.lean"} <= files.keys(),
            "Expected two roots and 71 other proof modules")
    check_sources(files)
    runs = ("lean/evidence/", "evidence/kernel-replay/handoff/", "evidence/historical/lean/")
    expected_steps = ("inputs index main-build main-lock main-statement main-guard clean-stage clean-before "
                      "clean-build clean-lock clean-statement clean-guard clean-compare clean-source clean-axioms "
                      "clean-project clean-closure clean-everything clean-deps verify").split()
    for p in runs:
        rows = files[p + "logs/status.tsv"].decode().splitlines()
        require(rows[0].split("\t") == ["step", "exit", "start_utc", "end_utc", "command"],
                "Unexpected status header in " + p)
        require([r.partition("\t")[0] for r in rows[1:]] == expected_steps, "Unexpected step list in " + p)
        steps = set()
        for row in rows[1:]:
            step, code, start, end, command = row.split("\t")
            require(code == "0" and step not in steps and files[p + "logs/" + step + ".exit"].strip() == b"0",
                    "Unsuccessful or repeated step " + step)
            log = files[p + "logs/" + step + ".log"].decode().splitlines()
            require(log[1:3] == ["start=" + start, "$ " + command]
                    and log[-2:] == ["end=" + end, "exit_code=0"], "Inconsistent log " + p + step)
            steps.add(step)
        require(len(steps) == 20 and step == "verify"
                and files[p + "driver.exit"].strip() == b"0"
                and files[p + "driver.log"].rstrip().endswith(b"OK all"), "Incomplete driver: " + p)
        print(p + " 20 step records and driver verified")
    check_replays(files, runs)
    for part in ("clean-statement", "clean-guard", "clean-axioms", "verify"):
        bodies = [files[p + "logs/" + part + ".log"].splitlines()[3:-2] for p in runs]
        require(bodies[0] and bodies[0] == bodies[1] == bodies[2], "Log payload differs: " + part)
    binary = {}
    for row in files["evidence/kernel-replay/compiled-matches.tsv"].decode().splitlines()[1:]:
        path, value, size = row.split("\t")
        require(path not in binary and int(size) > 0, path)
        binary[path] = value
    require(len(binary) == 73, "Expected 73 compiled artifacts")
    comparisons = [p + "logs/clean-compare.log" for p in runs] + ["evidence/build-logs/unpacked/compare.log"]
    for log in comparisons:
        compiled = {}
        for row in files[log].decode().splitlines():
            parts = row.split()
            if len(parts) == 3 and len(parts[0]) == 64 and parts[2].endswith(".olean"):
                a, b, name = parts
                require(a == b and name not in compiled, name)
                compiled[name] = a
        require(compiled == binary, "Compiled module digests differ in " + log)
    print("Four sets of 73 compiled digests and four log payloads agree")
    original = read_manifest(files["evidence/historical/source-99.sha256"])
    require(len(original) == 99, "Original input list")
    old = read_manifest(files["evidence/historical/original-manifest.sha256"])
    require(len(old) == 163 and original.items() <= old.items(), "Historical manifest mismatch")
    recorded = set()
    for row in files["evidence/kernel-replay/logical-matches.tsv"].decode().splitlines()[1:]:
        key, size, a, b, c = row.split("\t")
        name = key if key == "Guide.html" else "evidence/" + key
        data = files["lean/" + name]
        require(a == b == c == digest(data) == old[name] and len(data) == int(size), name)
        require(name not in recorded, name)
        recorded.add(name)
    require(len(recorded) == 12, "Logical comparison row count")
    logs = set(old) - set(original) - recorded
    require(len(logs) == 52, "Original evidence count")
    for name in logs:
        require(name.startswith("evidence/") and
                digest(files[runs[2] + name[len("evidence/"):]]) == old[name], name)
    print("52 historical log files and 12 shared outputs match the original 163-file manifest")
    for name, expected in original.items():
        if name in ("frozen/135.md", "frozen/prior.md"):
            continue
        if name == "audit/check_lock.py":
            name = "tools/historical/check_lock.py"
        if name == "README.md":
            name = "docs/ORIGINAL-README.md"
        if name == "docs/CHANGES.md":
            continue
        require(digest(files["lean/" + name]) == expected, "Original source differs: " + name)
    print("Public copies of the original proof, configuration and audit inputs verified")


if __name__ == "__main__":
    verify({n: (ROOT / n).read_bytes() for n in tracked_sources()})
