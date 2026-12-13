"""Fail closed on source changes, unexpected proof inputs, and unpinned tools."""
import hashlib
import json
import re
import subprocess
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
PROJECT, ROOT = HERE.parent, HERE.parent.parent
BASE = "8f3a60e1f8593230953048a79756d80ef225b814"
LEAN = "6caaee842e9495688c1567e78c0e68dbb96942aa"
PINS = {
    "audit199/strict.json": "f649a0249a1ce24012d142c1a4aa93094e474073e5177e73448f77b13a9e95cb",
    "audit199/roots.txt": "2b4a96522706ceab9b0ab50e4a9672064dee4ca3119065d2cdcb6823542b954a",
    "lean-toolchain": "55e97be96000b5e9e290c9e74482e5e317861499a5540353ce845471bded8cea",
    "lakefile.toml": "a07f4642f9b9fe8e283149001c58a3de0606c4d1466dee570e5c12d8c4605941",
    "lake-manifest.json": "af2c0fd99eb39179aeb1302055b5af8f21dfd3e2828a61af01a9e09b38695a82",
    "GPEven/ContactProblem.lean": "660fd7e25eeb1b25839c89b73b58139c260a75405b4889d8fe292f7ffe0495ba",
    "GPEven/Problem.lean": "a19357ea419021c2ea14ac0c3978f1b87b3f6ede5c635094d11f2afead69fb6e",
}
TOOLS = {
    "lean4export": ("leanprover/lean4export", "bae5a4a9c1cddec1fd97a82907cb5be9da884b2d",
                    ".lake/build/bin/lean4export"),
    "nanoda_lib": ("ammkrn/nanoda_lib", "7aa17cf6d5aca6a298db935f5a317076db2d1e25",
                   "target/release/nanoda_bin"),
    "lean4lean": ("digama0/lean4lean", "c0273e3c2de46a7de695fca618376a5b9aa84489",
                  ".lake/build/bin/lean4lean"),
}


def require(ok, message):
    if not ok:
        raise RuntimeError(message)


def digest(p):
    with Path(p).open("rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()


def read(*args, wd=PROJECT):
    return subprocess.check_output(args, cwd=wd, text=True).strip()


def git(wd, *args):
    return read("git", *args, wd=wd)


def clean(path):
    require(not git(path, "status", "--porcelain", "--untracked-files=all"),
            f"Uncommitted changes at {path.name}")


def check_checkout(path, rev, url):
    require(git(path, "rev-parse", "HEAD") == rev, f"wrong version of {path.name}")
    actual = git(path, "remote", "get-url", "origin")
    require(actual.removesuffix(".git") == url.removesuffix(".git"), f"wrong remote for {path.name}")
    clean(path)
    print(f"{path.name}\t{rev}\t{url}")


def sources():
    sources = {}
    for folder in ("GPEven", "GP", "GP135"):
        paths = [PROJECT / f"{folder}.lean", *sorted((PROJECT / folder).rglob("*.lean"))]
        for p in paths:
            key = ".".join(p.relative_to(PROJECT).with_suffix("").parts)
            require(not p.is_symlink(), key)
            src = p.read_text(encoding="utf-8")
            # A source screen is supplemental to both kernel checks.
            hit = re.search(r"\b(?:sorry|admit|sorryAx|axiom|unsafe|native_decide|implemented_by|extern|"
                            r"run_cmd|run_tac|run_elab|ofReduceBool|ofReduceNat|allowUnsafeReducibility)\b|"
                            r"^\s*(?:partial|opaque|meta|elab|macro|syntax|#eval|#reduce)\s", src, re.M)
            require(hit is None, f"review source {key}: {hit}")
            imps = re.findall(r"^import\s+(\S+)", src, re.M)
            sources[key] = imps
            print("module", key, digest(p), len(src.splitlines()), "imports", *imps, sep="\t")
    for key, imps in sources.items():
        for dep in imps:
            require(dep in sources or dep.startswith("Mathlib."), f"unexpected import {key} -> {dep}")
    require(all(s.startswith("Mathlib.") for s in sources["GPEven.Problem"]), "problem imports")
    require(all(s.startswith("Mathlib.") or s == "GPEven.Problem"
                for s in sources["GPEven.ContactProblem"]), "contact imports")
    seen, pending = set(), ["GPEven", "GP", "GP135"]
    while pending:
        mod = pending.pop()
        if mod in sources and mod not in seen:
            pending.extend(sources[mod])
            seen.add(mod)
    require(seen == sources.keys(), f"unreachable: {sources.keys()-seen}")
    roots = (HERE / "roots.txt").read_text().splitlines()
    require(len(roots) == len(set(roots)) == 55, "target count")
    require(set(["GP199.theoremA", "GP199.theoremE", "GP199.sharpness", "GP199.optimal_prices",
                 "GP.Even.every_network", "GP199.theoremP", "GP199.lowerA", "GP199.lowerE"]) <= set(roots), "main roots")
    for command in ("#check", "#print axioms"):
        require(re.findall("^" + command + r" (\S+)$", (HERE / "Targets.lean").read_text(), re.M)
                == roots, command)
    print(f"OK {len(sources)} modules, {len(roots)} distinct theorem roots, independent problem")
    print("OK source screen")
    return len(sources)


def inventory(tools):
    clean(ROOT)
    print("checked-out commit", git(ROOT, "rev-parse", "HEAD"))
    print("tree", git(ROOT, "rev-parse", "HEAD^{tree}"))
    for key, val in PINS.items():
        require(digest(PROJECT / key) == val, key)
        print("sha256", val, key)
    require(read("lean", "--githash") == LEAN, "Lean revision")
    require("4.19.0" in read("lean", "--version"), "Lean version")
    require("5.0.0" in read("lake", "--version"), "Lake version")
    for name in ("lean", "lake", "rustc", "cargo", "git"):
        print(name, read(name, "--version"))
    print("python", sys.version)
    leanbin = Path(read("lean", "--print-prefix")) / "bin"
    for exe in ("lean", "lake", "leanc"):
        print("sha256", digest(leanbin / exe), exe)
    for dep in json.loads((PROJECT / "lake-manifest.json").read_bytes())["packages"]:
        require(dep["type"] == "git", "expected git dependency")
        check_checkout(PROJECT / ".lake/packages" / dep["name"], dep["rev"], dep["url"])
    for name, (repo, rev, exe) in TOOLS.items():
        check_checkout(tools / name, rev, "https://github.com/" + repo + ".git")
        print("sha256", digest(tools / name / exe), f"{name}/{exe}")
    checker = tools / "lean4lean"
    for dep in json.loads((checker / "lake-manifest.json").read_bytes())["packages"]:
        check_checkout(checker / ".lake/packages" / dep["name"], dep["rev"], dep["url"])
    for f in ["nanoda_lib/Cargo.lock", "lean4export/lean-toolchain", "lean4lean/lake-manifest.json"]:
        print("sha256", digest(tools / f), f)
    sources()


if __name__ == "__main__":
    inventory(Path(sys.argv[1]).resolve())
