"""Read-only checks of the frozen inputs, Lean and all nine Git pins."""
import hashlib, json, re, subprocess, sys
from pathlib import Path


def insist(ok, name):
    if not ok:
        raise RuntimeError(name)


def sha(b):
    return hashlib.sha256(b).hexdigest()


def read(*args):
    return subprocess.check_output(args, text=True).strip()


def sources():
    return sorted([Path("GP.lean"), Path("GP135.lean"), *Path("GP").rglob("*.lean"),
                   *Path("GP135").rglob("*.lean")])


def inputs():
    # Scope-limited public distribution. Original checker in tools/historical/.
    raw = Path("frozen/source-pins.md").read_bytes()
    insist(sha(raw) == "fe41c3f542b1ff7a3501e0af49776491f4c0ece8633f8a959188768b2287fa0b", "public pin file")
    marker = chr(96) * 3
    groups = raw.decode().split(marker + "text\n")[1:]
    insist(len(groups) == 2, "pin lists")
    verified = []
    for block, expected in zip(groups, [88, 7]):
        seen = set()
        for row in block.split("\n" + marker, 1)[0].splitlines():
            pin, name = row.split("  ", 1)
            p = Path(name)
            insist(not p.is_absolute() and ".." not in p.parts and p not in seen, name)
            insist(not p.is_symlink() and sha(p.read_bytes()) == pin, "input " + name)
            seen.add(p)
        insist(len(seen) == expected, "input count")
        verified.append(seen)
    insist(len(sources()) == 73 and set(sources()) <= verified[0], "exact module list")
    insist(verified[1] <= verified[0], "reused inputs")
    print("Public pins verified", len(verified[0]), "prior files verified", len(verified[1]))
    config = Path("lakefile.toml").read_text()
    insist('defaultTargets = ["GP135","GP"]' in config, "targets")
    insist("c44e0c8ee63ca166450922a373c7409c5d26b00b" in config, "mathlib pin")
    for p in [Path("lean-toolchain"), Path("lakefile.toml"), Path("lake-manifest.json"), *sources()]:
        text = p.read_text()
        print(sha(p.read_bytes()), str(p))
        if p.suffix != ".lean":
            continue
        bad = re.compile(r"\b(sorry|admit|sorryAx|axiom|unsafe|native_decide|run_tac|run_cmd|"
                         r"implemented_by|extern|set_option|macro|elab|opaque|ofReduceBool|ofReduceNat)\b"
                         r"|^\s*(?:private\s+)?partial\s+def\b|[\u202a-\u202e\u2066-\u2069]", re.M)
        insist(not bad.search(text), f"unexpected token in {p}: {bad.search(text)}")
        for imp in re.findall(r"^import\s+(\S+)",text,re.M):
            insist(imp.split(".")[0] in ("GP","GP135","Mathlib"),imp)
            if p.name == "Problem.lean":
                insist(imp.startswith("Mathlib."), "independent statement")
    print("Proof sources:", len(sources()), "Source scan OK")


def toolchain():
    print(read("lake","env","lean","--version"))
    print(read("lake","--version"))
    pin = read("lake","env","lean","--githash")
    print("Lean", pin)
    insist(pin == "6caaee842e9495688c1567e78c0e68dbb96942aa","Lean revision")
    print("Python",sys.version)
    packages = json.loads(Path("lake-manifest.json").read_text())["packages"]
    insist(len(packages)==9, "package count")
    for d in packages:
        name = d["name"]
        root = ".lake/packages/" + name
        head = read("git","-C",root,"rev-parse","HEAD")
        dirty = read("git","-C",root,"status","--porcelain","--untracked-files=normal")
        remote = read("git","-C",root,"remote","get-url","origin")
        print(name,head,remote,"worktree =",repr(dirty))
        insist(d["type"]=="git" and head==d["rev"] and not dirty, name)
        insist(remote.rstrip("/").removesuffix(".git")==d["url"].rstrip("/").removesuffix(".git"),name+" remote")
        if name=="mathlib":
            insist(head=="c44e0c8ee63ca166450922a373c7409c5d26b00b","mathlib")
            insist(Path(root,"lean-toolchain").read_text().strip()=="leanprover/lean4:v4.19.0","toolchain pin")
            print("mathlib manifest",sha(Path(root,"lake-manifest.json").read_bytes()))
    print("Pinned Lean revision, 9 Git revisions and working trees OK")


if __name__ == "__main__":
    inputs()
    if "--inputs" not in sys.argv:
        toolchain()
