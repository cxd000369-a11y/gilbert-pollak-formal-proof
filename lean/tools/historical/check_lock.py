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
    refs = {
        "135": (28415, "07142040b2576914690eb324716cbcd1669e984d7a3389c6abc1b227af84974d"),
        "178": (35843, "2a42b6075973d283487a9fa0217bce65e79d077d2c0d017298fae0cdfd736cc2"),
        "prior": (None, "277c6b9942f87c56d3d679bba76d7b74b7654f13bd875016b7681efee9f1a952"),
    }
    for name, (size, pin) in refs.items():
        raw = Path("frozen", name + ".md").read_bytes()
        insist((size is None or len(raw) == size) and sha(raw) == pin, name)
        print(name, len(raw), pin)
    records = json.loads(raw.decode().split("```json\n",1)[1].split("\n```",1)[0])["files"]
    insist(len(records) == 76, "prior payload length")
    old = {}
    for item in records:
        b = item["utf8"].encode()
        p = item["path"]
        insist(p not in old and len(b)==item["byte_size"] and sha(b)==item["sha256"], p)
        old[p] = b
    fixed = ["lean-toolchain","lake-manifest.json","GP135.lean",*map(str,sorted(Path("GP135").glob("*.lean")))]
    for name in fixed:
        insist(Path(name).read_bytes()==old[name], "prior "+name)
    print("All 76 prior payloads checked, reused verbatim:", ', '.join(fixed))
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
