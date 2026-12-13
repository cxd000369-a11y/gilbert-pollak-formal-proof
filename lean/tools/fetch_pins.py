"""Optional shallow fetch for a fresh checkout of the 2026-12-13 proof.

This sets up upstream source trees only. It does not change the manifest,
invoke the compiler, or reset existing checkouts. A standard Lake clone is
also supported. Use from the Lean project after checking SHA256SUMS.
"""
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
from pathlib import Path
import json
import subprocess

ROOT = Path(__file__).resolve().parents[1]
PACKAGES = ROOT / ".lake/packages"
MANIFEST_SHA = "af2c0fd99eb39179aeb1302055b5af8f21dfd3e2828a61af01a9e09b38695a82"


def complete(dependency):
    path = PACKAGES / dependency["name"]
    url, rev = dependency["url"], dependency["rev"]

    def git(*args):
        return subprocess.check_output(["git", "-C", path, *args], text=True).strip()

    if path.exists() or path.is_symlink():
        raise SystemExit(f"Refusing to replace {path}. Use a fresh checkout.")
    path.mkdir()
    git("init", "--quiet")
    git("remote", "add", "origin", url)
    git("fetch", "-q", "--depth=1", "--no-tags", "origin", rev)
    git("checkout", "--detach", "-q", rev)
    if dependency["name"] == "proofwidgets":
        # Lake needs the release tag to locate the widget bundle.
        git("fetch", "-q", "--depth=1", "origin", "tag", "v0.0.57")
        if git("rev-parse", "v0.0.57^{commit}") != rev:
            raise RuntimeError("ProofWidgets tag differs from the lock")
    if git("rev-parse", "HEAD") != rev or git("status", "--porcelain"):
        raise RuntimeError(str(path))
    print(dependency["name"], rev, flush=True)


def main():
    raw = (ROOT / "lake-manifest.json").read_bytes()
    if sha256(raw).hexdigest() != MANIFEST_SHA:
        raise SystemExit("This utility only supports the recorded 2026-12-13 lock file.")
    if PACKAGES.is_symlink() or (PACKAGES.exists() and any(PACKAGES.iterdir())):
        raise SystemExit("Use before the first build in a clean checkout with no dependencies.")
    PACKAGES.mkdir(parents=True, exist_ok=True)
    with ThreadPoolExecutor(4) as pool:
        list(pool.map(complete, json.loads(raw)["packages"]))


if __name__ == "__main__":
    main()
