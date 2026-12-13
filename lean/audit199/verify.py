#!/usr/bin/env python3
"""Clean-project build, two empty-environment Lean checks, export and Nanoda.

Run from lean/. Use a fresh checkout and a new evidence directory outside
the checkout. Only pinned upstream dependencies may be cached. See README.md.
"""
from concurrent.futures import ThreadPoolExecutor
from datetime import datetime, timezone
from pathlib import Path
import argparse
import json
import os
import re
import shlex
import shutil
import subprocess
import sys
import tempfile
import threading
import time

from check_export import altered_prefix
from inventory import HERE, PROJECT, ROOT, TOOLS, clean, digest, git, require

PY = ["python3", "-B", "-u"]
LEAN = ["lake", "env", "lean", "--trust=0"]
LOCK = threading.Lock()


def timestamp():
    return datetime.now(timezone.utc).isoformat(timespec="seconds")


class Run:
    def __init__(self, out, tools, paper):
        self.out = out
        self.tools = tools
        self.paper = paper
        self.commit = git(ROOT, "rev-parse", "HEAD")
        self.records = []
        self.bin = {k: tools / k / tup[2] for k, tup in TOOLS.items()}
        self.roots = (HERE / "roots.txt").read_text().splitlines()

    def log(self, item):
        with LOCK:
            self.records.append(item)
            with (self.out / "commands.jsonl").open("a", encoding="utf-8") as f:
                print(json.dumps(item, ensure_ascii=False), file=f)
            print(item["end_utc"], item["step"], "exit", item["exit"], flush=True)

    def step(self, name, args, *, cwd=PROJECT, env=None, output=None, optional=False, timeout=None):
        log = self.out / (name + ".log")
        cwd = cwd.resolve()
        args = [os.path.relpath(v, cwd) if isinstance(v, Path) else str(v) for v in args]
        env = env or {}
        start = time.monotonic()
        item = dict(step=name, start_utc=timestamp(), cwd_from_lean=os.path.relpath(cwd, PROJECT),
                    command=shlex.join(args), env=env, log=log.name)
        if output:
            item["stdout"] = output
        with log.open("wb") as f:
            redirect = (self.out / output).open("wb") if output else f
            try:
                r = subprocess.run(args, cwd=cwd, env={**os.environ, **env},
                                   stdout=redirect, stderr=f if output else subprocess.STDOUT,
                                   timeout=timeout, check=False)
                rc = r.returncode
            except subprocess.TimeoutExpired:
                rc = 124
                item["timeout_seconds"] = timeout
            except OSError as e:
                print(e, file=sys.stderr)
                f.write(str(e).encode())
                rc = 127
            finally:
                if output:
                    redirect.close()
        (self.out / (name + ".exit")).write_text(f"{rc}\n")
        item.update(exit=rc, end_utc=timestamp(), elapsed_s=round(time.monotonic() - start, 3))
        self.log(item)
        if rc and not optional:
            raise RuntimeError(f"{name}: exit {rc}, see {log}")
        return rc

    def inputs(self):
        clean(ROOT)
        require(not (PROJECT / ".lake/build").exists(), "already built: use a fresh project checkout")
        require(not (PROJECT / ".lake/build").is_symlink(), "project build symlink")
        require(not any(p.suffix in (".olean", ".ilean") for k in ("GP", "GP135", "GPEven")
                        for p in (PROJECT / k).rglob("*")), "local artifacts")
        self.out.mkdir(parents=True, exist_ok=False)
        for file in ("roots.txt", "strict.json", "GcdProbe.lean"):
            shutil.copyfile(HERE / file, self.out / file)
        (self.out / "commit.txt").write_text(self.commit + "\n")
        print("commit", self.commit)
        print("project build directory absent, only dependency cache allowed")
        env_info = {
            "commit": self.commit, "tree": git(ROOT, "rev-parse", "HEAD^{tree}"),
            "start_utc": timestamp(), "initial_project_build": "absent",
            "LEAN_NUM_THREADS": os.environ["LEAN_NUM_THREADS"],
            "MATHLIB_NO_CACHE_ON_UPDATE": os.environ["MATHLIB_NO_CACHE_ON_UPDATE"],
            "package_inputs": "local pinned checkouts, upstream oleans permitted",
            "system": os.uname().sysname, "arch": os.uname().machine,
        }
        (self.out / "environment.json").write_text(json.dumps(env_info, indent=2) + "\n")
        # Preserve the exact commit object and tree modes for independent offline reconstruction.
        for file, command in [("commit.raw", ["cat-file", "commit", self.commit]),
                              ("tree.raw", ["ls-tree", "-rz", self.commit])]:
            (self.out / file).write_bytes(subprocess.check_output(["git", *command], cwd=ROOT))
        tracked = sorted(git(ROOT, "ls-files", "-z").rstrip("\x00").split("\x00"))
        with (self.out / "source.sha256").open("w", encoding="utf-8") as f:
            for p in tracked:
                require(p and not (ROOT / p).is_symlink() and "\n" not in p, p)
                print(digest(ROOT / p), " " + p, file=f)
        self.step("inventory", PY + ["audit199/inventory.py", self.tools])
        self.step("revision", PY + ["../paper/even/edits.py", "--check"])
        self.step("review", PY + ["../audits/even/GP199-checks.py", "--source",
                  "../paper/even/frozen/GP-199.md", "--deps", "../paper/even/frozen/DEPENDENCIES.md"])
        original = (ROOT / "audits/even/GP199-run.txt").read_bytes().splitlines()
        copy = (self.out / "review.log").read_bytes().splitlines()
        # The first line states the Python and SymPy versions.
        require(copy[1:] == original[1:] and copy[-1] == b"ALL CHECKS PASSED", "review output")
        print("byte-identical review output including versions:", copy == original)
        # Ensure the standalone statement check works with source-only dependencies too.
        imports = set()
        for group in ("GP", "GP135", "GPEven"):
            for path in [PROJECT / f"{group}.lean", *(PROJECT / group).rglob("*.lean")]:
                imports.update(re.findall(r"^import\s+(Mathlib\.\S+)", path.read_text(), re.M))
        require(len(imports) == 29, "unexpected mathlib import set")
        self.step("dependencies", ["lake", "build", *sorted(imports)])
        self.step("problem", LEAN + ["-DwarningAsError=true", "GPEven/Problem.lean"])
        require(not (PROJECT / ".lake/build").exists(), "unexpected cached project")
        self.step("build", ["lake", "build"])
        buildlog = (self.out / "build.log").read_text()
        require("Build completed successfully" in buildlog, "no build terminator")
        require(not re.search(r"(?im)^.*(?:warning|error):.*GP(Even|135)?[/\.]", buildlog),
                "inspect project diagnostics")
        with (self.out / "modules.sha256").open("w") as f:
            built = PROJECT / ".lake/build/lib/lean"
            paths = sorted(p for p in built.rglob("*.olean")
                           if p.relative_to(built).with_suffix("").parts[0] in ("GPEven", "GP", "GP135"))
            require(len(paths) == 332, f"module count {len(paths)}")
            for p in paths:
                print(digest(p), " " + str(p.relative_to(built)), file=f)
        self.step("contact", LEAN + ["-DwarningAsError=true", "GPEven/ContactProblem.lean"])
        self.step("guard", LEAN + ["-DwarningAsError=true", "audit199/Guard.lean"])
        self.step("definitions", LEAN + ["-DwarningAsError=true", "audit199/Definitions.lean"])

    def replay(self, name, mode, path):
        self.step(name, LEAN + ["-s", "131072", "--run", "audit199/Replay.lean",
                                mode, self.out / path])

    def readback(self, ndjson):
        # This standalone audit program is never imported by a theorem.
        with tempfile.TemporaryDirectory(dir=self.out, prefix="local-build-") as tmp:
            c, exe = Path(tmp) / "readback.c", Path(tmp) / "readback"
            self.step("readback.compile", LEAN + ["-DwarningAsError=true", "-c", c,
                                                  "audit199/Readback.lean"])
            self.step("readback.link", ["leanc", "-O2", "-o", exe, c])
            self.step("readback", ["lake", "env", exe, ndjson])
            altered = self.out / "altered-prefix.ndjson"
            altered.write_bytes(altered_prefix(ndjson))
            res = self.step("altered", ["lake", "env", exe, altered], optional=True)
            require(res == 1 and "type mismatch Equivalence" in
                    (self.out / "altered.log").read_text(), "changed-index control")

    def export(self):
        self.step("export", ["lake", "env", self.bin["lean4export"], "GPEven", "--", *self.roots],
                  output="all.ndjson")
        ndjson = self.out / "all.ndjson"
        before = digest(ndjson)
        (self.out / "export.sha256").write_text(before + "  all.ndjson\n")
        self.step("nanoda", [self.bin["nanoda_lib"], "strict.json"], cwd=self.out)
        # Negative control: tighten the whitelist on exactly the same input.
        cfg = json.loads((self.out / "strict.json").read_text())
        cfg["permitted_axioms"].remove("Classical.choice")
        (self.out / "reject-choice.json").write_text(json.dumps(cfg, indent=2) + "\n")
        bad = self.step("negative", [self.bin["nanoda_lib"], "reject-choice.json"],
                        cwd=self.out, optional=True)
        require(bad == 1 and 'unpermitted axiom "Classical.choice"' in
                (self.out / "negative.log").read_text(), "whitelist negative control failed")
        self.readback(ndjson)
        require(digest(ndjson) == before, "export changed while checking")
        self.step("targets", LEAN + ["-DwarningAsError=true", "audit199/Targets.lean"])

    def supplement(self):
        self.step("probe.compile", ["lean", "--trust=0", "-o", "GcdProbe.olean", "GcdProbe.lean"],
                  cwd=self.out)
        probe = self.step("probe", [self.bin["lean4lean"], "--fresh", "GcdProbe"],
                          cwd=self.out, env={"LEAN_PATH": "."}, optional=True, timeout=300)
        status = {"probe_exit": probe, "GPEven": "NOT_RUN", "status": "NOT_PASSED"}
        if probe == 0:
            rc = self.step("lean4lean", ["lake", "env", self.bin["lean4lean"], "--fresh", "GPEven"],
                           optional=True, timeout=7200)
            status["GPEven"] = "PASSED" if not rc else "NOT_PASSED"
            status["exit"] = rc
            status["status"] = status["GPEven"]
        (self.out / "lean4lean.json").write_text(json.dumps(status, indent=2) + "\n")
        return status

    def pdf(self):
        self.step("paper", ["bash", "../paper/even/build.sh", self.out / "paper"])
        self.step("paper.cmp", ["cmp", "../paper/even/GP-199.pdf", self.out / "paper/GP-199.pdf"])

    def run(self, workers):
        self.inputs()
        with ThreadPoolExecutor(workers) as pool:
            jobs = [pool.submit(self.replay, "kernel", "closure", "closure.names"),
                    pool.submit(self.replay, "wide", "everything", "wide.names"),
                    pool.submit(self.export)]
            if self.paper:
                jobs.append(pool.submit(self.pdf))
            for job in jobs:
                job.result()
        self.step("coverage", PY + ["audit199/check_export.py", self.out / "all.ndjson", self.out])
        self.step("map", PY + ["../scripts/check_even_map.py", "--checks", self.out])
        self.step("notices", PY + ["audit199/notices.py", self.out])
        extra = self.supplement()
        self.step("after", PY + ["audit199/inventory.py", self.tools])
        self.step("source.recheck", ["sha256sum", "-c", "--quiet", self.out / "source.sha256"], cwd=ROOT)
        require((self.out / "after.log").read_bytes() == (self.out / "inventory.log").read_bytes(),
                "inventory drift")
        require(git(ROOT, "rev-parse", "HEAD") == self.commit, "commit moved")
        counts = {key: len((self.out / file).read_text().splitlines()) for key, file in
                  (("roots", "roots.txt"), ("closure", "closure.names"), ("broad", "wide.names"),
                   ("export", "export.tsv"), ("extras", "extra.tsv"))}
        review = (self.out / "review.log").read_bytes() == (ROOT / "audits/even/GP199-run.txt").read_bytes()
        result = {"end_utc": timestamp(), "commit": self.commit, "counts": counts,
                  "required_machine_checks": "PASSED", "paper_rebuilt_identically": self.paper,
                  "review_replay_byte_identical": review, "supplementary_lean4lean": extra,
                  "negative_control": "REJECTED_AS_EXPECTED",
                  "structural_readback": "PASSED", "changed_index": "REJECTED_AS_EXPECTED",
                  "export_sha256": digest(self.out / "all.ndjson")}
        (self.out / "result.json").write_text(json.dumps(result, indent=2) + "\n")
        with (self.out / "SHA256SUMS").open("w") as f:
            for p in sorted(self.out.rglob("*")):
                if p.is_file() and p != self.out / "SHA256SUMS":
                    print(digest(p), " " + str(p.relative_to(self.out)), file=f)
        print(json.dumps(result, indent=2), flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--tools", type=Path, required=True, help="parent of the three tool repositories")
    parser.add_argument("--out", type=Path, required=True, help="new, unused directory outside the checkout")
    parser.add_argument("--workers", type=int, choices=(1, 2, 3), default=1)
    parser.add_argument("--paper", action="store_true", help="also require a byte-identical PDF rebuild")
    args = parser.parse_args()
    os.environ.setdefault("LEAN_NUM_THREADS", "3")
    os.environ["MATHLIB_NO_CACHE_ON_UPDATE"] = "1"
    require(not os.environ.get("LEAN_PATH") and not os.environ.get("LEAN_SRC_PATH"),
            "do not inject a Lean search path")
    require(not args.out.resolve().is_relative_to(ROOT), "output must be outside the repository")
    Run(args.out.resolve(), args.tools.resolve(), args.paper).run(args.workers)


if __name__ == "__main__":
    main()
